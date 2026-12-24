import Wald
import EconometricsLean.CLRCalibration
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald

/-- Ratio of independent chi-square variables divided by their degrees of freedom. -/
noncomputable def fisherF (q d : ℕ) : Measure ℝ :=
  ((chiSquare q).prod (chiSquare d)).map (fun x : ℝ × ℝ => (x.1/q)/(x.2/d))

private theorem squares (q : ℕ) : MeasurePreserving (fun x : Fin q → ℝ => ∑ i, (x i)^2)
    (Measure.pi fun _ => gaussianReal 0 1) (chiSquare q) := ⟨by fun_prop, rfl⟩

/-- The common fitted directions are discarded. The contrast and residual
directions are independent Gaussian blocks, giving the exact F law. -/
theorem coordinateF (k q d : ℕ) (_hq : 0 < q) (_hd : 0 < d) :
    HasLaw (fun x : (Fin k ⊕ (Fin q ⊕ Fin d)) → ℝ =>
      ((∑ i, (x (.inr (.inl i)))^2)/q) / ((∑ j, (x (.inr (.inr j)))^2)/d))
      (fisherF q d) (Measure.pi fun _ => gaussianReal 0 1) := by
  have split := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ (Fin q ⊕ Fin d) => gaussianReal 0 1)
  have block := measurePreserving_sumPiEquivProdPi (fun _ : Fin q ⊕ Fin d => gaussianReal 0 1)
  have sqs := (squares q).prod (squares d)
  have ratio : MeasurePreserving (fun x : ℝ × ℝ => (x.1/q)/(x.2/d))
      ((chiSquare q).prod (chiSquare d)) (fisherF q d) := ⟨by fun_prop, rfl⟩
  exact (ratio.comp (sqs.comp (block.comp (measurePreserving_snd.comp split)))).hasLaw

/-- Finite-sample test for any orthonormal regression basis whose three
blocks span the pooled fit, the added fit and the unrestricted residual.
The error is standardized by its common standard deviation. -/
theorem gaussianChow {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (k q d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (b : OrthonormalBasis (Fin k ⊕ (Fin q ⊕ Fin d)) ℝ E)
    (e : Ω → E) (normal : HasLaw e (stdGaussian E) P)
    (restricted unrestricted : Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (added : ∀ᵐ ω ∂P, restricted ω - unrestricted ω =
      v * ∑ i, (b.repr (e ω) (.inr (.inl i)))^2)
    (resid : ∀ᵐ ω ∂P, unrestricted ω = v * ∑ j, (b.repr (e ω) (.inr (.inr j)))^2) :
    HasLaw (fun ω => ((restricted ω - unrestricted ω)/q)/(unrestricted ω/d)) (fisherF q d) P := by
  have coords : HasLaw (fun x : E => (b.repr x).ofLp) (Measure.pi fun _ => gaussianReal 0 1)
      (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id using 2
    funext w i
    classical
    rcases i with i | (i | i) <;> simp [Pi.single_apply, b.repr_self]
  have law := (coordinateF k q d hq hd).comp (coords.comp normal)
  apply law.congr
  filter_upwards [added, resid] with ω ha hr
  dsimp [Function.comp_def]
  rw [ha, hr]
  field_simp [hv.ne']

open Matrix Module
open scoped Matrix

/-- The two-group design sends separate coefficient vectors to the two
blocks of fitted observations, with the Euclidean sample inner product. -/
noncomputable def separateDesign {n m k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin m) (Fin k) ℝ) :
    ((Fin k → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) where
  toFun b := WithLp.toLp 2 (Sum.elim (X.mulVec b.1) (Y.mulVec b.2))
  map_add' b c := by ext i; cases i <;> simp [Matrix.mulVec_add]
  map_smul' a b := by ext i; cases i <;> simp [Matrix.mulVec_smul]

/-- Common coefficients restrict the separate design to the diagonal. -/
noncomputable def pooledDesign {n m k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin m) (Fin k) ℝ) :=
  (separateDesign X Y).comp (LinearMap.id.prod LinearMap.id)

/-- Full column rank in each group gives k restriction directions and
n+m-2k unrestricted residual directions. -/
theorem chowDimensions {n m k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin m) (Fin k) ℝ) (hx : Function.Injective X.mulVec)
    (hy : Function.Injective Y.mulVec) :
    let U := LinearMap.range (separateDesign X Y)
    let R := LinearMap.range (pooledDesign X Y)
    R ≤ U ∧ finrank ℝ R = k ∧ finrank ℝ (U ⊓ Rᗮ : Submodule ℝ _) = k ∧
      finrank ℝ Uᗮ = n + m - 2*k := by
  dsimp only
  have inj : Function.Injective (separateDesign X Y) := by
    intro a b h
    apply Prod.ext
    · exact hx (funext fun i => congrArg (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin m) => z (.inl i)) h)
    · exact hy (funext fun i => congrArg (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin m) => z (.inr i)) h)
  have pinj : Function.Injective (pooledDesign X Y) := fun a b h => congrArg Prod.fst (inj h)
  have sub := LinearMap.range_comp_le_range (LinearMap.id.prod LinearMap.id) (separateDesign X Y)
  have p := LinearMap.finrank_range_of_inj pinj
  have u := LinearMap.finrank_range_of_inj inj
  have c := Submodule.finrank_add_inf_finrank_orthogonal sub
  have r := (LinearMap.range (separateDesign X Y)).finrank_add_finrank_orthogonal
  simp at p u r
  rw [inf_comm] at c
  change finrank ℝ (LinearMap.range (pooledDesign X Y)) +
    finrank ℝ ((LinearMap.range (separateDesign X Y)) ⊓ (LinearMap.range (pooledDesign X Y))ᗮ : Submodule ℝ _) = _ at c
  exact ⟨sub, p, by omega, by omega⟩

/-- The gain in SSR for nested least-squares fits is the squared projection
onto the added directions, for every response vector. -/
theorem nestedSSRProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R U : Submodule ℝ E) (nest : R ≤ U) (y : E) :
    ‖y - R.starProjection y‖^2 - ‖y - U.starProjection y‖^2 =
      ‖(U ⊓ Rᗮ : Submodule ℝ E).starProjection y‖^2 := by
  let a := U.starProjection y - R.starProjection y
  have ra := R.sub_starProjection_mem_orthogonal y
  have ua := U.sub_starProjection_mem_orthogonal y
  have am : a ∈ U ⊓ Rᗮ := by
    refine ⟨U.sub_mem (U.starProjection_apply_mem y) (nest (R.starProjection_apply_mem y)), ?_⟩
    have h := Rᗮ.sub_mem ra (Submodule.orthogonal_le nest ua)
    change a ∈ Rᗮ
    rwa [show a = (y - R.starProjection y) - (y - U.starProjection y) by dsimp [a]; abel]
  have proj : (U ⊓ Rᗮ : Submodule ℝ E).starProjection y = a := by
    apply Submodule.eq_starProjection_of_mem_orthogonal am
    have h₁ : y - U.starProjection y ∈ (U ⊓ Rᗮ : Submodule ℝ E)ᗮ :=
      Submodule.orthogonal_le inf_le_left ua
    have h₂ : R.starProjection y ∈ (U ⊓ Rᗮ : Submodule ℝ E)ᗮ :=
      Submodule.orthogonal_le inf_le_right (R.le_orthogonal_orthogonal (R.starProjection_apply_mem y))
    convert (U ⊓ Rᗮ : Submodule ℝ E)ᗮ.add_mem h₁ h₂ using 1 <;> dsimp [a] <;> abel
  have py := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a (y-U.starProjection y)
    ((U.mem_orthogonal _).1 ua _ am.1)
  have eqn : a + (y-U.starProjection y) = y-R.starProjection y := by dsimp [a]; abel
  rw [eqn] at py
  rw [proj]
  nlinarith only [py]

/-- Under a common conditional mean in the restricted design, both Chow
sums of squares come entirely from orthogonal components of the error. -/
theorem nullSumsOfSquares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R U : Submodule ℝ E) (nest : R ≤ U) (μ e : E) (hμ : μ ∈ R) :
    let y := μ + e
    (‖y-R.starProjection y‖^2 - ‖y-U.starProjection y‖^2 =
      ‖(U ⊓ Rᗮ : Submodule ℝ E).starProjection e‖^2) ∧
      ‖y-U.starProjection y‖^2 = ‖Uᗮ.starProjection e‖^2 := by
  have r : R.starProjection μ = μ := R.starProjection_mem_subspace_eq_self ⟨μ,hμ⟩
  have u : U.starProjection μ = μ := U.starProjection_mem_subspace_eq_self ⟨μ,nest hμ⟩
  dsimp only
  simp only [map_add, r, u, add_sub_add_left_eq_sub]
  exact ⟨nestedSSRProjection R U nest e, by rw [Submodule.starProjection_orthogonal_val]⟩

open RealInnerProductSpace

private theorem orthonormalJoin {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : I → E} {b : J → E} (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b)
    (orth : ∀ i j, ⟪a i,b j⟫ = 0) : Orthonormal ℝ (Sum.elim a b) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using orthonormal_iff_ite.mp ha i j
  · simp [orth]
  · simpa using (real_inner_comm (a j) (b i)).trans (orth j i)
  · simpa using orthonormal_iff_ite.mp hb i j

/-- Join orthonormal bases of the pooled, contrast and residual spaces
into a single sample basis while preserving all three sets of vectors. -/
theorem adaptedBasis {E I J K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [Fintype J] [Fintype K]
    (R U : Submodule ℝ E) (nest : R ≤ U)
    (a : OrthonormalBasis I ℝ R) (b : OrthonormalBasis J ℝ (U ⊓ Rᗮ : Submodule ℝ E))
    (c : OrthonormalBasis K ℝ Uᗮ)
    (dim : Fintype.card (I ⊕ (J ⊕ K)) = finrank ℝ E) :
    ∃ B : OrthonormalBasis (I ⊕ (J ⊕ K)) ℝ E,
      (∀ i, B (.inl i) = a i) ∧ (∀ j, B (.inr (.inl j)) = b j) ∧
      (∀ k, B (.inr (.inr k)) = c k) := by
  let A := fun i => (a i : E)
  let V := fun j => (b j : E)
  let W := fun k => (c k : E)
  have hv : Orthonormal ℝ (Sum.elim A (Sum.elim V W)) := by
    apply orthonormalJoin (R.subtypeₗᵢ.orthonormal_comp_iff.mpr a.orthonormal)
    · apply orthonormalJoin ((U ⊓ Rᗮ : Submodule ℝ E).subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal)
        (Uᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr c.orthonormal)
      exact fun j k => (U.mem_orthogonal _).1 (c k).property _ (b j).property.1
    · intro i jk
      cases jk with
      | inl j => exact (R.mem_orthogonal _).1 (b j).property.2 _ (a i).property
      | inr k => exact (U.mem_orthogonal _).1 (c k).property _ (nest (a i).property)
  let B := OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' dim).ge
  exact ⟨B, by simp [B,A], by simp [B,V], by simp [B,W]⟩

private theorem projectionSquares {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (V : Submodule ℝ E) (b : OrthonormalBasis I ℝ V) (e : E) :
    ‖V.starProjection e‖^2 = ∑ i, ⟪(b i : E),e⟫^2 := by
  rw [Submodule.starProjection_apply, ← Submodule.coe_norm]
  have h := EuclideanSpace.real_norm_sq_eq (b.repr (V.orthogonalProjectionOnto e))
  simpa only [LinearIsometryEquiv.norm_map, b.repr_apply_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using h

/-- Exact two-group Chow test under the null with common positive noise scale.
Both SSRs are obtained by projecting the observations onto the actual design
ranges. Only full column rank and positive degrees of freedom are required
of the fixed design matrices. -/
theorem twoGroupChow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n m k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ)
    (hx : Function.Injective X.mulVec) (hy : Function.Injective Y.mulVec)
    (hk : 0 < k) (hd : 2*k < n+m) (β : Fin k → ℝ) (σ : ℝ) (hs : 0 < σ)
    (e : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin m)) (normal : HasLaw e (stdGaussian _) P) :
    let R := (pooledDesign X Y).range
    let U := (separateDesign X Y).range
    let y := fun ω => pooledDesign X Y β + σ • e ω
    let sr := fun ω => ‖y ω - R.starProjection (y ω)‖^2
    let su := fun ω => ‖y ω - U.starProjection (y ω)‖^2
    HasLaw (fun ω => ((sr ω - su ω)/k)/(su ω/(n+m-2*k : ℕ))) (fisherF k (n+m-2*k)) P := by
  intro R U y sr su
  obtain ⟨nest, dr, dc, du⟩ := chowDimensions X Y hx hy
  let V := U ⊓ Rᗮ
  let a := (stdOrthonormalBasis ℝ R).reindex (finCongr dr)
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr dc)
  let c := (stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr du)
  obtain ⟨B, _, hB, hC⟩ := adaptedBasis R U nest a b c (by simp; omega)
  have split (ω : Ω) := nullSumsOfSquares R U nest _ (σ • e ω)
    (show pooledDesign X Y β ∈ R from ⟨β,rfl⟩)
  apply gaussianChow P k k (n+m-2*k) hk (by omega) B e normal sr su (σ^2) (by positivity)
  · apply Filter.Eventually.of_forall
    intro ω
    rw [(split ω).1, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hs]
    simp only [B.repr_apply_apply, hB]
    rw [projectionSquares V b]
  · apply Filter.Eventually.of_forall
    intro ω
    dsimp only [su, y]
    rw [(split ω).2, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hs]
    simp only [B.repr_apply_apply, hC]
    rw [projectionSquares Uᗮ c]

/-- Anderson–Rubin under the structural null. U is the fixed instrument
space after removing included controls. The endogenous fitted signal x
can be random and dependent on the structural error. -/
theorem andersonRubin {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (U : Submodule ℝ E) (hq : 0 < finrank ℝ U)
    (hd : 0 < finrank ℝ Uᗮ) (x e : Ω → E) (σ : ℝ) (hs : 0 < σ)
    (normal : HasLaw e (stdGaussian _) P) :
    let y := fun ω => x ω + σ • e ω
    let t := fun ω => y ω - x ω
    HasLaw (fun ω => (‖U.starProjection (t ω)‖^2 / finrank ℝ U) /
      (‖Uᗮ.starProjection (t ω)‖^2 / finrank ℝ Uᗮ))
      (fisherF (finrank ℝ U) (finrank ℝ Uᗮ)) P := by
  intro y t
  let R : Submodule ℝ E := ⊥
  let V := U ⊓ Rᗮ
  have eqV : U = V := by simp [V,R]
  have dv : finrank ℝ V = finrank ℝ U := congrArg (fun W : Submodule ℝ E => finrank ℝ W) eqV.symm
  let a := (stdOrthonormalBasis ℝ R).reindex (finCongr (show finrank ℝ R = 0 by simp [R]))
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr dv)
  let c := stdOrthonormalBasis ℝ Uᗮ
  obtain ⟨B,_,hb,hc⟩ := adaptedBasis R U bot_le a b c (by simpa using U.finrank_add_finrank_orthogonal)
  let p := fun ω => ‖U.starProjection (t ω)‖^2
  let s := fun ω => ‖Uᗮ.starProjection (t ω)‖^2
  have eqt (ω : Ω) : t ω = σ • e ω := by simp [t,y]
  have H := gaussianChow P 0 _ _ hq hd B e normal (fun ω => p ω + s ω) s (σ^2) (by positivity)
  simp only [add_sub_cancel_right] at H
  apply H
  · apply Filter.Eventually.of_forall
    intro ω
    dsimp only [p]
    rw [eqt, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hs]
    simp only [B.repr_apply_apply,hb]
    exact congrArg (σ^2 * ·) ((congrArg (fun W : Submodule ℝ E => ‖W.starProjection (e ω)‖^2) eqV).trans (projectionSquares V b _))
  · apply Filter.Eventually.of_forall
    intro ω
    dsimp only [s]
    rw [eqt, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hs]
    simp only [B.repr_apply_apply,hc]
    rw [projectionSquares Uᗮ c]

/-- Chapter 5. After efficient whitening, fitting the linearized moment
equations removes the component in the Jacobian range U. The remaining
Gaussian squared distance has one degree of freedom per unused direction. -/
theorem overidentificationLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : Submodule ℝ E) :
    HasLaw (fun z : E => ‖z - U.starProjection z‖^2)
      (chiSquare (finrank ℝ Uᗮ)) (stdGaussian E) := by
  let c := stdOrthonormalBasis ℝ Uᗮ
  let V := U ⊓ Uᗮ
  have hv : V = ⊥ := U.inf_orthogonal_eq_bot
  have dv : finrank ℝ V = 0 := by rw [hv]; simp
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr dv)
  obtain ⟨B,_,_,hc⟩ := adaptedBasis U U le_rfl (stdOrthonormalBasis ℝ U) b c
    (by simpa using U.finrank_add_finrank_orthogonal)
  have coords : HasLaw (fun x : E => (B.repr x).ofLp) (Measure.pi fun _ => gaussianReal 0 1)
      (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis B, Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id using 2
    funext w i
    classical
    rcases i with i | (i | i) <;> simp [Pi.single_apply, B.repr_self] <;> exact Fin.elim0 i
  have split := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (finrank ℝ U) ⊕ (Fin 0 ⊕ Fin (finrank ℝ Uᗮ)) => gaussianReal 0 1)
  have block := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 0 ⊕ Fin (finrank ℝ Uᗮ) => gaussianReal 0 1)
  have law := ((squares _).comp (measurePreserving_snd.comp
    (block.comp (measurePreserving_snd.comp split)))).hasLaw.comp coords
  apply law.congr
  apply Filter.Eventually.of_forall
  intro z
  symm
  change (∑ j, (B.repr z (.inr (.inr j)))^2) = ‖z - U.starProjection z‖^2
  rw [← Submodule.starProjection_orthogonal_val, projectionSquares Uᗮ c]
  simp only [B.repr_apply_apply,hc]

open Filter

/-- Linear efficient GMM. The feasible J is the squared minimum distance
of the scaled, whitened moment vector to the sample whitened Jacobian
range. The score CLT and consistency of the sample fitted-space
projection suffice even when both are computed on the same sample. -/
theorem feasibleOveridentification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ)
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (V : ℕ → Ω → Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (score : TendstoInDistribution S atTop id (fun _ => P) (stdGaussian _))
    (consistent : TendstoInMeasure P (fun n ω => (V n ω).starProjection)
      atTop (fun _ => U.starProjection))
    (meas : ∀ n, AEMeasurable (fun ω => (V n ω).starProjection) P) :
    TendstoInDistribution (fun n ω => (⨅ v : V n ω, ‖S n ω - v‖)^2)
      atTop id (fun _ => P) (chiSquare (finrank ℝ Uᗮ)) := by
  simp_rw [← Submodule.starProjection_minimal]
  have h := score.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin m) ×
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) => ‖p.1 - p.2 p.1‖^2)
    (by fun_prop) consistent meas
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 1
  simp [(overidentificationLaw U).map_eq]

end EconometricsGuide.ChowLaw
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald
/-- For any fixed orthonormal frame, designate its last direction as the
first-stage direction. The orthogonal squared length and signed parallel
coordinate have the same product distribution for every such frame. -/
theorem clrGaussianFrame {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (q : ℕ) (b : OrthonormalBasis (Fin q ⊕ Fin 1) ℝ E)
    (S : Ω → E) (normal : HasLaw S (stdGaussian E) P) :
    HasLaw (fun ω => (∑ i : Fin q, (b.repr (S ω) (.inl i))^2,
      b.repr (S ω) (.inr 0))) ((chiSquare q).prod (gaussianReal 0 1)) P := by
  have coords : HasLaw (fun x : E => (b.repr x).ofLp) (Measure.pi fun _ => gaussianReal 0 1)
      (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id using 2
    funext w i
    classical
    rcases i with i | i
    · simp [Pi.single_apply,b.repr_self]
    · fin_cases i; simp [Pi.single_apply,b.repr_self]
  have split := measurePreserving_sumPiEquivProdPi (fun _ : Fin q ⊕ Fin 1 => gaussianReal 0 1)
  have par := measurePreserving_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) 0
  exact (((squares q).prod par).comp split).hasLaw.comp (coords.comp normal)
end EconometricsGuide.ChowLaw
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald
/-- A frame selected by an independent first stage still yields a signed
standard normal coordinate and an independent chi-square squared length.
The pair is independent of the whole selection variable. Only the two
reported score components must be jointly measurable. -/
theorem clrRandomFrame {E Ω T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (H : Measure T)
    (q : ℕ) (b : T → OrthonormalBasis (Fin q ⊕ Fin 1) ℝ E)
    (X : Ω → T) (S : Ω → E) (hx : HasLaw X H P) (hs : HasLaw S (stdGaussian E) P)
    (ind : IndepFun X S P) :
    let components := fun t (z : E) => (∑ i : Fin q, ((b t).repr z (.inl i))^2,
      (b t).repr z (.inr 0))
    Measurable (fun p : T × E => components p.1 p.2) →
    HasLaw (fun ω => (X ω,components (X ω) (S ω)))
      (H.prod ((chiSquare q).prod (gaussianReal 0 1))) P := by
  intro components meas
  let f := fun p : T × E => (p.1,components p.1 p.2)
  have mf : Measurable f := measurable_fst.prodMk meas
  have transform : HasLaw f (H.prod ((chiSquare q).prod (gaussianReal 0 1)))
      (H.prod (stdGaussian E)) := by
    refine ⟨mf.aemeasurable,?_⟩
    ext A hA
    rw [Measure.map_apply mf hA,Measure.prod_apply (mf hA),Measure.prod_apply hA]
    apply lintegral_congr
    intro t
    have fixed := clrGaussianFrame (stdGaussian E) q (b t) id HasLaw.id
    exact fixed.measure_eq (measurable_prodMk_left hA)
  exact transform.comp (ind.hasLaw_prod hx hs)
end EconometricsGuide.ChowLaw
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald
/-- Align the signed coordinate with the observed first stage, taking a fixed
basis direction at zero. Parseval expresses the orthogonal component without
requiring measurability of an arbitrary completion of the direction. -/
theorem clrObservedDirection {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Measure E)
    (q : ℕ) (base : OrthonormalBasis (Fin q ⊕ Fin 1) ℝ E)
    (X S : Ω → E) (hx : HasLaw X H P) (hs : HasLaw S (stdGaussian E) P)
    (ind : IndepFun X S P) :
    let dir := fun x : E => if ‖x‖ = 0 then base (.inr 0) else ‖x‖⁻¹ • x
    let s := fun ω => ⟪dir (X ω),S ω⟫
    HasLaw (fun ω => (X ω,‖S ω‖^2-(s ω)^2,s ω))
      (H.prod ((chiSquare q).prod (gaussianReal 0 1))) P := by
  intro dir s
  let e := base (.inr 0)
  have he : ‖e‖ = 1 := base.orthonormal.norm_eq_one _
  have hd (x : E) : ‖dir x‖ = 1 := by
    dsimp only [dir]
    split_ifs with h
    · exact he
    · simp [norm_smul,h]
  let b := fun x => base.map (Submodule.reflection (ℝ ∙ (e-dir x))ᗮ)
  have align (x) : b x (.inr 0) = dir x := Submodule.reflection_sub (he.trans (hd x).symm)
  have proj (x z : E) : (b x).repr z (.inr 0) = ⟪dir x,z⟫ := by
    rw [OrthonormalBasis.repr_apply_apply,align]
  have orth (x z : E) : (∑ i : Fin q, ((b x).repr z (.inl i))^2) = ‖z‖^2-⟪dir x,z⟫^2 := by
    have h := EuclideanSpace.real_norm_sq_eq ((b x).repr z)
    rw [LinearIsometryEquiv.norm_map,Fintype.sum_sum_type] at h
    simpa [proj] using (eq_sub_of_add_eq h.symm)
  have md : Measurable dir := by
    apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
    fun_prop
  have law := clrRandomFrame P H q b X S hx hs ind (by
    simp only [orth,proj]
    fun_prop)
  simpa only [orth,proj,s] using law
end EconometricsGuide.ChowLaw
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald
/-- Using any measurable calibrated cutoff, the observed Gaussian score
test has exact rejection probability under every independent first-stage law. -/
theorem clrObservedTestSize {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Measure E) [IsProbabilityMeasure H]
    (q : ℕ) (base : OrthonormalBasis (Fin q ⊕ Fin 1) ℝ E)
    (X S : Ω → E) (hx : HasLaw X H P) (hs : HasLaw S (stdGaussian E) P)
    (ind : IndepFun X S P) (k : ℝ → ℝ) (mk : Measurable k) (α : ENNReal) :
    let lr := fun (a b t : ℝ) => (a+b-t+Real.sqrt ((a+b-t)^2+4*t*a))/2
    (∀ t ≥ 0, ((chiSquare q).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | k t < lr (p.2^2) p.1 t} = α) →
    P {ω | k (‖X ω‖^2) < (‖S ω‖^2-‖X ω‖^2+
      Real.sqrt ((‖S ω‖^2-‖X ω‖^2)^2+4*⟪X ω,S ω⟫^2))/2} = α := by
  intro lr cal
  let dir := fun x : E => if ‖x‖ = 0 then base (.inr 0) else ‖x‖⁻¹ • x
  let s := fun ω => ⟪dir (X ω),S ω⟫
  have reconstruct (x : E) : ‖x‖ • dir x = x := by
    by_cases h : x = 0
    · simp [h]
    · simp [dir,h,smul_smul]
  have innerEq (ω) : ⟪X ω,S ω⟫ = ‖X ω‖ * s ω := by
    conv_lhs => rw [← reconstruct (X ω)]
    simp [s,real_inner_smul_left]
  let A := {p : E × ℝ × ℝ | k (‖p.1‖^2) < lr (p.2.2^2) p.2.1 (‖p.1‖^2)}
  have mA : MeasurableSet A := by dsimp [A,lr]; apply measurableSet_lt <;> fun_prop
  have law := clrObservedDirection P H q base X S hx hs ind
  have rej := law.measure_eq mA
  have size : (H.prod ((chiSquare q).prod (gaussianReal 0 1))) A = α := by
    rw [Measure.prod_apply mA]
    have sect (x : E) := cal (‖x‖^2) (sq_nonneg _)
    simp [A,sect]
  convert rej.trans size using 2
  ext ω
  change k (‖X ω‖^2) < (‖S ω‖^2-‖X ω‖^2+Real.sqrt ((‖S ω‖^2-‖X ω‖^2)^2+4*⟪X ω,S ω⟫^2))/2 ↔ k (‖X ω‖^2) < lr ((s ω)^2) (‖S ω‖^2-(s ω)^2) (‖X ω‖^2)
  rw [innerEq]
  dsimp [lr]
  ring_nf
end EconometricsGuide.ChowLaw
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald EconometricsGuide.Instruments
/-- A single calibrated cutoff curve, common to all first-stage distributions,
gives the observed canonical Gaussian CLR test exact size. -/
theorem clrExactObserved {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (q : ℕ) (base : OrthonormalBasis (Fin q ⊕ Fin 1) ℝ E)
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ k : ℝ → ℝ, Measurable k ∧ Antitone k ∧
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (H : Measure E) [IsProbabilityMeasure H]
      (X S : Ω → E), HasLaw X H P → HasLaw S (stdGaussian E) P → IndepFun X S P →
      P {ω | k (‖X ω‖^2) < (‖S ω‖^2-‖X ω‖^2+
        Real.sqrt ((‖S ω‖^2-‖X ω‖^2)^2+4*⟪X ω,S ω⟫^2))/2} = ENNReal.ofReal α := by
  have support : ∀ᵐ b ∂chiSquare q, 0 ≤ b := by
    apply (ae_map_iff (show Measurable (fun x : Fin q → ℝ => ∑ i, (x i)^2) by fun_prop).aemeasurable measurableSet_Ici).2
    exact ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  haveI : CLRNullSingleton (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨k,mk,order,cal⟩ := clrCalibratedCurve (gaussianReal 0 1) (chiSquare q) support α ha hb
  refine ⟨k,mk,order,?_⟩
  intro P inst H instH X S hx hs ind
  apply clrObservedTestSize P H q base X S hx hs ind k mk
  intro t ht
  have h := congrArg ENNReal.ofReal (cal t ht)
  simpa [Measure.real,clrStatistic,ENNReal.ofReal_toReal,measure_ne_top] using h
end EconometricsGuide.ChowLaw
open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald
/-- Gaussian Hausman null with known variance difference B B*. Any
generalized inverse yields chi-square with rank(B) degrees of freedom. -/
theorem gaussianHausmanRank {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →ₗ[ℝ] F) (G : F →ₗ[ℝ] F) :
    let D := B.comp B.adjoint
    D.comp (G.comp D) = D →
    HasLaw (fun z : E => ⟪B z,G (B z)⟫) (chiSquare (finrank ℝ B.range)) (stdGaussian E) := by
  intro D gen
  have df : finrank ℝ B.kerᗮ = finrank ℝ B.range := by rw [B.orthogonal_ker,B.finrank_range_adjoint]
  rw [← df]
  apply (overidentificationLaw B.ker).congr
  apply Filter.Eventually.of_forall
  intro z
  have mem : B z ∈ D.range := B.range_self_comp_adjoint.symm ▸ B.mem_range_self z
  obtain ⟨v,hv⟩ := mem
  have solve : D (G (B z)) = B z := by
    rw [← hv]
    exact LinearMap.congr_fun gen v
  let p := B.adjoint (G (B z))
  have hp : p ∈ B.kerᗮ := B.orthogonal_ker ▸ B.adjoint.mem_range_self _
  have err : z-p ∈ B.ker := by
    change B (z-p) = 0
    rw [map_sub,sub_eq_zero]
    exact solve.symm
  have proj := Submodule.eq_starProjection_of_mem_orthogonal (K := B.kerᗮ) hp
    (by simpa using err : z-p ∈ B.kerᗮᗮ)
  rw [Submodule.starProjection_orthogonal_val] at proj
  symm
  change ‖z-B.ker.starProjection z‖^2 = ⟪B z,G (B z)⟫
  rw [proj, ← real_inner_self_eq_norm_sq]
  exact (B.adjoint_inner_right p (G (B z))).trans (by rw [show B p = B z from solve])
end EconometricsGuide.ChowLaw
open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace Topology
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald
/-- Feasible Hausman quadratic form. The estimated generalized inverse may
depend on the same observations as the fitted slopes. Consistency of that
inverse is explicit because inversion at a rank change can be discontinuous. -/
theorem feasibleHausmanRank {E F Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (iv ols : ℕ → Ω → F)
    (B : E →ₗ[ℝ] F) (G : F →L[ℝ] F) (estimate : ℕ → Ω → F →L[ℝ] F)
    (stable : TendstoInMeasure P estimate atTop (fun _ => G)) (meas : ∀ n, AEMeasurable (estimate n) P) :
    let d := fun (n : ℕ) ω => Real.sqrt n • (iv n ω - ols n ω)
    let D := B.comp B.adjoint
    D.comp (G.toLinearMap.comp D) = D →
    TendstoInDistribution d atTop B (fun _ => P) (stdGaussian E) →
    TendstoInDistribution (fun n ω => ⟪d n ω,estimate n ω (d n ω)⟫)
      atTop id (fun _ => P) (chiSquare (finrank ℝ B.range)) := by
  intro d D gen clt
  have stat := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : F × (F →L[ℝ] F) => ⟪p.1,p.2 p.1⟫) (by fun_prop) stable meas
  have law := gaussianHausmanRank B G.toLinearMap gen
  refine ⟨stat.forall_aemeasurable,aemeasurable_id,?_⟩
  convert stat.tendsto using 1
  simp only [Measure.map_id]
  exact congrArg nhds (Subtype.ext law.map_eq.symm)
/-- When the covariance is nonsingular, consistency of the estimated
covariance itself suffices to use its inverse in the statistic. -/
theorem feasibleHausmanInvertible {E F Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (iv ols : ℕ → Ω → F)
    (B : E →ₗ[ℝ] F) (D : (F →L[ℝ] F)ˣ) (cov : D.val.toLinearMap = B.comp B.adjoint)
    (H : ℕ → Ω → F →L[ℝ] F) (stable : TendstoInMeasure P H atTop (fun _ => D.val))
    (meas : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P) :
    let d := fun (n : ℕ) ω => Real.sqrt n • (iv n ω - ols n ω)
    TendstoInDistribution d atTop B (fun _ => P) (stdGaussian E) →
    TendstoInDistribution (fun n ω => ⟪d n ω,Ring.inverse (H n ω) (d n ω)⟫)
      atTop id (fun _ => P) (chiSquare (finrank ℝ B.range)) := by
  intro d clt
  have invlim : TendstoInMeasure P (fun n ω => Ring.inverse (H n ω)) atTop
      (fun _ => Ring.inverse D.val) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (meas n).aestronglyMeasurable)).2
    intro ns hn
    obtain ⟨js,hj,h⟩ := (stable.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨js,hj,h.mono fun ω hw => (NormedRing.inverse_continuousAt D).tendsto.comp hw⟩
  apply feasibleHausmanRank P iv ols B _ _ invlim meas _ clt
  rw [← cov,Ring.inverse_unit]
  ext v
  change D.val ((↑D⁻¹ : F →L[ℝ] F) (D.val v)) = D.val v
  exact congrArg (fun L : F →L[ℝ] F => D.val (L v)) D.inv_val
end EconometricsGuide.ChowLaw
