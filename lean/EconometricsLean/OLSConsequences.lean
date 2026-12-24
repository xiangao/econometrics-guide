import EconometricsLean.LinearEstimators
import EconometricsLean.Population
open Matrix MeasureTheory
open scoped Matrix
namespace EconometricsGuide.OLS
variable {n k Ω : Type*} [Fintype n] [Fintype k]

theorem gramInvertible_iff [DecidableEq k] (X : Matrix n k ℝ) :
    IsUnit (Xᵀ*X).det ↔ Function.Injective X.mulVecLin := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  change Function.Injective (Xᵀ*X).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]

/-- With an intercept in the column space, any centering constant preserves the
orthogonality of the fitted component to the residual, including the sample mean. -/
theorem centeredDecomposition (X : Matrix n k ℝ) (y : n → ℝ) (b a : k → ℝ)
    (h : ∀ c, ssr X y b ≤ ssr X y c) (intercept : X *ᵥ a = 1) (m : ℝ) :
    let center := m • (1 : n → ℝ)
    (y-center) ⬝ᵥ (y-center) =
    (X *ᵥ b-center) ⬝ᵥ (X *ᵥ b-center) + ssr X y b := by
  intro center
  have hn := (minimizesSSR_iff_normal ..).1 h
  have r : Xᵀ *ᵥ (y-X *ᵥ b) = 0 := by simp [mulVec_sub, hn]
  have orth : (y-X *ᵥ b) ⬝ᵥ center = 0 := by
    rw [show center = m • (X *ᵥ a) by rw [intercept], dotProduct_smul, dotProduct_mulVec,
      ← mulVec_transpose, r, zero_dotProduct, smul_zero]
  rw [sub_dotProduct] at orth
  have raw := uncentered_decomposition X y b h
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm center y, dotProduct_comm center (X *ᵥ b)]
  linarith

/-- Conditional unbiasedness of the matrix OLS estimator with random design. -/
theorem conditionalUnbiased [DecidableEq k] [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (X : Ω → Matrix n k ℝ) (u : n → Ω → ℝ) (β : k → ℝ) (j : k)
    (rank : ∀ᵐ ω ∂μ, IsUnit ((X ω)ᵀ * X ω).det)
    (hw : ∀ i, StronglyMeasurable[m] (fun ω => LinearEstimators.leftInverse (X ω) j i))
    (hi : ∀ i, Integrable (u i) μ)
    (hp : ∀ i, Integrable ((fun ω => LinearEstimators.leftInverse (X ω) j i) * u i) μ)
    (hz : ∀ i, μ[u i|m] =ᵐ[μ] 0) :
    μ[(fun ω => (LinearEstimators.leftInverse (X ω) *ᵥ
      (X ω *ᵥ β + fun i => u i ω)) j)|m] =ᵐ[μ] fun _ => β j := by
  apply Filter.EventuallyEq.trans (condExp_congr_ae (g := (fun _ : Ω => β j) +
    ∑ i, (fun ω => LinearEstimators.leftInverse (X ω) j i) * u i) ?_)
  · exact Population.unbiased_linearEstimate (m₀ := m₀) hm _ _ _ hw hi hp hz
  · filter_upwards [rank] with ω h
    rw [LinearEstimators.estimationError _ h]
    simp [mulVec, dotProduct, Finset.sum_apply]

/-- Exactly when the old fit remains optimal after adding a column.
With common positive SST this is the equality case of R² monotonicity. -/
theorem unchanged_iff_orthogonal (X : Matrix n k ℝ) (z y : n → ℝ) (b : k → ℝ)
    (hb : ∀ c, ssr X y b ≤ ssr X y c) :
    (∀ (c : k → ℝ) (s : ℝ), ssr X y b ≤
      (y-(X *ᵥ c+s • z)) ⬝ᵥ (y-(X *ᵥ c+s • z))) ↔ (y-X *ᵥ b) ⬝ᵥ z = 0 := by
  let A : Matrix n (Option k) ℝ := fun i j => j.elim (z i) (X i)
  let coef (c : k → ℝ) (s : ℝ) : Option k → ℝ := fun j => j.elim s c
  have fit (c : k → ℝ) (s : ℝ) : A *ᵥ coef c s = X *ᵥ c + s • z := by
    ext i
    simp [A, coef, mulVec, dotProduct, Fintype.sum_option, mul_comm, add_comm]
  have eq (c : k → ℝ) (s : ℝ) : ssr A y (coef c s) =
      (y-(X *ᵥ c+s • z)) ⬝ᵥ (y-(X *ᵥ c+s • z)) := by rw [ssr,fit]
  have old : ssr A y (coef b 0) = ssr X y b := by simp only [ssr,fit,zero_smul,add_zero]
  have rhs : Aᵀ *ᵥ (y-A *ᵥ coef b 0) = 0 ↔ (y-X *ᵥ b) ⬝ᵥ z = 0 := by
    rw [fit,zero_smul,add_zero]
    constructor
    · intro h
      have h' := congrFun h none
      simpa [A, mulVec, transpose, dotProduct_comm] using h'
    · intro h
      have hx : Xᵀ *ᵥ (y-X *ᵥ b) = 0 := by
        rw [mulVec_sub,(minimizesSSR_iff_normal ..).1 hb,sub_self]
      funext j
      cases j with
      | none => simpa [A, mulVec, transpose, dotProduct_comm] using h
      | some j => exact congrFun hx j
  rw [← rhs, mulVec_sub, sub_eq_zero, eq_comm (a := Aᵀ *ᵥ y), ← minimizesSSR_iff_normal]
  constructor
  · intro h d
    have reconstruct : coef (fun j => d (some j)) (d none) = d := by ext j; cases j <;> rfl
    rw [old, ← reconstruct,eq]
    apply h
  · intro h c s
    rw [← old, ← eq]
    apply h

/-- Ch. 1, eqs. 18–19. With full column rank, the exact condition on
the conditional mean vector is orthogonality to X. -/
theorem unbiased_iff_projectedMeanZero [DecidableEq k] (X : Matrix n k ℝ)
    (h : IsUnit (Xᵀ*X).det) (β : k → ℝ) (meanError : n → ℝ) :
    β + LinearEstimators.leftInverse X *ᵥ meanError = β ↔ Xᵀ *ᵥ meanError = 0 := by
  simp only [add_eq_left, LinearEstimators.leftInverse, ← mulVec_mulVec]
  constructor
  · intro hz
    have hv := congrArg ((Xᵀ*X).mulVec ·) hz
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.one_mul, one_mulVec, mulVec_zero] using hv
  · intro hz
    rw [hz, mulVec_zero]

/-- Random-design OLS is conditionally unbiased exactly when the conditional
error mean is orthogonal to each design column almost surely. -/
theorem conditionalUnbiasedIff [DecidableEq k] [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (X : Ω → Matrix n k ℝ) (u : n → Ω → ℝ) (β : k → ℝ)
    (rank : ∀ᵐ ω ∂μ, IsUnit ((X ω)ᵀ * X ω).det)
    (hw : ∀ j i, StronglyMeasurable[m] (fun ω => LinearEstimators.leftInverse (X ω) j i))
    (hi : ∀ i, Integrable (u i) μ)
    (hp : ∀ j i, Integrable ((fun ω => LinearEstimators.leftInverse (X ω) j i) * u i) μ) :
    (∀ j, μ[(fun ω => (LinearEstimators.leftInverse (X ω) *ᵥ
      (X ω *ᵥ β + fun i => u i ω)) j)|m] =ᵐ[μ] fun _ => β j) ↔
      ∀ᵐ ω ∂μ, (X ω)ᵀ *ᵥ (fun i => μ[u i|m] ω) = 0 := by
  let estimator := fun j ω => (LinearEstimators.leftInverse (X ω) *ᵥ
    (X ω *ᵥ β + fun i => u i ω)) j
  have row (j : k) : μ[estimator j|m] =ᵐ[μ] fun ω =>
      (β + LinearEstimators.leftInverse (X ω) *ᵥ (fun i => μ[u i|m] ω)) j := by
    apply Filter.EventuallyEq.trans (condExp_congr_ae (g := (fun _ : Ω => β j) +
      ∑ i, (fun ω => LinearEstimators.leftInverse (X ω) j i) * u i) ?_)
    · have h := Population.conditionalMean_linearEstimate (m₀ := m₀) hm (β j) _ u (hw j) hi (hp j)
      filter_upwards [h] with ω he
      simpa [mulVec, dotProduct, Finset.sum_apply] using he
    · filter_upwards [rank] with ω h
      dsimp only [estimator]
      rw [LinearEstimators.estimationError _ h]
      simp [mulVec, dotProduct, Finset.sum_apply]
  constructor
  · intro h
    filter_upwards [rank, Filter.eventually_all.mpr (fun j => (row j).symm.trans (h j))]
      with ω hr he
    exact (unbiased_iff_projectedMeanZero _ hr β _).mp (funext he)
  · intro h j
    apply (row j).trans
    filter_upwards [rank, h] with ω hr he
    exact congrFun ((unbiased_iff_projectedMeanZero _ hr β _).mpr he) j

/-- Uniform three-point counterexample to equating orthogonality with
conditional mean independence. Here the error is fully determined by X. -/
theorem orthogonal_nonzero_mean :
    let x : Fin 3 → ℝ := ![-1,0,1]
    let u : Fin 3 → ℝ := ![1,-2,1]
    (∑ i, u i) = 0 ∧ x ⬝ᵥ u = 0 ∧ u 1 ≠ 0 := by
  norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
  change -1 + (1:ℝ) = 0 ∧ -1 + (1:ℝ)*1 = 0
  norm_num

/-- Multiplying both empirical moments by 1/n leaves exactly the same
normal equations, which identifies the same coefficient under full rank. -/
theorem empiricalNormalization (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ)
    (hn : (Fintype.card n : ℝ) ≠ 0) :
    ((Fintype.card n : ℝ)⁻¹ • (Xᵀ*X)) *ᵥ b = (Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y)
      ↔ ∀ c, ssr X y b ≤ ssr X y c := by
  rw [minimizesSSR_iff_normal, mulVec_mulVec, smul_mulVec_assoc]
  constructor
  · intro h
    have hv := congrArg ((Fintype.card n : ℝ) • ·) h
    simpa [smul_smul, hn] using hv
  · intro h; rw [h]

/-- Equations 8–9. For positive total variation and an intercept, the
reported R² equals the fitted share of variation and lies in [0,1].
Taking m to be the sample mean gives the centered R². -/
theorem rSquaredExplainedShare (X : Matrix n k ℝ) (y : n → ℝ) (b a : k → ℝ)
    (fit : ∀ c, ssr X y b ≤ ssr X y c) (intercept : X *ᵥ a = 1) (m : ℝ) :
    let center := m • (1 : n → ℝ)
    let total := (y-center) ⬝ᵥ (y-center)
    let explained := (X *ᵥ b-center) ⬝ᵥ (X *ᵥ b-center)
    0 < total → 1 - ssr X y b / total = explained / total ∧
      0 ≤ explained / total ∧ explained / total ≤ 1 := by
  intro center total explained ht
  have split : total = explained + ssr X y b := centeredDecomposition X y b a fit intercept m
  have he : 0 ≤ explained := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hr : 0 ≤ ssr X y b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨?_, div_nonneg he ht.le, (div_le_one ht).mpr (by linarith)⟩
  field_simp [ht.ne']
  linarith

end EconometricsGuide.OLS
open MeasureTheory Matrix
namespace EconometricsGuide.OLS

/-- In the three-point orthogonality example the error is a measurable
quadratic function of the regressor. Conditioning on the regressor therefore
recovers the error, whose value at the middle point is minus two. -/
theorem threePointConditionalError [m₀ : MeasurableSpace (Fin 3)] [MeasurableSingletonClass (Fin 3)] (P : Measure (Fin 3)) [IsProbabilityMeasure P] :
    let x : Fin 3 → ℝ := ![-1,0,1]
    let u : Fin 3 → ℝ := ![1,-2,1]
    let m := MeasurableSpace.comap x inferInstance
    P[u|m] = u ∧ (P[u|m]) 1 = -2 := by
  intro x u m
  have hx : Measurable[m₀] x := @measurable_of_finite _ _ m₀ _ _ _ x
  have hm : m ≤ m₀ := hx.comap_le
  have mx : Measurable[m] x := Measurable.of_comap_le le_rfl
  have poly : u = fun i => 3*(x i)^2-2 := by
    funext i
    fin_cases i <;> norm_num [x,u]
  have mu : Measurable[m] u := by
    rw [poly]
    exact (measurable_const.mul (mx.pow_const 2)).sub measurable_const
  have hi : Integrable u P := Integrable.of_finite
  rw [condExp_of_stronglyMeasurable hm mu.stronglyMeasurable hi]
  exact ⟨rfl, by norm_num [u]⟩

end EconometricsGuide.OLS
