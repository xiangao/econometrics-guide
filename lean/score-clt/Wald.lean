import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace EconometricsGuide.Wald

/-- Chi-square with q degrees of freedom, defined by independent N(0,1) draws. -/
noncomputable def chiSquare (q : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin q => gaussianReal 0 1).map (fun x => ∑ i, (x i)^2)

instance (q : ℕ) : IsProbabilityMeasure (chiSquare q) :=
  ⟨by rw [chiSquare, Measure.map_apply_of_aemeasurable (show Measurable (fun x : Fin q → ℝ => ∑ i, (x i)^2) from by fun_prop).aemeasurable MeasurableSet.univ]; simp⟩

/-- Squaring the length of a standard Gaussian gives the chi-square law. -/
theorem normSquareLaw (q : ℕ) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin q) => ‖z‖^2) (chiSquare q)
      (stdGaussian (EuclideanSpace ℝ (Fin q))) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun x => EuclideanSpace.real_norm_sq_eq _

/-- Under the null the normalized restrictions have Gaussian limit C z.
A consistent estimated whitening operator removes C, so the feasible Wald
statistic has a chi-square limit with one degree of freedom per restriction. -/
theorem feasibleWald {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℕ) (R : ℕ → Ω → EuclideanSpace ℝ (Fin q))
    (C A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (whiten : Function.LeftInverse A C)
    (B : ℕ → Ω → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (nullLimit : TendstoInDistribution R atTop C (fun _ => P) (stdGaussian _))
    (consistent : TendstoInMeasure P B atTop (fun _ => A))
    (meas : ∀ n, AEMeasurable (B n) P) :
    TendstoInDistribution (fun n ω => ‖B n ω (R n ω)‖^2) atTop id
      (fun _ => P) (chiSquare q) := by
  have h := nullLimit.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun (p : EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))) => ‖p.2 p.1‖^2)
    (by fun_prop) consistent meas
  simp only [whiten _] at h
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 1
  simp [(normSquareLaw q).map_eq]

/-- Delta method for a differentiable restriction of a consistent estimator.
The limiting restriction is the derivative applied to the estimator limit. -/
theorem restrictionDelta {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (k q : ℕ) (est : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (θ : EuclideanSpace ℝ (Fin k))
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (D : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (mf : Measurable f) (df : HasFDerivAt f D θ)
    (me : ∀ n, AEMeasurable (est n) P)
    (consistent : TendstoInMeasure P est atTop (fun _ => θ))
    (Z : Ω' → EuclideanSpace ℝ (Fin k))
    (limit : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - θ))
      atTop Z (fun _ => P) Q) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (f (est n ω) - f θ))
      atTop (fun z => D (Z z)) (fun _ => P) Q := by
  let r := fun x => ‖x - θ‖⁻¹ • (f x - f θ - D (x - θ))
  have mr : Measurable r := by unfold r; fun_prop
  have atθ : Tendsto r (𝓝 θ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [r, norm_smul, Real.norm_eq_abs] using hasFDerivAt_iff_tendsto.mp df
  have m (n : ℕ) := mr.comp_aemeasurable (me n)
  have small : TendstoInMeasure P (fun n ω => r (est n ω)) atTop (fun _ => 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (m n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ms, hms, h⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ms, hms, h.mono fun ω hω => atθ.comp hω⟩
  have joint := limit.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q) => D p.1 + ‖p.1‖ • p.2)
    (by fun_prop) small m
  apply joint.congr _ (Filter.Eventually.of_forall fun z => by simp)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  change D (Real.sqrt n • (est n ω - θ)) + ‖Real.sqrt n • (est n ω - θ)‖ • r (est n ω) = _
  by_cases he : est n ω = θ
  · simp [he]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  unfold r
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), smul_smul,
    mul_inv_cancel_right₀ hn, ← smul_add, add_sub_cancel]

/-- Under the null f θ = 0 the feasible nonlinear Wald statistic converges to
chi-square when population standardization of the derivative limit is Gaussian. -/
theorem nonlinearWald {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (k q : ℕ) (est : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (θ : EuclideanSpace ℝ (Fin k))
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (D : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (mf : Measurable f) (df : HasFDerivAt f D θ)
    (me : ∀ n, AEMeasurable (est n) P)
    (consistent : TendstoInMeasure P est atTop (fun _ => θ))
    (Z : Ω' → EuclideanSpace ℝ (Fin k))
    (limit : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - θ))
      atTop Z (fun _ => P) Q)
    (null : f θ = 0) (A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (standard : HasLaw (fun z => A (D (Z z))) (stdGaussian _) Q)
    (B : ℕ → Ω → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (stable : TendstoInMeasure P B atTop (fun _ => A))
    (mB : ∀ n, AEMeasurable (B n) P) :
    TendstoInDistribution (fun (n : ℕ) ω => ‖B n ω (Real.sqrt n • f (est n ω))‖^2)
      atTop id (fun _ => P) (chiSquare q) := by
  have delta := restrictionDelta P Q k q est θ f D mf df me consistent Z limit
  simp only [null, sub_zero] at delta
  have h := delta.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) => ‖p.2 p.1‖^2)
    (by fun_prop) stable mB
  have law := (normSquareLaw q).comp standard
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 1
  simp only [Measure.map_id]
  apply congrArg nhds
  exact Subtype.ext law.map_eq.symm

/-- Profiled Gaussian regression tests use transformations N f(W/N) of a
nonnegative Wald statistic W. Unit derivative at zero preserves its null law.
Index n corresponds to sample size N = n+1. -/
theorem profileTestLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℕ) (W : ℕ → Ω → ℝ) (nonneg : ∀ n ω, 0 ≤ W n ω)
    (null : TendstoInDistribution W atTop id (fun _ => P) (chiSquare q))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0)) (zero : f 0 = 0)
    (df : HasDerivAt f 1 0) :
    TendstoInDistribution (fun (n : ℕ) ω => (n+1:ℝ) * f (W n ω / (n+1:ℝ)))
      atTop id (fun _ => P) (chiSquare q) := by
  let g := fun x : ℝ => dslope f 0 |x|
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases h : |x| = 0
    · apply ContinuousAt.comp (g := dslope f 0) _ continuous_abs.continuousAt
      rw [h]
      exact continuousAt_dslope_same.2 df.differentiableAt
    · exact ((continuousWithinAt_dslope_of_ne h).2 (hf _ (abs_nonneg x))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨continuous_abs.continuousAt, Filter.Eventually.of_forall fun y => abs_nonneg y⟩)
  have small : TendstoInMeasure P (fun (n : ℕ) _ => (n+1:ℝ)⁻¹) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    exact Filter.Eventually.of_forall fun _ => tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have law := null.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * g (p.1*p.2)) (by fun_prop) small (fun _ => aemeasurable_const)
  apply law.congr _ (Filter.Eventually.of_forall fun z => by simp [g, df.deriv])
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  change W n ω * dslope f 0 |W n ω * (n+1:ℝ)⁻¹| = _
  rw [abs_of_nonneg (mul_nonneg (nonneg n ω) (by positivity)), ← div_eq_mul_inv]
  have eqn := sub_smul_dslope f 0 (W n ω / (n+1:ℝ))
  simp only [sub_zero, smul_eq_mul, zero] at eqn
  dsimp only
  rw [← eqn]
  field_simp

/-- In the Gaussian linear model with profiled variance the SSR ratio is
1 + W/N. Both the likelihood-ratio and restricted-score statistic therefore
have the Wald null limit. -/
theorem gaussianLRLM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℕ) (W : ℕ → Ω → ℝ) (nonneg : ∀ n ω, 0 ≤ W n ω)
    (null : TendstoInDistribution W atTop id (fun _ => P) (chiSquare q)) :
    TendstoInDistribution (fun (n : ℕ) ω => (n+1:ℝ) * Real.log (1 + W n ω / (n+1:ℝ)))
      atTop id (fun _ => P) (chiSquare q) ∧
    TendstoInDistribution (fun (n : ℕ) ω => (n+1:ℝ) * ((W n ω / (n+1:ℝ)) / (1 + W n ω / (n+1:ℝ))))
      atTop id (fun _ => P) (chiSquare q) := by
  constructor
  · apply profileTestLimit P q W nonneg null (fun x => Real.log (1+x))
    · exact (continuousOn_const.add continuousOn_id).log (fun x hx => by
        change 0 ≤ x at hx
        change 1 + x ≠ 0
        linarith)
    · simp
    · simpa using (((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num))
  · apply profileTestLimit P q W nonneg null (fun x => x/(1+x))
    · exact continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun x hx => by
        change 0 ≤ x at hx
        change 1 + x ≠ 0
        linarith)
    · simp
    · simpa [Pi.div_def] using ((hasDerivAt_id (0:ℝ)).div ((hasDerivAt_id (0:ℝ)).const_add 1) (by norm_num))

/-- In coordinates standardized by the information matrix, the null fixes
the first coordinate block at zero. Controlling the likelihood approximation
at the two fits and the two quadratic optima bounds the LR error. -/
theorem quadraticLRBound {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (l : E → F → ℝ) (z u : E) (v a b : F) (c ε : ℝ)
    (unrestricted : l z v ≤ l u a) (restricted : l 0 v ≤ l 0 b)
    (approx : ∀ x y, ((x = z ∧ y = v) ∨ (x = u ∧ y = a) ∨
      (x = 0 ∧ y = v) ∨ (x = 0 ∧ y = b)) →
      |l x y - (c - (‖x-z‖^2 + ‖y-v‖^2)/2)| ≤ ε) :
    |2*(l u a-l 0 b) - ‖z‖^2| ≤ 4*ε := by
  have hu := abs_le.mp (approx u a (by simp))
  have hr := abs_le.mp (approx 0 b (by simp))
  have hz := abs_le.mp (approx z v (by simp))
  have hv := abs_le.mp (approx 0 v (by simp))
  simp only [sub_self, norm_zero, zero_sub, norm_neg] at hu hr hz hv
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg ‖u-z‖, sq_nonneg ‖a-v‖, sq_nonneg ‖b-v‖]

/-- Likelihood-ratio null limit from a local quadratic approximation.
The approximation error at the two fits and quadratic optima vanishes in
probability. The standardized score in the restriction directions has a
standard Gaussian limit; the nuisance score need not be independent of it. -/
theorem quadraticLR {Ω F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup F]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : ℕ)
    (l : ℕ → Ω → EuclideanSpace ℝ (Fin q) → F → ℝ)
    (z u : ℕ → Ω → EuclideanSpace ℝ (Fin q)) (v a b : ℕ → Ω → F)
    (c ε : ℕ → Ω → ℝ)
    (null : TendstoInDistribution z atTop id (fun _ => P) (stdGaussian _))
    (small : TendstoInMeasure P ε atTop (fun _ => 0))
    (hu : ∀ n, ∀ᵐ ω ∂P, l n ω (z n ω) (v n ω) ≤ l n ω (u n ω) (a n ω))
    (hr : ∀ n, ∀ᵐ ω ∂P, l n ω 0 (v n ω) ≤ l n ω 0 (b n ω))
    (approx : ∀ n, ∀ᵐ ω ∂P, ∀ x y, ((x = z n ω ∧ y = v n ω) ∨
      (x = u n ω ∧ y = a n ω) ∨ (x = 0 ∧ y = v n ω) ∨ (x = 0 ∧ y = b n ω)) →
      |l n ω x y - (c n ω - (‖x-z n ω‖^2 + ‖y-v n ω‖^2)/2)| ≤ ε n ω)
    (meas : ∀ n, AEMeasurable (fun ω => 2*(l n ω (u n ω) (a n ω) - l n ω 0 (b n ω))) P) :
    TendstoInDistribution (fun n ω => 2*(l n ω (u n ω) (a n ω) - l n ω 0 (b n ω)))
      atTop id (fun _ => P) (chiSquare q) := by
  have h := null.continuous_comp (g := fun x => ‖x‖^2) (by fun_prop)
  have base : TendstoInDistribution (fun n ω => ‖z n ω‖^2) atTop id (fun _ => P) (chiSquare q) := by
    refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert h.tendsto using 1
    simp [Function.comp_def, (normSquareLaw q).map_eq]
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ base _ meas
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((meas n).sub (base.forall_aemeasurable n)).aestronglyMeasurable)).2
  intro ns hs
  obtain ⟨ms, hms, he⟩ := (small.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [he, ae_all_iff.2 hu, ae_all_iff.2 hr, ae_all_iff.2 approx] with ω e U R A
  apply squeeze_zero_norm' _ (by simpa using e.const_mul 4)
  exact Filter.Eventually.of_forall fun j =>
    quadraticLRBound _ _ _ _ _ _ _ _ (U (ns (ms j))) (R _) (A _)

/-- Score-test null law with nuisance parameters. The two score expansions
use the cross information C and nuisance information H. The restricted
nuisance score is zero, which eliminates the fitted nuisance displacement.
The limiting covariance used for whitening is that of the efficient score. -/
theorem restrictedScoreTest {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (q k : ℕ)
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin k))
    (Z : Ω' → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin k))
    (clt : TendstoInDistribution S atTop Z (fun _ => P) Q)
    (C : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (H K : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (inv : Function.LeftInverse K H)
    (shift : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (score : ℕ → Ω → EuclideanSpace ℝ (Fin q))
    (r : ℕ → Ω → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin k))
    (small : TendstoInMeasure P r atTop (fun _ => 0))
    (mr : ∀ n, AEMeasurable (r n) P)
    (stationary : ∀ n, ∀ᵐ ω ∂P, H (shift n ω) = (S n ω).2 + (r n ω).2)
    (expand : ∀ n, ∀ᵐ ω ∂P, score n ω = (S n ω).1 - C (shift n ω) + (r n ω).1)
    (A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (standard : HasLaw (fun z => A ((Z z).1 - C (K (Z z).2))) (stdGaussian _) Q)
    (B : ℕ → Ω → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (stable : TendstoInMeasure P B atTop (fun _ => A)) (mB : ∀ n, AEMeasurable (B n) P) :
    TendstoInDistribution (fun n ω => ‖B n ω (score n ω)‖^2)
      atTop id (fun _ => P) (chiSquare q) := by
  have both := clt.add_of_tendstoInMeasure_const small mr
  have eff := both.continuous_comp (g := fun p => p.1 - C (K p.2)) (by fun_prop)
  have reduced : TendstoInDistribution score atTop (fun z => (Z z).1 - C (K (Z z).2))
      (fun _ => P) Q := by
    apply eff.congr _ (Filter.Eventually.of_forall fun z => by simp [Function.comp_def])
    intro n
    filter_upwards [stationary n, expand n] with ω hs he
    change (S n ω).1 + (r n ω).1 - C (K ((S n ω).2 + (r n ω).2)) = _
    rw [← hs, inv _, he]
    abel
  have h := reduced.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin q) ×
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) => ‖p.2 p.1‖^2)
    (by fun_prop) stable mB
  have law := (normSquareLaw q).comp standard
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 1
  simp only [Measure.map_id]
  exact congrArg nhds (Subtype.ext law.map_eq.symm)

/-- Signed studentized contrast. A Gaussian limit for the centered,
root-sample-size-scaled contrast and a consistent estimate of its positive
asymptotic variance give the standard normal null law. -/
theorem studentizedContrast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X V : ℕ → Ω → ℝ) (v : NNReal) (hv : 0 < v)
    (clt : TendstoInDistribution X atTop id (fun _ => P) (gaussianReal 0 v))
    (consistent : TendstoInMeasure P V atTop (fun _ => (v:ℝ)))
    (meas : ∀ n, AEMeasurable (V n) P) :
    TendstoInDistribution (fun n ω => X n ω / Real.sqrt (V n ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hpos : 0 < (v:ℝ) := by exact_mod_cast hv
  have reciprocal : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) v :=
    Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.2 hpos).ne'
  have mi (n : ℕ) : AEMeasurable (fun ω => (Real.sqrt (V n ω))⁻¹) P := by fun_prop
  have invLimit : TendstoInMeasure P (fun n ω => (Real.sqrt (V n ω))⁻¹) atTop
      (fun _ => (Real.sqrt v)⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mi n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ms, hm, h⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ms, hm, h.mono fun ω hω => reciprocal.tendsto.comp hω⟩
  have joint := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1*z.2) (by fun_prop) invLimit mi
  simp only [← div_eq_mul_inv, id_eq] at joint
  have variance : NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) = v :=
    Subtype.ext (Real.sq_sqrt v.2)
  have push := gaussianReal_map_div_const (μ := 0) (v := v) (Real.sqrt v)
  rw [variance, div_self hv.ne', zero_div] at push
  refine ⟨joint.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert joint.tendsto using 1
  simp [push]

open RealInnerProductSpace

/-- OLS contrast with a HAC sandwich standard error. The estimated loading
is the inverse Gram matrix applied to the contrast. The score CLT may come
from dependent sampling. Both the loading and the long-run covariance may
be estimated from the same observations as the normalized score. -/
theorem hacContrast {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (k : ℕ) (score : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Z : Ω' → EuclideanSpace ℝ (Fin k))
    (clt : TendstoInDistribution score atTop Z (fun _ => P) Q)
    (w : EuclideanSpace ℝ (Fin k)) (S : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (V : NNReal) (pos : 0 < V) (variance : ⟪w,S w⟫ = V)
    (gauss : HasLaw (fun z => ⟪w,Z z⟫) (gaussianReal 0 V) Q)
    (est : ℕ → Ω → EuclideanSpace ℝ (Fin k) × (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)))
    (consistent : TendstoInMeasure P est atTop (fun _ => (w,S)))
    (meas : ∀ n, AEMeasurable (est n) P) :
    TendstoInDistribution (fun n ω => ⟪(est n ω).1,score n ω⟫ /
      Real.sqrt ⟪(est n ω).1,(est n ω).2 (est n ω).1⟫) atTop id (fun _ => P) (gaussianReal 0 1) := by
  let v := fun p : EuclideanSpace ℝ (Fin k) × (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) =>
    ⟪p.1,p.2 p.1⟫
  have cv : Continuous v := by unfold v; fun_prop
  have mv (n : ℕ) := cv.measurable.comp_aemeasurable (meas n)
  have vs : TendstoInMeasure P (fun n ω => v (est n ω)) atTop (fun _ => (V:ℝ)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mv n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ms, hm, h⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ms, hm, h.mono fun ω hω => by simpa [v, variance, Function.comp_def] using (cv.tendsto (w,S)).comp hω⟩
  apply studentizedContrast P _ _ V pos _ vs mv
  have h := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin k) ×
      (EuclideanSpace ℝ (Fin k) × (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))) =>
      ⟪p.2.1,p.1⟫) (by fun_prop) consistent meas
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 1
  simp [gauss.map_eq]

/-- Chapter 4. Under a joint centered estimator limit at the same parameter,
standardize the IV-minus-OLS difference on its q nondegenerate directions.
The feasible statistic uses an estimated rectangular standardizing map. -/
theorem hausmanNull {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (k q : ℕ) (iv ols : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (θ : EuclideanSpace ℝ (Fin k))
    (Z : Ω' → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))
    (joint : TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt n • (iv n ω - θ), Real.sqrt n • (ols n ω - θ)))
      atTop Z (fun _ => P) Q)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (standard : HasLaw (fun z => A ((Z z).1 - (Z z).2)) (stdGaussian _) Q)
    (B : ℕ → Ω → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (stable : TendstoInMeasure P B atTop (fun _ => A))
    (mB : ∀ n, AEMeasurable (B n) P) :
    TendstoInDistribution (fun (n : ℕ) ω => ‖B n ω (Real.sqrt n • (iv n ω - ols n ω))‖^2)
      atTop id (fun _ => P) (chiSquare q) := by
  have diff := joint.continuous_comp (g := fun p => p.1 - p.2) (by fun_prop)
  have h := diff.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin k) ×
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)) => ‖p.2 p.1‖^2)
    (by fun_prop) stable mB
  simp only [Function.comp_def, ← smul_sub, sub_sub_sub_cancel_right] at h
  have law := (normSquareLaw q).comp standard
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 1
  simp only [Measure.map_id]
  apply congrArg nhds
  exact Subtype.ext law.map_eq.symm

/-- Chapter 5. With a standard normal regressor X and Y = X²−1 the
covariance vanishes, while the conditional mean differs from zero almost surely. -/
theorem gaussianQuadraticRegression :
    let P := gaussianReal 0 1
    let Y := fun x : ℝ => x^2 - 1
    (∫ x, Y x ∂P) = 0 ∧ covariance id Y P = 0 ∧
      ∀ᵐ x ∂P, (P[Y|MeasurableSpace.comap (id : ℝ → ℝ) inferInstance]) x ≠ 0 := by
  intro P Y
  have sq : Integrable (fun x : ℝ => x^2) P := (memLp_id_gaussianReal 2).integrable_sq
  have second : ∫ x : ℝ, x^2 ∂P = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [P] using h
  have center : ∫ x, Y x ∂P = 0 := by
    dsimp only [Y]
    rw [integral_sub sq (integrable_const _), second, integral_const]
    simp
  refine ⟨center, ?_, ?_⟩
  · let f := fun x : ℝ => x * (x^2 - 1)
    have reflection : P.map (fun x : ℝ => -x) = P := by simp [P, gaussianReal_map_neg]
    have odd : (fun x : ℝ => f (-x)) = fun x => -f x := by funext x; dsimp [f]; ring
    have h : ∫ x, f x ∂P = -(∫ x, f x ∂P) := by
      calc
        _ = ∫ x, f x ∂P.map (fun x : ℝ => -x) := by rw [reflection]
        _ = _ := by rw [integral_map (by fun_prop) (by dsimp [f]; fun_prop), odd, integral_neg]
    unfold covariance
    rw [center]
    simpa [P, Y, f, integral_id_gaussianReal] using (show (∫ x, f x ∂P) = 0 by linarith)
  · have iy : Integrable Y P := sq.sub (integrable_const _)
    haveI : NullSingletonClass P := nullSingletonClass_gaussianReal (by norm_num)
    rw [MeasurableSpace.comap_id, condExp_of_stronglyMeasurable le_rfl
      (by dsimp [Y]; fun_prop) iy]
    filter_upwards [P.ae_ne 1, P.ae_ne (-1)] with x hp hn
    change x^2 - 1 ≠ 0
    intro h
    have fac : (x-1)*(x+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp fac with h | h
    · exact hp (by linarith)
    · exact hn (by linarith)

/-- Chapter 5, equation 14. Differentiating the centered Gaussian moment
generating function four times gives the fourth central moment and kurtosis. -/
theorem gaussianKurtosis (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    (∫ x, (x-μ)^4 ∂gaussianReal μ v) = 3*(v:ℝ)^2 ∧
    (∫ x, (x-μ)^4 ∂gaussianReal μ v) / (∫ x, (x-μ)^2 ∂gaussianReal μ v)^2 = 3 := by
  let a := (v : ℝ)
  let f := fun t : ℝ => Real.exp (a*t^2/2)
  have df (t : ℝ) : HasDerivAt f (a*t*f t) t := by
    convert (((((hasDerivAt_id t).pow 2).const_mul a).div_const 2).exp) using 1 <;> simp [f] <;> ring
  have d1 : deriv f = fun t => a*t*f t := funext fun t => (df t).deriv
  have d2 : deriv (fun t => a*t*f t) = fun t => a*f t + a^2*t^2*f t := by
    funext t
    have h := (((hasDerivAt_id t).const_mul a).mul (df t)).deriv
    simp only [Pi.mul_def, id_eq, mul_one] at h
    rw [h]; ring
  have d3 : deriv (fun t => a*f t + a^2*t^2*f t) =
      fun t => 3*a^2*t*f t + a^3*t^3*f t := by
    funext t
    have h := (((df t).const_mul a).add (((((hasDerivAt_id t).pow 2).const_mul (a^2))).mul (df t))).deriv
    simp only [Pi.mul_def, Pi.add_def, Pi.pow_def, id_eq] at h
    rw [h]; ring
  have d4 := (((((hasDerivAt_id (0:ℝ)).const_mul (3*a^2)).mul (df 0))).add
    ((((hasDerivAt_id (0:ℝ)).pow 3).const_mul (a^3)).mul (df 0))).deriv
  have fourth : (∫ x, (x-μ)^4 ∂gaussianReal μ v) = 3*a^2 := by
    calc
      _ = ∫ x, x^4 ∂(gaussianReal μ v).map (fun x => x-μ) := by rw [integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ x, x^4 ∂gaussianReal 0 v := by simp [gaussianReal_map_sub_const]
      _ = iteratedDeriv 4 (mgf (fun x => x) (gaussianReal 0 v)) 0 := by rw [iteratedDeriv_mgf_zero] <;> simp
      _ = _ := by
        rw [mgf_fun_id_gaussianReal]
        simp only [zero_mul, zero_add]
        change iteratedDeriv 4 f 0 = _
        simp only [iteratedDeriv_succ, iteratedDeriv_zero, d1, d2, d3]
        simpa [f, Pi.mul_def, Pi.add_def, Pi.pow_def] using d4
  have second := variance_fun_id_gaussianReal (μ := μ) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at second
  simp only [integral_id_gaussianReal] at second
  refine ⟨fourth, ?_⟩
  rw [fourth, second]
  dsimp [a]
  field_simp

/-- Reciprocal moments of a unit-rate gamma density, used for the random
variance in the Student t representation. -/
theorem gammaReciprocalMoment (a p : ℝ) (hp : p < a) :
    ∫ x in Set.Ioi (0:ℝ), x ^ (-p) * gammaPDFReal a 1 x =
      Real.Gamma (a-p) / Real.Gamma a := by
  calc
    _ = ∫ x in Set.Ioi (0:ℝ), (1 / Real.Gamma a) *
        (x ^ (a-p-1) * Real.exp (-(1*x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have pos : 0 < x := hx
      dsimp only
      simp only [gammaPDFReal, if_pos pos.le, Real.one_rpow]
      rw [
        show a-p-1 = -p+(a-1) by ring, Real.rpow_add pos]
      ring
    _ = _ := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hp) one_pos]
      simp; ring

/-- For ν degrees of freedom write a = ν/2. Given a unit-rate gamma
draw x of shape a, the centered normal mixture has conditional variance
a/x and conditional fourth moment 3(a/x)². Integrating their ratio of
moments gives the Student t kurtosis. -/
theorem studentMixtureKurtosis (ν : ℝ) (hν : 4 < ν) :
    let a := ν/2
    let m2 := a * ∫ x in Set.Ioi (0:ℝ), x ^ (-(1:ℝ)) * gammaPDFReal a 1 x
    let m4 := 3*a^2 * ∫ x in Set.Ioi (0:ℝ), x ^ (-(2:ℝ)) * gammaPDFReal a 1 x
    m2 = ν/(ν-2) ∧ m4 / m2^2 = 3 + 6/(ν-4) := by
  intro a m2 m4
  have ha : 2 < a := by dsimp [a]; linarith
  have g1 := Real.Gamma_add_one (s := a-1) (by linarith)
  have g2 := Real.Gamma_add_one (s := a-2) (by linarith)
  rw [sub_add_cancel] at g1
  rw [show a-2+1 = a-1 by ring] at g2
  have gp := Real.Gamma_pos_of_pos (show 0 < a-2 by linarith)
  dsimp only [m2,m4]
  rw [gammaReciprocalMoment a 1 (by linarith), gammaReciprocalMoment a 2 ha, g1, g2]
  have rel : ν = 2*a := by dsimp [a]; ring
  rw [rel, show 2*a-4 = 2*(a-2) by ring, show 2*a-2 = 2*(a-1) by ring]
  constructor <;> field_simp [ne_of_gt gp, show a ≠ 0 by linarith,
    show a-1 ≠ 0 by linarith, show a-2 ≠ 0 by linarith,
    show 2*a-2 ≠ 0 by linarith, show 2*a-4 ≠ 0 by linarith] <;> ring

/-- The Student t density with 2a degrees of freedom, obtained by
integrating the centered Gaussian density with variance a/x against
the unit-rate gamma density with shape a. -/
theorem studentMixtureDensity (a y : ℝ) (ha : 0 < a) :
    ∫ x in Set.Ioi (0:ℝ), gaussianPDFReal 0 (a/x).toNNReal y * gammaPDFReal a 1 x =
      Real.Gamma (a+1/2) / (Real.sqrt (2*Real.pi*a) * Real.Gamma a) *
        (1 + y^2/(2*a)) ^ (-(a+1/2)) := by
  let b := 1 + y^2/(2*a)
  let s := a + 1/2
  let c := (Real.sqrt (2*Real.pi*a))⁻¹ / Real.Gamma a
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  calc
    _ = ∫ x in Set.Ioi (0:ℝ), c * (x ^ (s-1) * Real.exp (-(b*x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hp : 0 < x := hx
      dsimp only
      rw [gaussianPDFReal, gammaPDFReal, if_pos hp.le, Real.coe_toNNReal _ (div_nonneg ha.le hp.le),
        sub_zero, Real.one_rpow, one_mul]
      have root : Real.sqrt (2*Real.pi*(a/x)) = Real.sqrt (2*Real.pi*a) / Real.sqrt x := by
        rw [← Real.sqrt_div (by positivity : 0 ≤ 2*Real.pi*a)]
        congr 1
        ring
      have powers : x ^ (s-1) = Real.sqrt x * x^(a-1) := by
        rw [show s-1 = 1/2+(a-1) by dsimp [s]; ring, Real.rpow_add hp, Real.sqrt_eq_rpow]
      have exponent : -(b*x) = -(y^2)/(2*(a/x)) + -x := by
        dsimp [b]; field_simp; ring
      rw [root, powers, exponent, Real.exp_add]
      dsimp [c]
      rw [inv_div]
      ring
    _ = _ := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hb, one_div,
        Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
      dsimp [c,s,b]
      ring

/-- Chapter 5. Two laws with exponential moments around zero and equal
raw moments of every order coincide. Analytic continuation is needed
only on their common strip, which contains the imaginary axis. -/
theorem equalLawsOfMoments (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : 0 ∈ interior (integrableExpSet id P)) (hq : 0 ∈ interior (integrableExpSet id Q))
    (moments : ∀ n : ℕ, ∫ x, x^n ∂P = ∫ x, x^n ∂Q) : P = Q := by
  have hp' : (0 : ℂ).re ∈ interior (integrableExpSet id P) := hp
  have hq' : (0 : ℂ).re ∈ interior (integrableExpSet id Q) := hq
  have dp (n : ℕ) : iteratedDeriv n (complexMGF id P) 0 = iteratedDeriv n (complexMGF id Q) 0 := by
    rw [iteratedDeriv_complexMGF hp', iteratedDeriv_complexMGF hq']
    simpa [← Complex.ofReal_pow, integral_complex_ofReal] using congrArg Complex.ofReal (moments n)
  have sp := (analyticAt_complexMGF hp').hasFPowerSeriesAt
  have sq := (analyticAt_complexMGF hq').hasFPowerSeriesAt
  simp_rw [dp] at sp
  have near := (show HasFPowerSeriesAt (complexMGF id P - complexMGF id Q) 0 0 by
    simpa only [sub_self] using sp.sub sq).eventually_eq_zero
  let strip := {z : ℂ | z.re ∈ interior (integrableExpSet id P) ∩ interior (integrableExpSet id Q)}
  have cp : Convex ℝ (interior (integrableExpSet id P)) := convex_integrableExpSet.interior
  have cq : Convex ℝ (interior (integrableExpSet id Q)) := convex_integrableExpSet.interior
  have connected : IsPreconnected strip := ((cp.inter cq).linear_preimage Complex.reLm).isPreconnected
  have eq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ (complexMGF id P) strip from fun z hz => analyticAt_complexMGF hz.1)
    (show AnalyticOnNhd ℂ (complexMGF id Q) strip from fun z hz => analyticAt_complexMGF hz.2)
    connected (show (0 : ℂ) ∈ strip from ⟨hp,hq⟩)
    (near.mono fun z hz => sub_eq_zero.mp hz)
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply eq
  simpa [strip] using And.intro hp hq

/-- Tonelli's theorem for the nonnegative even-moment expansion of cosh.
The identity remains valid when the hyperbolic cosine has infinite mean. -/
private theorem coshMomentSeries (P : Measure ℝ) (t : ℝ)
    (finite : ∀ n : ℕ, Integrable (fun x : ℝ => x^(2*n)) P) :
    ∫⁻ x, ENNReal.ofReal (Real.cosh (t*x)) ∂P =
      ∑' n : ℕ, ENNReal.ofReal ((t^(2*n) / (2*n).factorial) * ∫ x, x^(2*n) ∂P) := by
  let term := fun (n : ℕ) (x : ℝ) => (t*x)^(2*n) / (2*n).factorial
  have pos (n : ℕ) (x : ℝ) : 0 ≤ term n x := by dsimp [term]; rw [pow_mul]; positivity
  have expand (x : ℝ) : ENNReal.ofReal (Real.cosh (t*x)) = ∑' n, ENNReal.ofReal (term n x) := by
    rw [Real.cosh_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (fun n => pos n x) (Real.hasSum_cosh _).summable]
  simp_rw [expand]
  rw [lintegral_tsum (by intro n; dsimp [term]; fun_prop)]
  congr 1
  funext n
  have eqterm : term n = fun x => (t^(2*n) / (2*n).factorial) * x^(2*n) := by
    funext x; dsimp [term]; rw [mul_pow]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable (term n) P by
    rw [eqterm]; exact (finite n).const_mul _) (.of_forall (pos n)), eqterm, integral_const_mul]

/-- Chapter 5. Exponential integrability near zero for the reference law
suffices for determinacy among all laws having the same finite moments. -/
theorem momentDeterminate (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : 0 ∈ interior (integrableExpSet id P))
    (finite : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) Q)
    (moments : ∀ n : ℕ, ∫ x, x^n ∂P = ∫ x, x^n ∂Q) : P = Q := by
  apply equalLawsOfMoments P Q hp _ moments
  rw [mem_interior_iff_mem_nhds] at hp ⊢
  have neg := (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  have both : ∀ᶠ t in 𝓝 (0:ℝ), -t ∈ integrableExpSet id P := neg (by simpa using hp)
  filter_upwards [hp,both] with t ht hn
  have cosine : Integrable (fun x : ℝ => Real.cosh (t*x)) P := by
    have negInt : Integrable (fun x : ℝ => Real.exp (-(t*x))) P := by
      simpa [integrableExpSet, neg_mul] using hn
    have posInt : Integrable (fun x : ℝ => Real.exp (t*x)) P := ht
    simpa [Real.cosh_eq] using (posInt.add negInt).div_const 2
  have same := coshMomentSeries P t (fun n => integrable_pow_of_mem_interior_integrableExpSet
    (mem_interior_iff_mem_nhds.mpr hp) (2*n))
  simp_rw [moments] at same
  rw [← coshMomentSeries Q t (fun n => finite (2*n))] at same
  have cq : Integrable (fun x : ℝ => Real.cosh (t*x)) Q := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.cosh_pos _).le)).2 ?_⟩
    rw [← same]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.cosh_pos _).le)).1 cosine.2
  apply (cq.const_mul 2).mono' (by fun_prop)
  filter_upwards [] with x
  change ‖Real.exp (t*x)‖ ≤ 2 * Real.cosh (t*x)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.cosh_eq]
  linarith [Real.exp_pos (-(t*x))]

/-- Chapter 5, lognormal indeterminacy. In normal log coordinates the
sine perturbation is orthogonal to every nonnegative integer power of exp. -/
theorem lognormalSineMoment (n : ℕ) :
    ∫ x, Real.exp x ^ n * Real.sin (Real.pi*x) ∂gaussianReal 0 1 = 0 := by
  let z : ℂ := ⟨n, Real.pi⟩
  have hi := integrable_cexp_mul_of_re_mem_integrableExpSet
    (μ := gaussianReal 0 1) (z := z) aemeasurable_id (by simp [integrableExpSet_id_gaussianReal])
  have eqn := integral_im hi
  change (∫ x : ℝ, (Complex.exp (z*x)).im ∂gaussianReal 0 1) =
    (complexMGF id (gaussianReal 0 1) z).im at eqn
  rw [complexMGF_id_gaussianReal] at eqn
  have phase : (z^2/2).im = n*Real.pi := by
    simp [z, pow_two, Complex.mul_im]; ring
  simpa [Complex.exp_im, phase, Complex.mul_re, Complex.mul_im, z,
    Real.exp_nat_mul, Real.sin_nat_mul_pi] using eqn

/-- The nonnegative weight 1 + sin(πx) preserves all lognormal moments,
including total mass at order zero. Both moment integrals are finite. -/
theorem lognormalPerturbedMoments (n : ℕ) :
    let P := gaussianReal 0 1
    let w := fun x => 1 + Real.sin (Real.pi*x)
    let f := fun x => Real.exp x ^ n
    (∀ x, 0 ≤ w x) ∧ Integrable (fun x => f x * w x) P ∧
      ∫ x, f x * w x ∂P = ∫ x, f x ∂P := by
  intro P w f
  have hi : Integrable f P := by
    simpa [f, Real.exp_nat_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (n : ℝ)
  have hs := hi.mul_bdd (c := 1) (g := fun x => Real.sin (Real.pi*x)) (by fun_prop)
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨Real.neg_one_le_sin (Real.pi*x), Real.sin_le_one _⟩)
  have split : (fun x => f x * w x) = fun x => f x + f x * Real.sin (Real.pi*x) := by
    funext x; dsimp [w]; ring
  refine ⟨fun x => by dsimp [w]; linarith [Real.neg_one_le_sin (Real.pi*x)], ?_, ?_⟩
  · rw [split]; exact hi.add hs
  · rw [split, integral_add hi hs, show (∫ x, f x * Real.sin (Real.pi*x) ∂P) = 0 from lognormalSineMoment n, add_zero]

/-- Chapter 5. A second probability law agrees with the standard lognormal
in all raw moments, but gives strictly more mass to (1, exp 1). -/
theorem lognormalIndeterminate :
    let L := (gaussianReal 0 1).map Real.exp
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
      L (Set.Ioo 1 (Real.exp 1)) < Q (Set.Ioo 1 (Real.exp 1)) ∧
      ∀ n : ℕ, ∫ y, y^n ∂Q = ∫ y, y^n ∂L := by
  intro L
  let P := gaussianReal 0 1
  let w := fun x => 1 + Real.sin (Real.pi*x)
  let d := fun x => ENNReal.ofReal (w x)
  let R := P.withDensity d
  have md : Measurable d := by dsimp [d,w]; fun_prop
  have h0 := lognormalPerturbedMoments 0
  have iw : Integrable w P := by simpa [P,w] using h0.2.1
  have mass : ∫ x, w x ∂P = 1 := by simpa [P,w] using h0.2.2
  have nonneg : ∀ x, 0 ≤ w x := h0.1
  haveI : IsProbabilityMeasure R := ⟨by
    change P.withDensity d Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ x, ENNReal.ofReal (w x) ∂P = 1
    rw [← ofReal_integral_eq_lintegral_ofReal iw (.of_forall nonneg), mass, ENNReal.ofReal_one]⟩
  refine ⟨R.map Real.exp, ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩, ?_, ?_⟩
  · have pre : Real.exp ⁻¹' Set.Ioo 1 (Real.exp 1) = Set.Ioo 0 1 := by
      ext x; simp [Set.mem_Ioo, Real.one_lt_exp_iff]
    change P.map _ _ < R.map _ _
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioo, Measure.map_apply (by fun_prop) measurableSet_Ioo, pre]
    change P _ < P.withDensity d _
    rw [withDensity_apply _ measurableSet_Ioo]
    have nz : P (Set.Ioo (0:ℝ) 1) ≠ 0 := by
      intro h
      have bad := gaussianReal_absolutelyContinuous' 0 (v := 1) (by norm_num) h
      simpa using bad
    have h := lintegral_strict_mono (μ := P.restrict (Set.Ioo 0 1))
      (f := fun _ => 1) (g := d) (mt Measure.restrict_eq_zero.mp nz) md.aemeasurable
      (by simp) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        change 1 < ENNReal.ofReal (1 + Real.sin (Real.pi*x))
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one |>.2
        have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
          (show Real.pi*x < Real.pi by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hx.2)])
        linarith)
    simpa using h
  · intro n
    rw [integral_map (by fun_prop) (by fun_prop)]
    change _ = ∫ y, y^n ∂P.map Real.exp
    rw [integral_map (by fun_prop) (by fun_prop)]
    change (∫ x, Real.exp x ^ n ∂P.withDensity d) = _
    rw [integral_withDensity_eq_integral_toReal_smul md (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hd (x : ℝ) : (d x).toReal = w x := ENNReal.toReal_ofReal (nonneg x)
    simp_rw [hd, smul_eq_mul]
    simpa [mul_comm, w,P] using
      (lognormalPerturbedMoments n).2.2

end EconometricsGuide.Wald
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace EconometricsGuide.Instruments
/-- Chapter 4, equation 14. Joint convergence of the two normalized IV
scores passes to their ratio if the limiting denominator has no atom at
zero. The finite-sample denominators may vanish. -/
theorem weakScoreRatio {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ × ℝ) (Z : Ω' → ℝ × ℝ)
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q)
    (nz : ∀ᵐ w ∂Q, (Z w).2 ≠ 0) :
    TendstoInDistribution (fun n w => (X n w).1/(X n w).2) atTop
      (fun w => (Z w).1/(Z w).2) (fun _ => P) Q := by
  let f := fun x : ℝ × ℝ => x.1/x.2
  have mf : Measurable f := measurable_fst.div measurable_snd
  refine ⟨fun n => mf.comp_aemeasurable (h.forall_aemeasurable n),
    mf.comp_aemeasurable h.aemeasurable_limit, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let A := f ⁻¹' F
  have inc : ∀ᵐ w ∂Q, Z w ∈ closure A → Z w ∈ A := by
    filter_upwards [nz] with w hw hx
    have cont : ContinuousAt f (Z w) := continuous_fst.continuousAt.div continuous_snd.continuousAt hw
    exact hF.closure_subset_iff.mpr (image_preimage_subset f F) (mem_closure_image cont hx)
  have closed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_closure (s := A))
  change limsup (fun n => P.map (f ∘ X n) F) atTop ≤ Q.map (f ∘ Z) F
  have px (n : ℕ) : P.map (f ∘ X n) F = P ((X n) ⁻¹' A) :=
    Measure.map_apply_of_aemeasurable (mf.comp_aemeasurable (h.forall_aemeasurable n)) hF.measurableSet
  simp_rw [px]
  rw [Measure.map_apply_of_aemeasurable (mf.comp_aemeasurable h.aemeasurable_limit) hF.measurableSet]
  apply le_trans _ (measure_mono_ae (μ := Q) (s := Z ⁻¹' closure A) (t := Z ⁻¹' A) inc)
  change limsup (fun n => P.map (X n) (closure A)) atTop ≤ Q.map Z (closure A) at closed
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit isClosed_closure.measurableSet] at closed
  apply le_trans _ closed
  apply limsup_le_limsup
  filter_upwards with n
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) isClosed_closure.measurableSet]
  exact measure_mono fun w hw => subset_closure hw
  all_goals isBoundedDefault
end EconometricsGuide.Instruments
