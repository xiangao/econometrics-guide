import Mathlib
open Finset Real
open scoped BigOperators

namespace EconometricsGuide.Likelihood
variable {ι : Type*} [Fintype ι]

/-- Ch. 2. For a normalized finite positive model, the true probabilities
maximize expected log likelihood (Gibbs' inequality). -/
theorem expectedLog_le (p q : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) :
    ∑ i, p i * log (q i) ≤ ∑ i, p i * log (p i) := by
  have term (i : ι) : p i * log (q i) ≤ p i * log (p i) + (q i - p i) := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
    rw [Real.log_div (hq i).ne' (hp i).ne', mul_sub, mul_sub, mul_one, show p i * (q i / p i) = q i by field_simp [(hp i).ne']] at h
    linarith
  simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, pn, qn] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)

/-- Chs. 2, 8. Actual derivative of the Poisson log likelihood along
a coefficient direction, allowing any observed counts. -/
theorem poissonScore (η x y c : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, (y i*(η i + t*x i) - exp (η i + t*x i) - c i))
      (∑ i, (y i - exp (η i))*x i) 0 := by
  apply HasDerivAt.sum
  intro i _
  have hi := (hasDerivAt_const 0 (η i)).add ((hasDerivAt_id (0:ℝ)).mul_const (x i))
  convert (((hi.const_mul (y i)).sub hi.exp).sub_const (c i)) using 1
  simp
  ring

/-- Ch. 6. The generated-regressor residual for the two-step selection equation. -/
theorem heckmanResidual (η ρ σ v mills estimated e : ℝ) :
    η + ρ*σ*v + e - (η + ρ*σ*estimated) =
    e + ρ*σ*(v-mills) + ρ*σ*(mills-estimated) := by ring

/-- Ch. 7. Log odds invert the logistic link. -/
theorem logistic_logOdds (η : ℝ) :
    let p := exp η/(1+exp η)
    log (p/(1-p)) = η := by
  dsimp
  have h : 1+exp η ≠ 0 := by positivity
  have hc : 1-exp η/(1+exp η) = 1/(1+exp η) := by field_simp
  rw [hc, div_div_div_cancel_right₀ h, div_one, Real.log_exp]

/-- Ch. 8. Marginal effect of a continuous regressor in a log-mean model. -/
theorem logMean_marginal (η β x : ℝ) :
    HasDerivAt (fun t => exp (η + β*t)) (β*exp (η+β*x)) x := by
  convert ((hasDerivAt_const x η).add ((hasDerivAt_id x).const_mul β)).exp using 1
  simp
  ring

/-- Chapter 8, equations 31–37. A change of h units in one regressor
multiplies its log-link mean by exp(β h). The slope of log mean is β. -/
theorem countRateRatio (η β x h : ℝ) :
    let μ := fun t : ℝ => exp (η + β*t)
    μ (x+h) / μ x = exp (β*h) ∧ HasDerivAt (fun t => log (μ t)) β x := by
  intro μ
  constructor
  · dsimp [μ]
    rw [show η + β*(x+h) = (η + β*x) + β*h by ring, exp_add]
    field_simp
  · simpa [μ] using (((hasDerivAt_id x).const_mul β).const_add η)

/-- Ch. 10. Split a censored log likelihood into a hazard contribution
for events and a survival contribution for every subject. -/
theorem survivalLogLikelihood (events : Finset ι) (s h : ι → ℝ)
    (hs : ∀ i, 0 < s i) (hh : ∀ i, 0 < h i) [DecidableEq ι] :
    (∑ i, log (if i ∈ events then s i * h i else s i)) =
    (∑ i, log (s i)) + ∑ i ∈ events, log (h i) := by
  have each (i : ι) : log (if i ∈ events then s i * h i else s i) =
      log (s i) + (if i ∈ events then log (h i) else 0) := by
    split_ifs <;> simp [Real.log_mul (hs i).ne' (hh i).ne']
  simp_rw [each]
  rw [Finset.sum_add_distrib]
  simp [← Finset.sum_filter]

omit [Fintype ι] in
/-- Ch. 10. Common baseline hazard cancels in a Cox partial-likelihood risk set. -/
theorem coxRiskSet (risk : Finset ι) (η : ι → ℝ) (base : ℝ) (hb : base ≠ 0) (j : ι) :
    base*exp (η j)/(∑ i ∈ risk, base*exp (η i)) = exp (η j)/(∑ i ∈ risk, exp (η i)) := by
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hb]

end EconometricsGuide.Likelihood
