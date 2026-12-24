import Mathlib
open Real Finset
namespace EconometricsGuide.Inference

/-- Ch. 2. Profiling the normal likelihood yields variance SSR/n, provided
SSR is positive. The log inequality proves a global optimum. -/
theorem profileVariance (ss n v : ℝ) (hs : 0 < ss) (hn : 0 < n) (hv : 0 < v) :
    -(n/2)*log v - ss/(2*v) ≤ -(n/2)*log (ss/n) - ss/(2*(ss/n)) := by
  let r := ss/n
  have hr : 0 < r := div_pos hs hn
  have h := Real.log_le_sub_one_of_pos (div_pos hr hv)
  rw [Real.log_div hr.ne' hv.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h (le_of_lt (show 0 < n/2 by positivity))
  have h1 : n/2 * (r/v) = ss/(2*v) := by dsimp [r]; field_simp; ring
  have h2 : ss/(2*r) = n/2 := by dsimp [r]; field_simp; ring
  change _ ≤ -(n/2)*log r - ss/(2*r)
  rw [h2]
  rw [mul_sub, mul_sub, mul_one, h1] at h'
  linarith

/-- Gaussian linear restrictions with variance profiled by ML.
For r=SSR_restricted/SSR_unrestricted the three statistics satisfy LM ≤ LR ≤ Wald. -/
theorem gaussianTestOrder (r n : ℝ) (hr : 0 < r) (hn : 0 ≤ n) :
    n*(1-1/r) ≤ n*log r ∧ n*log r ≤ n*(r-1) := by
  constructor <;> apply mul_le_mul_of_nonneg_left _ hn
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    simpa only [one_div] using (show 1-r⁻¹ ≤ log r by linarith)
  · exact Real.log_le_sub_one_of_pos hr

/-- Ch. 2. Finite-outcome information equality. Here dp and ddp are the
first and second probability derivatives; differentiating normalization
gives sum ddp = 0. The displayed expressions are the log derivatives. -/
theorem informationEquality {ι : Type*} [Fintype ι] (p dp ddp : ι → ℝ)
    (hp : ∀ i, p i ≠ 0) (normalization : ∑ i, ddp i = 0) :
    (∑ i, p i*(dp i / p i)^2) =
      -(∑ i, p i*(ddp i / p i - (dp i/p i)^2)) := by
  simp_rw [mul_sub, show ∀ i, p i*(ddp i/p i) = ddp i from
    fun i => by field_simp [hp i]]
  rw [sum_sub_distrib, normalization]
  ring

open MeasureTheory Filter Metric
open scoped Topology

private theorem integral_derivative_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f d : ℝ → Ω → ℝ) (b : Ω → ℝ) (c : ℝ)
    (mass : ∀ t, ∫ w, f t w ∂μ = c)
    (hf : ∀ t, Integrable (f t) μ) (hd : AEStronglyMeasurable (d 0) μ)
    (hb : Integrable b μ)
    (bound : ∀ᵐ w ∂μ, ∀ t ∈ ball (0:ℝ) 1, ‖d t w‖ ≤ b w)
    (diff : ∀ᵐ w ∂μ, ∀ t ∈ ball (0:ℝ) 1, HasDerivAt (fun z => f z w) (d t w) t) :
    ∫ w, d 0 w ∂μ = 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (hf 0) hd bound hb diff
  simp_rw [mass] at h
  exact h.2.unique (hasDerivAt_const 0 c)

/-- Mixed entry of the per-observation information matrix for a normalized
density on a fixed reference measure. The two real coordinates are arbitrary
parameter directions; q and r denote the corresponding density derivatives
at the target and m the mixed derivative. -/
theorem densityInformation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : ℝ → ℝ → Ω → ℝ) (r : Ω → ℝ) (m : ℝ → Ω → ℝ)
    (b : ℝ → Ω → ℝ) (B : Ω → ℝ)
    (mass : ∀ s t, ∫ w, p s t w ∂μ = 1)
    (hp : ∀ s t, Integrable (p s t) μ) (hq : ∀ s, Integrable (q s 0) μ)
    (hm : Integrable (m 0) μ) (hb : ∀ s, Integrable (b s) μ) (hB : Integrable B μ)
    (bq : ∀ s, ∀ᵐ w ∂μ, ∀ t ∈ ball (0:ℝ) 1, ‖q s t w‖ ≤ b s w)
    (bm : ∀ᵐ w ∂μ, ∀ s ∈ ball (0:ℝ) 1, ‖m s w‖ ≤ B w)
    (dq : ∀ s, ∀ᵐ w ∂μ, ∀ t ∈ ball (0:ℝ) 1, HasDerivAt (fun z => p s z w) (q s t w) t)
    (dm : ∀ᵐ w ∂μ, ∀ s ∈ ball (0:ℝ) 1, HasDerivAt (fun z => q z 0 w) (m s w) s)
    (dr : ∀ᵐ w ∂μ, HasDerivAt (fun s => p s 0 w) (r w) 0)
    (pos : ∀ᵐ w ∂μ, 0 < p 0 0 w)
    (cross : Integrable (fun w => p 0 0 w * (q 0 0 w / p 0 0 w) * (r w / p 0 0 w)) μ) :
    (∫ w, p 0 0 w * (q 0 0 w / p 0 0 w) * (r w / p 0 0 w) ∂μ) =
      -(∫ w, p 0 0 w * deriv (fun s => q s 0 w / p s 0 w) 0 ∂μ) := by
  have zero (s : ℝ) := integral_derivative_zero μ (p s) (q s) (b s) 1
    (mass s) (hp s) (hq s).aestronglyMeasurable (hb s) (bq s) (dq s)
  have mixed := integral_derivative_zero μ (fun s => q s 0) m B 0 zero hq
    hm.aestronglyMeasurable hB bm dm
  have eqn : (fun w => p 0 0 w * deriv (fun s => q s 0 w / p s 0 w) 0) =ᵐ[μ]
      fun w => m 0 w - p 0 0 w * (q 0 0 w / p 0 0 w) * (r w / p 0 0 w) := by
    filter_upwards [pos, dm, dr] with w hw hd hr
    rw [((hd 0 (mem_ball_self (by norm_num))).div hr hw.ne').deriv]
    field_simp [hw.ne']
    ring
  rw [integral_congr_ae eqn, integral_sub hm cross, mixed]
  ring

/-- With the information identity and symmetric nonsingular curvature, the
sandwich covariance reduces to the inverse per-observation information. -/
theorem inverseInformation {k : Type*} [Fintype k] [DecidableEq k]
    (J S : Matrix k k ℝ) (rank : IsUnit J.det) (symm : J.transpose = J)
    (info : S = J) : J⁻¹ * S * (J⁻¹).transpose = J⁻¹ := by
  rw [info, Matrix.nonsing_inv_mul _ rank, one_mul, Matrix.transpose_nonsing_inv, symm]

end EconometricsGuide.Inference

namespace EconometricsGuide.Inference
open MeasureTheory

/-- For a Gaussian working log likelihood with known unit variance, the
population maximizer is the true mean for any square-integrable law.
At that mean the score outer product is the true variance and the negative
Hessian is one, so the information equality holds exactly at variance one. -/
theorem workingNormalInformation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (m : ℝ)
    (hm : ∫ w, Y w - m ∂P = 0) (h₁ : Integrable (fun w => Y w - m) P)
    (h₂ : Integrable (fun w => (Y w - m)^2) P) :
    let logLik := fun (w : Ω) (θ : ℝ) => -(Y w - θ)^2 / 2
    (∀ θ, (∫ w, logLik w θ ∂P) = (∫ w, logLik w m ∂P) - (θ-m)^2/2) ∧
    ((∫ w, (deriv (logLik w) m)^2 ∂P) = -(∫ w, deriv (deriv (logLik w)) m ∂P) ↔
      (∫ w, (Y w - m)^2 ∂P) = 1) := by
  intro L
  have score (w : Ω) : deriv (L w) = fun θ => Y w - θ := by
    funext θ
    have h := (((hasDerivAt_const θ (Y w)).sub (hasDerivAt_id θ)).pow 2).neg.div_const 2
    convert h.deriv using 1 <;> simp <;> ring
  constructor
  · intro θ
    have e : (fun w => L w θ) = fun w => L w m + (θ-m)*(Y w-m) - (θ-m)^2/2 := by
      funext w
      dsimp [L]
      ring
    have iL : Integrable (fun w => L w m) P := h₂.neg.div_const 2
    have ic := h₁.const_mul (θ-m)
    have isum : Integrable (fun w => L w m + (θ-m)*(Y w-m)) P := iL.add ic
    rw [e, integral_sub isum (integrable_const ((θ-m)^2/2)), integral_add iL ic,
      integral_const_mul, hm]
    simp
  · simp_rw [score]
    have curvature (w : Ω) : deriv (fun θ => Y w - θ) m = -1 := by
      simpa using ((hasDerivAt_const m (Y w)).sub (hasDerivAt_id m)).deriv
    simp [curvature]
end EconometricsGuide.Inference

namespace EconometricsGuide.Inference
/-- Chapter 2, equations 1–4. Taking logs of the product of the scalar
Gaussian densities yields the full regression criterion, constants included. -/
theorem gaussianSampleLogDensity {I : Type*} [Fintype I] (e : I → ℝ)
    (v : ℝ) (hv : 0 < v) :
    log (∏ i, exp (-(e i)^2/(2*v))/sqrt (2*π*v)) =
      -(Fintype.card I : ℝ)/2*log (2*π) -
      (Fintype.card I : ℝ)/2*log v - (∑ i, (e i)^2)/(2*v) := by
  have h : 0 < 2*π*v := by positivity
  have term i : log (exp (-(e i)^2/(2*v))/sqrt (2*π*v)) =
      -(log (2*π)+log v)/2 - (e i)^2/(2*v) := by
    rw [log_div (exp_ne_zero _) (sqrt_pos.2 h).ne', log_exp, log_sqrt h.le,
      log_mul (by positivity) hv.ne']
    ring
  rw [log_prod _ _ (fun i _ => div_ne_zero (exp_ne_zero _) (sqrt_pos.2 h).ne')]
  simp only [term,sum_sub_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  ring
end EconometricsGuide.Inference
