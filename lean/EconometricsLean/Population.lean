import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic

open MeasureTheory Filter
open scoped BigOperators

namespace EconometricsGuide.Population
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : MeasurableSpace Ω}

/-- The CEF residual has zero conditional mean, up to null sets. -/
theorem cefResidual (hm : m ≤ m₀) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    μ[Y - μ[Y|m]|m] =ᵐ[μ] 0 := by
  have h := condExp_sub hY (integrable_condExp (m := m) (f := Y)) m
  rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp] at h
  simpa using h

/-- A design-measurable weight is orthogonal to a conditionally mean-zero error. -/
theorem weightedError (hm : m ≤ m₀) {w u : Ω → ℝ} (hw : StronglyMeasurable[m] w)
    (hu : Integrable u μ) (hp : Integrable (w*u) μ) (hz : μ[u|m] =ᵐ[μ] 0) :
    ∫ ω, (w*u) ω ∂μ = 0 := by
  rw [← integral_condExp (f := w*u) hm]
  have h := (condExp_mul_of_stronglyMeasurable_left hw hp hu).trans (EventuallyEq.rfl.mul hz)
  simpa using integral_congr_ae h

/-- Chapter 1, equation 23. Passing to a smaller information set preserves a zero mean. -/
theorem meanZero_of_finer {m' : MeasurableSpace Ω} (h : m ≤ m') (hm : m' ≤ m₀)
    {u : Ω → ℝ} (hz : μ[u|m'] =ᵐ[μ] 0) : μ[u|m] =ᵐ[μ] 0 := by
  exact (condExp_condExp_of_le h hm).symm.trans ((condExp_congr_ae hz).trans (by simp))

/-- Chapter 1, equation 18. For one coefficient the row of the OLS left
inverse gives the weights. The information set contains the entire design. -/
theorem conditionalMean_linearEstimate {ι : Type*} [Fintype ι] (hm : m ≤ m₀)
    (β : ℝ) (w u : ι → Ω → ℝ) (hw : ∀ i, StronglyMeasurable[m] (w i))
    (hu : ∀ i, Integrable (u i) μ) (hp : ∀ i, Integrable (w i * u i) μ) :
    μ[(fun _ : Ω => β) + ∑ i, w i * u i|m] =ᵐ[μ]
      (fun _ : Ω => β) + ∑ i, w i * μ[u i|m] := by
  have terms (i : ι) := condExp_mul_of_stronglyMeasurable_left (hw i) (hp i) (hu i)
  have sum := condExp_finset_sum (s := Finset.univ) (fun i _ => hp i) m
  have h := condExp_add (μ := μ) (integrable_const β)
    (integrable_finset_sum' Finset.univ (fun i _ => hp i)) m
  rw [condExp_const hm] at h
  filter_upwards [h, sum, Filter.eventually_all.mpr terms] with ω hω sω tω
  simpa only [Pi.add_apply, Finset.sum_apply, ← fun i => tω i] using
    (hω.trans (congrArg (β + ·) sω))

/-- Conditional unbiasedness under a zero conditional mean for every error. -/
theorem unbiased_linearEstimate {ι : Type*} [Fintype ι] (hm : m ≤ m₀)
    (β : ℝ) (w u : ι → Ω → ℝ) (hw : ∀ i, StronglyMeasurable[m] (w i))
    (hu : ∀ i, Integrable (u i) μ) (hp : ∀ i, Integrable (w i * u i) μ)
    (hz : ∀ i, μ[u i|m] =ᵐ[μ] 0) :
    μ[(fun _ : Ω => β) + ∑ i, w i * u i|m] =ᵐ[μ] fun _ => β := by
  apply (conditionalMean_linearEstimate (m₀ := m₀) hm β w u hw hu hp).trans
  filter_upwards [Filter.eventually_all.mpr hz] with ω hω
  simp [Finset.sum_apply, fun i => (hω i : μ[u i|m] ω = 0)]

/-- Chapter 1, CEF risk decomposition, for all square-integrable predictors
measurable with respect to the design. The second term is the approximation error. -/
theorem cefRisk (hm : m ≤ m₀) {Y g : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hg : MemLp g 2 μ) (gm : StronglyMeasurable[m] g) :
    (∫ ω, (Y ω - g ω)^2 ∂μ) =
    (∫ ω, (Y ω - μ[Y|m] ω)^2 ∂μ) + ∫ ω, (μ[Y|m] ω - g ω)^2 ∂μ := by
  let e := Y - μ[Y|m]
  let d := μ[Y|m] - g
  have he : MemLp e 2 μ := hY.sub hY.condExp
  have hd : MemLp d 2 μ := hY.condExp.sub hg
  have hi : Integrable (d*e) μ := hd.integrable_mul he
  have orth := weightedError (m₀ := m₀) (w := d) (u := e) hm (stronglyMeasurable_condExp.sub gm)
    (he.integrable one_le_two) hi (cefResidual (m₀ := m₀) hm (hY.integrable one_le_two))
  have expansion (ω : Ω) : (Y ω - g ω)^2 =
      ((e ω)^2 + (d ω)^2) + 2*((d*e) ω) := by simp [d,e]; ring
  simp_rw [expansion]
  have his : Integrable (fun ω => e ω ^ 2 + d ω ^ 2) μ := he.integrable_sq.add hd.integrable_sq
  rw [integral_add his (hi.const_mul 2),
    integral_add he.integrable_sq hd.integrable_sq, integral_const_mul, orth]
  simp [e,d]

/-- Squared-error optimality follows over the entire class of measurable L² predictors. -/
theorem cefOptimal (hm : m ≤ m₀) {Y g : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hg : MemLp g 2 μ) (gm : StronglyMeasurable[m] g) :
    (∫ ω, (Y ω - μ[Y|m] ω)^2 ∂μ) ≤ ∫ ω, (Y ω - g ω)^2 ∂μ := by
  rw [cefRisk (m₀ := m₀) hm hY hg gm]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- Minimizing prediction error in any design-measurable predictor family
is equivalent to approximating the CEF in the same family. For the BLP,
index the family by coefficients and set pred b = X'b. -/
theorem cefApproximation {B : Type*} (hm : m ≤ m₀) {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (pred : B → Ω → ℝ) (hp : ∀ b, MemLp (pred b) 2 μ)
    (meas : ∀ b, StronglyMeasurable[m] (pred b)) (b : B) :
    (∀ c, (∫ ω, (Y ω-pred b ω)^2 ∂μ) ≤ ∫ ω, (Y ω-pred c ω)^2 ∂μ) ↔
    (∀ c, (∫ ω, (μ[Y|m] ω-pred b ω)^2 ∂μ) ≤ ∫ ω, (μ[Y|m] ω-pred c ω)^2 ∂μ) := by
  have h (c : B) := cefRisk (m₀ := m₀) hm hY (hp c) (meas c)
  simp only [h, add_le_add_iff_left]

end EconometricsGuide.Population

namespace EconometricsGuide.Population
/-- Chapter 1, eq-blp-cef. Replacing the outcome by its conditional mean
preserves each regressor-outcome cross moment in the population normal equations. -/
theorem cefCrossMoment {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y x : Ω → ℝ} (hY : MemLp Y 2 μ) (hx : MemLp x 2 μ)
    (meas : StronglyMeasurable[m] x) :
    (∫ ω, x ω*Y ω ∂μ) = ∫ ω, x ω*μ[Y|m] ω ∂μ := by
  have pull := condExp_mul_of_stronglyMeasurable_left (m := m) (f := x) (g := Y)
    meas (hx.integrable_mul hY) (hY.integrable one_le_two)
  exact (integral_condExp (μ := μ) (f := x*Y) hm).symm.trans (integral_congr_ae pull)

/-- Equality in the CEF squared-error bound identifies the predictor
up to probability zero. -/
theorem cefOptimalEquality {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y g : Ω → ℝ} (hY : MemLp Y 2 μ) (hg : MemLp g 2 μ) (gm : StronglyMeasurable[m] g) :
    (∫ ω, (Y ω-g ω)^2 ∂μ) = (∫ ω, (Y ω-μ[Y|m] ω)^2 ∂μ) ↔ g =ᵐ[μ] μ[Y|m] := by
  rw [cefRisk (m₀ := m₀) hm hY hg gm, add_eq_left]
  have hi := ((hY.condExp (m := m)).sub hg).integrable_sq
  simp only [Pi.sub_apply] at hi
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    change (μ[Y|m] ω-g ω)^2 = 0 at hω
    nlinarith [sq_nonneg (μ[Y|m] ω-g ω)]
  · intro h
    filter_upwards [h] with ω hω
    simp [hω]
end EconometricsGuide.Population
