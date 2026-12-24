import EconometricsLean.Population
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Integration
import Mathlib.Probability.Density
import Mathlib.Probability.ConditionalProbability
open Set MeasureTheory ProbabilityTheory
namespace EconometricsGuide.ConditionalModels
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Any integrable conditional mean residual is orthogonal to instruments
measurable in the conditioning information, provided the product is integrable. -/
theorem conditionalMeanScore {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Y x fit : Ω → ℝ)
    (hy : Integrable Y μ) (hx : StronglyMeasurable[m] x)
    (mean : μ[Y|m] =ᵐ[μ] fit)
    (product : Integrable (x * (Y - fit)) μ) :
    ∫ ω, x ω*(Y ω - fit ω) ∂μ = 0 := by
  have eq : x * (Y - μ[Y|m]) =ᵐ[μ] x * (Y - fit) :=
    Filter.EventuallyEq.rfl.mul (Filter.EventuallyEq.rfl.sub mean)
  have hi : Integrable (x*(Y-μ[Y|m])) μ := product.congr eq.symm
  calc
    _ = ∫ ω, (x*(Y-μ[Y|m])) ω ∂μ := integral_congr_ae eq.symm
    _ = 0 := Population.weightedError (m₀ := m₀) hm hx (hy.sub integrable_condExp) hi
      (Population.cefResidual (m₀ := m₀) hm hy)

/-- Chs. 2 and 8. Correct conditional mean alone centers the Poisson score.
The conditional variance and the distribution of Y are unrestricted. -/
theorem poissonMeanScore {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Y x η : Ω → ℝ)
    (hy : Integrable Y μ) (hx : StronglyMeasurable[m] x)
    (mean : μ[Y|m] =ᵐ[μ] (fun ω => Real.exp (η ω)))
    (product : Integrable (x * (Y - (fun ω => Real.exp (η ω)))) μ) :
    ∫ ω, x ω*(Y ω - Real.exp (η ω)) ∂μ = 0 :=
  conditionalMeanScore (m₀ := m₀) hm Y x _ hy hx mean product

/-- Chapter 5, equations 18–19. Independence factorizes a joint density.
At almost every pair with positive finite regressor density, the conditional
density ratio therefore equals the outcome's marginal density. -/
theorem independentDensities {X Y : Ω → ℝ}
    [HasPDF (fun ω => (X ω, Y ω)) μ (volume.prod volume)]
    (ind : IndepFun X Y μ) :
    ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)),
      pdf (fun ω => (X ω, Y ω)) μ (volume.prod volume) z =
        pdf X μ volume z.1 * pdf Y μ volume z.2 ∧
      (pdf X μ volume z.1 ≠ 0 → pdf X μ volume z.1 ≠ ⊤ →
        pdf (fun ω => (X ω, Y ω)) μ (volume.prod volume) z / pdf X μ volume z.1 =
          pdf Y μ volume z.2) := by
  filter_upwards [(pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf
    (μ := volume) (ν := volume)).mp ind] with z h
  refine ⟨h, fun pos finite => ?_⟩
  rw [h, mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel pos finite, mul_one]

/-- Chapter 5, equations 20–23. Measurable transformations of independent
variables have a factorized product moment whenever their means exist. -/
theorem transformedProduct {X Y : Ω → ℝ} (ind : IndepFun X Y μ)
    {g h : ℝ → ℝ} (mg : Measurable g) (mh : Measurable h)
    (ig : Integrable (g ∘ X) μ) (ih : Integrable (h ∘ Y) μ) :
    ∫ ω, g (X ω) * h (Y ω) ∂μ = (∫ ω, g (X ω) ∂μ) * ∫ ω, h (Y ω) ∂μ :=
  (ind.comp mg mh).integral_mul_of_integrable ig ih

/-- Chapter 5. Independence implies mean independence given the regressor. -/
theorem independentConditionalMean {X Y : Ω → ℝ} (mx : Measurable X)
    (my : Measurable Y) (ind : IndepFun X Y μ) :
    μ[Y|MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ => ∫ ω, Y ω ∂μ :=
  condExp_indep_eq my.comap_le mx.comap_le (comap_measurable Y).stronglyMeasurable ind.symm

/-- Chapter 5's scale example. An independent centered unit-variance shock
multiplied by X has conditional mean zero and conditional second moment X².
Variation in X² therefore precludes independence. -/
theorem scaleShockDependence {X e : Ω → ℝ} (mx : Measurable X) (me : Measurable e)
    (ind : IndepFun X e μ) (center : ∫ ω, e ω ∂μ = 0)
    (unit : ∫ ω, e ω ^ 2 ∂μ = 1) (ie : Integrable e μ)
    (ie2 : Integrable (fun ω => e ω ^ 2) μ) (iy : Integrable (X * e) μ)
    (iy2 : Integrable (fun ω => (X ω * e ω)^2) μ)
    (vary : ∀ c : ℝ, ¬ ((fun ω => X ω ^ 2) =ᵐ[μ] fun _ => c)) :
    let m := MeasurableSpace.comap X inferInstance
    μ[X * e|m] =ᵐ[μ] 0 ∧
    μ[(fun ω => (X ω * e ω)^2)|m] =ᵐ[μ] (fun ω => X ω^2) ∧
    ¬ IndepFun X (X * e) μ := by
  intro m
  have sx : StronglyMeasurable[m] X := (comap_measurable X).stronglyMeasurable
  have squared (f : Ω → ℝ) (h : IndepFun X f μ) : IndepFun X (fun ω => f ω^2) μ :=
    h.comp measurable_id (measurable_id.pow_const 2)
  have first := independentConditionalMean (m₀ := m₀) mx me ind
  have second := independentConditionalMean (m₀ := m₀) mx (me.pow_const 2) (squared e ind)
  rw [center] at first
  rw [unit] at second
  have pull := condExp_mul_of_stronglyMeasurable_left sx iy ie
  have prod2 : Integrable ((fun ω => X ω^2) * (fun ω => e ω^2)) μ := by
    simpa only [Pi.mul_def, mul_pow] using iy2
  have pull2 := condExp_mul_of_stronglyMeasurable_left (sx.pow 2) prod2 ie2
  have secondY : μ[(fun ω => (X ω * e ω)^2)|m] =ᵐ[μ] (fun ω => X ω^2) := by
    simpa only [Pi.mul_def, Pi.pow_apply, mul_pow, mul_one] using
      pull2.trans (Filter.EventuallyEq.rfl.mul second)
  refine ⟨?_, secondY, ?_⟩
  · simpa only [Pi.mul_def, mul_zero, Pi.zero_def] using pull.trans (Filter.EventuallyEq.rfl.mul first)
  · intro independent
    have h := independentConditionalMean (m₀ := m₀) mx ((mx.mul me).pow_const 2) (squared (X * e) independent)
    exact vary _ (secondY.symm.trans h)

/-- Chapter 5, equations 27–30. A linear conditional mean yields the
population intercept and slope moments. -/
theorem regressionGmmMoments {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Y X : Ω → ℝ)
    (a b : ℝ) (hy : Integrable Y μ) (hx : StronglyMeasurable[m] X)
    (mean : μ[Y|m] =ᵐ[μ] fun ω => a + b * X ω)
    (product : Integrable (fun ω => X ω * (Y ω - (a + b * X ω))) μ) :
    (∫ ω, Y ω - (a + b * X ω) ∂μ) = 0 ∧
    (∫ ω, X ω * (Y ω - (a + b * X ω)) ∂μ) = 0 := by
  have hi := hy.sub (integrable_condExp.congr mean)
  constructor
  · simpa using conditionalMeanScore (m₀ := m₀) hm Y (fun _ => 1) _ hy stronglyMeasurable_const mean
      (by change Integrable (1 * _) μ; simpa using hi)
  · exact conditionalMeanScore (m₀ := m₀) hm Y X _ hy hx mean product

omit [IsProbabilityMeasure μ] in
/-- Ch. 10. Independent event and censoring times factor the observed
survival probability. This statement concerns the marginal risk set. -/
theorem riskSetProbability (T C : Ω → ℝ) (h : IndepFun T C μ) (t : ℝ) :
    μ {ω | t < min (T ω) (C ω)} = μ {ω | t < T ω} * μ {ω | t < C ω} := by
  simpa only [Set.preimage,Set.Ioi,lt_min_iff] using
    h.measure_inter_preimage_eq_mul (Ioi t) (Ioi t) measurableSet_Ioi measurableSet_Ioi

omit [IsProbabilityMeasure μ] in
/-- Chs. 6, 8. Truncation renormalizes probabilities inside the selection event. -/
theorem truncatedEvent (s a : Set Ω) (hs : MeasurableSet s) (subset : a ⊆ s) :
    μ[a|s] = μ a / μ s := by
  rw [cond_apply hs,inter_eq_right.mpr subset,div_eq_mul_inv,mul_comm]

/-- The Poisson quasi-score outer product weights the regressor product by
the actual conditional second moment of the mean residual. Under the correct
conditional mean this is the conditional variance. -/
theorem poissonRobustScoreMoment {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (Y η x z v : Ω → ℝ) (hx : StronglyMeasurable[m] x) (hz : StronglyMeasurable[m] z) :
    let r := fun ω => Y ω - Real.exp (η ω)
    let r₂ := fun ω => r ω ^ 2
    Integrable r₂ μ → μ[r₂|m] =ᵐ[μ] v →
    Integrable ((x*z)*r₂) μ → Integrable ((x*z)*v) μ →
    (∫ ω, (x ω*r ω)*(z ω*r ω) ∂μ) = ∫ ω, x ω*z ω*v ω ∂μ := by
  intro r r₂ hr hv hraw hvar
  have hd : Integrable ((x*z)*(r₂-v)) μ := by
    rw [mul_sub]; exact hraw.sub hvar
  have orth := conditionalMeanScore (m₀ := m₀) (μ := μ) hm r₂ (x*z) v hr (hx.mul hz) hv hd
  have eq : (∫ ω, ((x*z)*r₂) ω ∂μ) = ∫ ω, ((x*z)*v) ω ∂μ := by
    apply sub_eq_zero.mp
    rw [← integral_sub hraw hvar]
    convert orth using 1
    congr 1
    ext ω
    simp [mul_sub]
  convert eq using 1
  apply integral_congr_ae
  filter_upwards with ω
  simp [r₂]; ring

/-- Negative derivative of the jth Poisson score moving in coefficient
direction k. This yields the curvature matrix with conditional mean weights. -/
theorem poissonScoreCurvature (y η x z : ℝ) :
    HasDerivAt (fun t => x*(y-Real.exp (η+t*z))) (-(x*z*Real.exp η)) 0 := by
  have idx := (hasDerivAt_const (0:ℝ) η).add ((hasDerivAt_id (0:ℝ)).mul_const z)
  convert ((hasDerivAt_const (0:ℝ) y).sub idx.exp).const_mul x using 1
  simp
  ring

end EconometricsGuide.ConditionalModels

namespace EconometricsGuide.ConditionalModels
/-- Chapter 5, equation 23. It suffices to test indicator transformations:
zero covariance for every pair of measurable-event indicators is equivalent
to independence, without density or higher-moment assumptions. -/
theorem indicatorMoments_iff_independent {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → A) (Y : Ω → B) (mx : Measurable X) (my : Measurable Y) :
    (∀ s : Set A, ∀ t : Set B, MeasurableSet s → MeasurableSet t →
      (∫ w, (s.indicator (fun _ => (1:ℝ)) (X w))*(t.indicator (fun _ => (1:ℝ)) (Y w)) ∂P) =
        (∫ w, s.indicator (fun _ => (1:ℝ)) (X w) ∂P) *
        (∫ w, t.indicator (fun _ => (1:ℝ)) (Y w) ∂P)) ↔ IndepFun X Y P := by
  have ident (s : Set A) (t : Set B) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      (∫ w, s.indicator (fun _ => (1:ℝ)) (X w)*t.indicator (fun _ => (1:ℝ)) (Y w) ∂P) =
        P.real ((X ⁻¹' s) ∩ (Y ⁻¹' t)) := by
    rw [← integral_indicator_one ((mx hs).inter (my ht))]
    apply integral_congr_ae
    filter_upwards with w
    by_cases x : X w ∈ s <;> by_cases y : Y w ∈ t <;> simp [Set.indicator, x, y]
  constructor
  · intro h
    rw [IndepFun_iff]
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    have eqn := h s t hs ht
    rw [ident s t hs ht] at eqn
    change P.real _ = (∫ w, (X ⁻¹' s).indicator 1 w ∂P)*(∫ w, (Y ⁻¹' t).indicator 1 w ∂P) at eqn
    rw [integral_indicator_one (mx hs),integral_indicator_one (my ht)] at eqn
    apply (ENNReal.toReal_eq_toReal (measure_ne_top P _) (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))).mp
    simpa [measureReal_def, ENNReal.toReal_mul] using eqn
  · intro h s t hs ht
    exact (h.comp (measurable_const.indicator hs) (measurable_const.indicator ht)).integral_mul_of_integrable
      (show Integrable ((X ⁻¹' s).indicator (fun _ => (1:ℝ))) P from (integrable_const _).indicator (mx hs))
      (show Integrable ((Y ⁻¹' t).indicator (fun _ => (1:ℝ))) P from (integrable_const _).indicator (my ht))
end EconometricsGuide.ConditionalModels
