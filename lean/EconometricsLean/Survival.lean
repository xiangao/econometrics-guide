import Mathlib
import EconometricsLean.Population
import EconometricsLean.CoxSampling
open Real Finset
namespace EconometricsGuide.Survival

/-- Ch. 10. A differentiable cumulative hazard gives f(t)=h(t)S(t) through
S(t)=exp(-H(t)). In particular a constant hazard gives exponential survival. -/
theorem survivalDensity {H : ℝ → ℝ} {t h : ℝ} (dH : HasDerivAt H h t) :
    HasDerivAt (fun x => 1-exp (-H x)) (h * exp (-H t)) t := by
  convert (hasDerivAt_const t (1:ℝ)).sub dH.neg.exp using 1
  simp
  ring

/-- Product-limit estimator after one more observed event time. -/
theorem kaplanMeier_step (r d : ℕ → ℝ) (t : ℕ) (hr : ∀ j ≤ t, 0 < r j)
    (hd : ∀ j ≤ t, 0 ≤ d j ∧ d j ≤ r j) :
    0 ≤ ∏ j ∈ range (t+1), (1-d j/r j) ∧
    (∏ j ∈ range (t+1), (1-d j/r j)) ≤ ∏ j ∈ range t, (1-d j/r j) := by
  have good (j : ℕ) (hj : j ≤ t) : 0 ≤ 1-d j/r j :=
    sub_nonneg.mpr ((div_le_one (hr j hj)).mpr (hd j hj).2)
  have pos : 0 ≤ ∏ j ∈ range t, (1-d j/r j) :=
    prod_nonneg fun j hj => good j (mem_range.mp hj).le
  rw [prod_range_succ]
  constructor
  · exact mul_nonneg pos (good t le_rfl)
  · exact mul_le_of_le_one_right pos (sub_le_self _ (div_nonneg (hd t le_rfl).1 (hr t le_rfl).le))

/-- With no censoring, risk counts telescope to the empirical surviving fraction. -/
theorem noCensoring (r : ℕ → ℝ) (t : ℕ) (hr : ∀ j ≤ t, 0 < r j) :
    (∏ j ∈ range t, r (j+1)/r j) = r t/r 0 := by
  induction t with
  | zero => simp [(hr 0 le_rfl).ne']
  | succ t ih =>
    rw [prod_range_succ, ih (fun j hj => hr j (by omega))]
    field_simp [(hr t (by omega)).ne', (hr 0 (by omega)).ne']
    ring

/-- The directional derivative of product-limit survival weights each hazard
perturbation by the survival product with that event time omitted. -/
theorem kaplanMeierDerivative {J : Type*} [Fintype J] [DecidableEq J] (h v : J → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ j, (1-(h j+t*v j)))
      (∑ j, (∏ i ∈ univ.erase j, (1-h i))*(-v j)) 0 := by
  have term (j : J) : HasDerivAt (fun t : ℝ => 1-(h j+t*v j)) (-v j) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      (((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (h j))
  simpa using HasDerivAt.finset_prod (u := univ) (fun j _ => term j)

/-- Greenwood's variance is the diagonal delta-method variance of the
Kaplan–Meier product with binomial hazard variance h(1−h)/r at each time.
The formula is stated before any risk set is exhausted. -/
theorem greenwoodVariance {J : Type*} [Fintype J] [DecidableEq J]
    (r d : J → ℝ) (hr : ∀ j, 0 < r j) (hd : ∀ j, 0 ≤ d j ∧ d j < r j) :
    let h := fun j => d j/r j
    let S := ∏ j, (1-h j)
    (∑ j, (∏ i ∈ univ.erase j, (1-h i))^2 * (h j*(1-h j)/r j)) =
      S^2 * ∑ j, d j/(r j*(r j-d j)) := by
  intro h S
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have prod : S = (1-h j)*(∏ i ∈ univ.erase j, (1-h i)) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  rw [prod]
  dsimp [h]
  field_simp [(hr j).ne', (sub_pos.mpr (hd j).2).ne']
  ring

/-- Breslow's tied-event contribution keeps the full risk denominator for
each failure. Its log is a sum of event indices minus the event count
times the log risk sum. -/
theorem breslowTiedLog {J : Type*} (risk events : Finset J) (η : J → ℝ)
    (nonempty : risk.Nonempty) :
    log ((∏ j ∈ events, exp (η j))/(∑ j ∈ risk, exp (η j))^events.card) =
      (∑ j ∈ events, η j) - events.card * log (∑ j ∈ risk, exp (η j)) := by
  have hp := Finset.sum_pos (fun j (_ : j ∈ risk) => exp_pos (η j)) nonempty
  rw [Real.log_div (Finset.prod_ne_zero_iff.mpr (fun j _ => Real.exp_ne_zero _))
    (pow_ne_zero _ hp.ne'),Real.log_prod _ _ (fun j _ => Real.exp_ne_zero _),Real.log_pow]
  simp

/-- Efron's tied-event denominator removes successive fractions of the
event risk sum. If the event sum does not exceed the full risk sum, every
denominator in a nonempty tie is positive. -/
theorem efronTiedLog {J : Type*} (events : Finset J) (η : J → ℝ) (R : ℝ)
    (hr : 0 < R) (subsetRisk : (∑ j ∈ events, exp (η j)) ≤ R) :
    let D := ∑ j ∈ events, exp (η j)
    let den := fun (l : ℕ) => R-(l:ℝ)/events.card*D
    log ((∏ j ∈ events, exp (η j))/(∏ l ∈ range events.card, den l)) =
      (∑ j ∈ events, η j) - ∑ l ∈ range events.card, log (den l) := by
  intro D den
  have pos (l : ℕ) (hl : l ∈ range events.card) : 0 < den l := by
    have lt : (l:ℝ) < events.card := by exact_mod_cast mem_range.mp hl
    have card : (0:ℝ) < events.card := lt_of_le_of_lt (Nat.cast_nonneg _) lt
    have frac := (div_lt_one card).mpr lt
    have bound := mul_le_mul_of_nonneg_left subsetRisk (div_nonneg (Nat.cast_nonneg l) card.le)
    exact sub_pos.mpr (bound.trans_lt (mul_lt_of_lt_one_left hr frac))
  rw [Real.log_div (Finset.prod_ne_zero_iff.mpr (fun j _ => Real.exp_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr (fun l hl => (pos l hl).ne')),
    Real.log_prod _ _ (fun j _ => Real.exp_ne_zero _),Real.log_prod _ _ (fun l hl => (pos l hl).ne')]
  simp

open MeasureTheory ProbabilityTheory Set

/-- Identification of the discrete failure hazard. At ties, failures are
observed before censoring. The observed risk set therefore includes both
times equal to t. The censoring survival probability cancels. -/
theorem identifiedDiscreteHazard {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T C : Ω → ℕ) (ind : IndepFun T C P) (t : ℕ)
    (risk : 0 < P.real (T ⁻¹' Ici t)) (uncensored : 0 < P.real (C ⁻¹' Ici t)) :
    P.real ((T ⁻¹' {t}) ∩ (C ⁻¹' Ici t)) / P.real {ω | t ≤ min (T ω) (C ω)} =
      P.real (T ⁻¹' {t}) / P.real (T ⁻¹' Ici t) := by
  have events := ind.measure_inter_preimage_eq_mul ({t} : Set ℕ) (Ici t)
    (measurableSet_singleton t) measurableSet_Ici
  have both := ind.measure_inter_preimage_eq_mul (Ici t) (Ici t) measurableSet_Ici measurableSet_Ici
  have sets : {ω | t ≤ min (T ω) (C ω)} = (T ⁻¹' Ici t) ∩ (C ⁻¹' Ici t) := by
    ext ω; exact (le_min_iff : t ≤ min (T ω) (C ω) ↔ _)
  rw [sets]
  rw [measureReal_def,events,ENNReal.toReal_mul,measureReal_def,both,ENNReal.toReal_mul]
  exact mul_div_mul_right _ _ uncensored.ne'

/-- Each observed person-period at risk contributes its hazard if failure
occurs and its survival probability otherwise. Under a logistic hazard the
log likelihood is the binary regression likelihood, with a period intercept
allowed in the index. -/
theorem personPeriodLogit {J : Type*} (atRisk : Finset J) (fails : J → Bool) (η : J → ℝ) :
    let h := fun j => exp (η j)/(1+exp (η j))
    log (∏ j ∈ atRisk, if fails j then h j else 1-h j) =
      ∑ j ∈ atRisk, ((if fails j then η j else 0)-log (1+exp (η j))) := by
  intro h
  have pos (j : J) : 0 < 1+exp (η j) := by positivity
  have surv (j : J) : 1-h j = 1/(1+exp (η j)) := by dsimp [h]; field_simp
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro j _
    cases hb : fails j <;> simp [surv,h,Real.log_div (exp_pos _).ne' (pos j).ne']
  · intro j _
    cases hb : fails j <;> simp [surv,h,(pos j).ne',Real.exp_ne_zero]

/-- Grouping a continuous proportional hazard over one interval produces
a complementary log-log link. H is the baseline cumulative hazard increment. -/
theorem groupedProportionalHazard (H η : ℝ) (hH : 0 < H) :
    let h := 1-exp (-(H*exp η))
    log (-log (1-h)) = log H+η := by
  intro h
  simp [h,Real.log_mul hH.ne' (exp_pos η).ne']

/-- For a subject whose observed spell ends at U, the centered hazard
increments at distinct dates are uncorrelated. On a later risk set the
earlier increment is exactly minus the earlier hazard. -/
theorem hazardIncrementOrthogonality {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → ℕ) (failure : Ω → Bool) (h : ℕ → ℝ) (s t : ℕ) (order : s < t) :
    let inc := fun j ω => (if U ω = j ∧ failure ω = true then (1:ℝ) else 0) -
      (if j ≤ U ω then h j else 0)
    (∫ ω, inc t ω ∂P) = 0 → (∫ ω, inc s ω * inc t ω ∂P) = 0 := by
  intro inc center
  have eqn (ω : Ω) : inc s ω * inc t ω = (-h s)*inc t ω := by
    by_cases atRisk : t ≤ U ω
    · have past : s ≤ U ω := order.le.trans atRisk
      have noEvent : U ω ≠ s := ne_of_gt (order.trans_le atRisk)
      simp [inc, past, noEvent]
    · have noEvent : U ω ≠ t := by omega
      simp [inc, atRisk, noEvent]
  simp_rw [eqn]
  rw [integral_const_mul,center,mul_zero]

/-- A failure set D lies inside its risk set R. With h=P(D)/P(R) the
centered increment has variance P(R)h(1−h). This derives the diagonal
moment for a subject, including dates with no failures. -/
theorem hazardIncrementMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D R : Set Ω) (md : MeasurableSet D) (mr : MeasurableSet R)
    (inside : D ⊆ R) (pos : 0 < P.real R) :
    let h := P.real D / P.real R
    let inc := fun ω => D.indicator (1 : Ω → ℝ) ω - h * R.indicator 1 ω
    (∫ ω, inc ω ∂P) = 0 ∧ (∫ ω, (inc ω)^2 ∂P) = P.real R * h * (1-h) := by
  classical
  intro h inc
  have hd : Integrable (D.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator md
  have hr : Integrable (R.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator mr
  have mass : h * P.real R = P.real D := div_mul_cancel₀ _ pos.ne'
  constructor
  · dsimp only [inc]
    rw [integral_sub hd (hr.const_mul h),integral_const_mul,integral_indicator_one md,
      integral_indicator_one mr,mass,sub_self]
  · have sq (ω) : (inc ω)^2 =
        (1-2*h)*D.indicator 1 ω + h^2*R.indicator 1 ω := by
      by_cases d : ω ∈ D
      · simp [inc,Set.indicator_of_mem d,Set.indicator_of_mem (inside d)]; ring
      · by_cases r : ω ∈ R <;> simp [inc,Set.indicator,d,r]
    simp_rw [sq]
    rw [integral_add (hd.const_mul _) (hr.const_mul _),integral_const_mul,integral_const_mul,
      integral_indicator_one md,integral_indicator_one mr,← mass]
    ring

/-- The observed hazard error is exactly the sum of centered event
increments divided by the observed risk count. -/
theorem sampleHazardError {N : Type*} [Fintype N] (d r : N → ℝ) (h : ℝ)
    (pos : 0 < ∑ i, r i) :
    (∑ i, d i)/(∑ i, r i)-h = (∑ i, (d i-h*r i))/(∑ i, r i) := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  field_simp [pos.ne']
  ring

/-- Exact finite-grid Kaplan–Meier error. Each hazard error is weighted by
the fitted survival factors at earlier dates and the population factors at
later dates. This expansion does not divide by a survival probability. -/
theorem kaplanMeierError (fit h : ℕ → ℝ) (T : ℕ) :
    (∏ j ∈ range T, (1-fit j)) - (∏ j ∈ range T, (1-h j)) =
      ∑ j ∈ range T, (∏ i ∈ range j, (1-fit i)) *
        (∏ i ∈ Finset.Ico (j+1) T, (1-h i)) * (h j-fit j) := by
  let hybrid := fun j => (∏ i ∈ range j, (1-fit i)) * (∏ i ∈ Finset.Ico j T, (1-h i))
  have step (j) (hj : j ∈ range T) : hybrid (j+1)-hybrid j =
      (∏ i ∈ range j, (1-fit i))*(∏ i ∈ Finset.Ico (j+1) T, (1-h i))*(h j-fit j) := by
    dsimp [hybrid]
    rw [prod_range_succ,prod_eq_prod_Ico_succ_bot (mem_range.mp hj)]
    ring
  rw [← sum_congr rfl step, sum_range_sub]
  simp [hybrid,Nat.Ico_zero_eq_range]

open Filter
open scoped Topology

/-- Equations 5–6. For an event-time law without an atom at t, the
at-risk probability is one minus the CDF. The right-hand rate of failure
among those at risk is the CDF derivative divided by survival at t. -/
theorem continuousHazardRate (P : Measure ℝ) [IsProbabilityMeasure P]
    (t f : ℝ) (atom : P {t} = 0) (_risk : 0 < P.real (Ici t))
    (density : HasDerivAt (cdf P) f t) :
    P.real (Ici t) = 1 - cdf P t ∧
    (∀ h : ℝ, 0 < h → P.real (Ioc t (t+h)) / P.real (Ici t) =
      (cdf P (t+h) - cdf P t) / (1 - cdf P t)) ∧
    Tendsto (fun h : ℝ => (P.real (Ioc t (t+h)) / P.real (Ici t)) / h)
      (𝓝[>] 0) (𝓝 (f / (1 - cdf P t))) := by
  have surv : P.real (Ici t) = 1 - cdf P t := by
    rw [← measureReal_congr (Ioi_ae_eq_Ici' atom), ← compl_Iic, measureReal_compl measurableSet_Iic,
      cdf_eq_real]
    simp
  have mass (h : ℝ) (hh : 0 < h) : P.real (Ioc t (t+h)) = cdf P (t+h) - cdf P t := by
    rw [← Iic_diff_Iic, measureReal_diff (Set.Iic_subset_Iic.mpr (show t ≤ t+h by linarith)) measurableSet_Iic,
      cdf_eq_real, cdf_eq_real]
  refine ⟨surv, fun h hh => by rw [mass h hh, surv], ?_⟩
  rw [← surv]
  apply (density.tendsto_slope_zero_right.div_const (P.real (Ici t))).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [mass h hh]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

/-- Equation 6 directly for the conditional law of event time given
membership of the risk set. Only an atom at the evaluation time is excluded. -/
theorem conditionalHazardLimit (P : Measure ℝ) [IsProbabilityMeasure P]
    (t f : ℝ) (atom : P {t} = 0) (risk : 0 < P.real (Ici t))
    (density : HasDerivAt (cdf P) f t) :
    Tendsto (fun h : ℝ => (P[Ioc t (t+h) | Ici t]).toReal / h)
      (𝓝[>] 0) (𝓝 (f / (1 - cdf P t))) := by
  apply (continuousHazardRate P t f atom risk density).2.2.congr
  intro h
  have inside : Ioc t (t+h) ⊆ Ici t := fun _ hx => hx.1.le
  rw [cond_apply measurableSet_Ici, inter_eq_right.mpr inside,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [measureReal_def, div_eq_mul_inv]
  ring

/-- Across independent subjects, empirical failure and risk proportions
converge jointly at every date of a finite grid. Positive population risk
then gives consistent hazard ratios and inverse risk fractions. -/
theorem empiricalRiskHazard {Ω T J : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Fintype J] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i l, i ≠ l → IndepFun (X i) (X l) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (d r : J → T → ℝ) (md : ∀ j, Measurable (d j)) (mr : ∀ j, Measurable (r j))
    (hd : ∀ j, Integrable (fun ω => d j (X 0 ω)) P)
    (hr : ∀ j, Integrable (fun ω => r j (X 0 ω)) P)
    (pos : ∀ j, 0 < ∫ ω, r j (X 0 ω) ∂P) :
    let avg := fun (f : J → T → ℝ) (n : ℕ) ω j => (∑ i ∈ range n, f j (X i ω))/(n:ℝ)
    let pop := fun (f : J → T → ℝ) j => ∫ ω, f j (X 0 ω) ∂P
    ∀ᵐ ω ∂P, Tendsto (fun n => ((fun j => avg d n ω j / avg r n ω j),
      (fun j => (avg r n ω j)⁻¹))) atTop (𝓝 ((fun j => pop d j/pop r j),(fun j => (pop r j)⁻¹))) := by
  intro avg pop
  have ll (f : J → T → ℝ) (m : ∀ j, Measurable (f j))
      (integ : ∀ j, Integrable (fun ω => f j (X 0 ω)) P) :
      ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => avg f n ω j) atTop (𝓝 (pop f j)) := by
    apply ae_all_iff.mpr
    intro j
    exact strong_law_ae_real _ (integ j) (fun i l h => (ind i l h).comp (m j) (m j))
      (fun i => (ident i).comp (m j))
  filter_upwards [ll d md hd,ll r mr hr] with ω hf hg
  exact (tendsto_pi_nhds.mpr fun j => (hf j).div (hg j) (pos j).ne').prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => (hg j).inv₀ (pos j).ne')

/-- Continuous-time identification uses a short interval, since failure at
an individual time can have probability zero. For independent failure and
censor times, observed interval failures lie between the failure probability
times censor survival at the two interval endpoints. -/
theorem observedIntervalBounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T C : Ω → ℝ) (ind : IndepFun T C P) (a b : ℝ) :
    let D := T ⁻¹' Ioc a b
    let obs := D ∩ {ω | T ω ≤ C ω}
    P.real D * P.real (C ⁻¹' Ici b) ≤ P.real obs ∧
      P.real obs ≤ P.real D * P.real (C ⁻¹' Ici a) := by
  intro D obs
  have fact (t : ℝ) : P.real (D ∩ (C ⁻¹' Ici t)) = P.real D * P.real (C ⁻¹' Ici t) := by
    have eqn := ind.measure_inter_preimage_eq_mul (Ioc a b) (Ici t) measurableSet_Ioc measurableSet_Ici
    exact congrArg ENNReal.toReal eqn |>.trans ENNReal.toReal_mul
  rw [← fact b, ← fact a]
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h
    exact ⟨h.1, h.1.2.trans h.2⟩
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h
    exact ⟨h.1,h.1.1.le.trans h.2⟩

/-- At a density point of failure and a right continuity point of censoring
survival, the observed interval event rate identifies the failure hazard.
Both survival probabilities at the left endpoint must be positive. -/
theorem observedHazardRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T C : Ω → ℝ) (ind : IndepFun T C P) (a f : ℝ)
    (b : ℕ → ℝ) (right : ∀ n, a < b n)
    (density : Tendsto (fun n => P.real (T ⁻¹' Ioc a (b n))/(b n-a)) atTop (𝓝 f))
    (censor : Tendsto (fun n => P.real (C ⁻¹' Ici (b n))) atTop (𝓝 (P.real (C ⁻¹' Ici a))))
    (risk : 0 < P.real (T ⁻¹' Ici a)) (follow : 0 < P.real (C ⁻¹' Ici a)) :
    let obs := fun n => (T ⁻¹' Ioc a (b n)) ∩ {ω | T ω ≤ C ω}
    let atRisk := (T ⁻¹' Ici a) ∩ (C ⁻¹' Ici a)
    Tendsto (fun n => P.real (obs n)/(b n-a)/P.real atRisk) atTop
      (𝓝 (f/P.real (T ⁻¹' Ici a))) := by
  intro obs atRisk
  have rate : Tendsto (fun n => P.real (obs n)/(b n-a)) atTop (𝓝 (f*P.real (C ⁻¹' Ici a))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (density.mul censor) (density.mul_const _)
    · intro n
      simpa [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
        (observedIntervalBounds P T C ind a (b n)).1 (sub_pos.mpr (right n)).le
    · intro n
      simpa [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
        (observedIntervalBounds P T C ind a (b n)).2 (sub_pos.mpr (right n)).le
  have joint : P.real atRisk = P.real (T ⁻¹' Ici a)*P.real (C ⁻¹' Ici a) :=
    (congrArg ENNReal.toReal (ind.measure_inter_preimage_eq_mul (Ici a) (Ici a)
      measurableSet_Ici measurableSet_Ici)).trans ENNReal.toReal_mul
  simpa [joint, mul_div_mul_right _ _ follow.ne'] using rate.div_const (P.real atRisk)

/-- A directional derivative of the Breslow partial log likelihood at one
event time. A singleton failure set gives the ordinary Cox score. -/
theorem coxEventScore {J : Type*} (risk failures : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) :
    let Z := fun t => ∑ i ∈ risk, exp (η i+t*x i)
    HasDerivAt (fun t => (∑ i ∈ failures, (η i+t*x i))-(failures.card:ℝ)*log (Z t))
      ((∑ i ∈ failures, x i)-(failures.card:ℝ)*(∑ i ∈ risk, exp (η i)*x i)/Z 0) 0 := by
  intro Z
  have lin (i) : HasDerivAt (fun t : ℝ => η i+t*x i) (x i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (x i)).const_add (η i)
  have weight (i) : HasDerivAt (fun t => exp (η i+t*x i)) (exp (η i)*x i) 0 := by
    simpa using (lin i).exp
  have nz : Z 0 ≠ 0 := by
    dsimp [Z]; exact (Finset.sum_pos (fun i _ => exp_pos _) nonempty).ne'
  have den := (HasDerivAt.sum (u := risk) fun i _ => weight i).log nz
  convert (HasDerivAt.sum (u := failures) fun i _ => lin i).sub
    (den.const_mul (failures.card:ℝ)) using 1
  ring

/-- The derivative of the Cox risk-weighted covariate mean is its
risk-weighted second moment minus its squared mean. Multiplication by
the number of failures gives the observed Breslow information. -/
theorem coxRiskInformation {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) :
    let w := fun t i => exp (η i+t*x i)
    let Z := fun t => ∑ i ∈ risk, w t i
    let M := fun t => ∑ i ∈ risk, w t i*x i
    HasDerivAt (fun t => M t/Z t)
      ((∑ i ∈ risk, w 0 i*x i^2)/Z 0 - (M 0/Z 0)^2) 0 := by
  intro w Z M
  have weight (i) : HasDerivAt (fun t => w t i) (w 0 i*x i) 0 := by
    simpa [w] using (((hasDerivAt_id (0:ℝ)).mul_const (x i)).const_add (η i)).exp
  have num (i) : HasDerivAt (fun t => w t i*x i) (w 0 i*x i^2) 0 := by
    simpa [sq,mul_assoc] using (weight i).mul_const (x i)
  have nz : Z 0 ≠ 0 := (Finset.sum_pos (fun i (_ : i ∈ risk) => exp_pos _) nonempty).ne'
  have dz : HasDerivAt Z (M 0) 0 := HasDerivAt.sum fun i _ => weight i
  have dm : HasDerivAt M (∑ i ∈ risk, w 0 i*x i^2) 0 := HasDerivAt.sum fun i _ => num i
  convert dm.div dz nz using 1
  field_simp [nz]
  ring

/-- Conditional on one failure and its risk set, the Cox event score is
centered. Its second moment is the same information as the curvature.
Only the risk set at the current event is conditioned upon. -/
theorem coxConditionalMoments {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) :
    let Z := ∑ i ∈ risk, exp (η i)
    let p := fun i => exp (η i)/Z
    let m := ∑ i ∈ risk, p i*x i
    (∑ i ∈ risk, p i*(x i-m)) = 0 ∧
    (∑ i ∈ risk, p i*(x i-m)^2) = (∑ i ∈ risk, p i*x i^2)-m^2 := by
  intro Z p m
  have nz : Z ≠ 0 := (Finset.sum_pos (fun i (_ : i ∈ risk) => exp_pos _) nonempty).ne'
  have norm : ∑ i ∈ risk, p i = 1 := by
    dsimp only [p]; rw [← Finset.sum_div,div_self nz]
  constructor
  · simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,norm,one_mul]
    exact sub_self _
  · have term i : p i*(x i-m)^2 = p i*x i^2 - (p i*x i)*(2*m) + p i*m^2 := by ring
    simp_rw [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,norm,one_mul]
    change _ - m*(2*m)+m^2 = _
    ring

/-- The total directional score across successive failures has second
moment equal to the sum of expected conditional information contributions.
The risk-set histories may be dependent. The conditional moment hypotheses
are the single-failure Cox identities evaluated before each failure. -/
theorem coxAccumulatedInformation {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (past : ℕ → MeasurableSpace Ω)
    (sub : ∀ j, past j ≤ m₀) (score info : ℕ → Ω → ℝ)
    (known : ∀ i j, i < j → StronglyMeasurable[past j] (score i))
    (moment : ∀ j, MemLp (score j) 2 P)
    (center : ∀ j, P[score j|past j] =ᵐ[P] 0)
    (second : ∀ j, P[(fun ω => (score j ω)^2)|past j] =ᵐ[P] info j) (n : ℕ) :
    (∫ ω, (∑ j ∈ range n, score j ω)^2 ∂P) = ∑ j ∈ range n, ∫ ω, info j ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    let prev := fun ω => ∑ j ∈ range n, score j ω
    have l2 : MemLp prev 2 P := by
      simpa [prev] using memLp_finset_sum (range n) (fun j _ => moment j)
    have km : StronglyMeasurable[past n] prev :=
      Finset.stronglyMeasurable_sum _ (fun j hj => known j n (mem_range.mp hj))
    have ip := l2.integrable_mul (moment n)
    have cross := Population.weightedError (m₀ := m₀) (sub n) km ((moment n).integrable (by norm_num)) ip (center n)
    have sq := (memLp_two_iff_integrable_sq (moment n).aestronglyMeasurable).mp (moment n)
    have sp := (memLp_two_iff_integrable_sq l2.aestronglyMeasurable).mp l2
    have event : (∫ ω, (score n ω)^2 ∂P) = ∫ ω, info n ω ∂P := by
      rw [← integral_condExp (f := fun ω => (score n ω)^2) (sub n)]
      exact integral_congr_ae (second n)
    simp only [sum_range_succ]
    change (∫ ω, (prev ω+score n ω)^2 ∂P) = _
    have expand (ω) : (prev ω+score n ω)^2 = (prev ω)^2 + (score n ω)^2 + 2*((prev*score n) ω) := by
      simp; ring
    simp_rw [expand]
    have isum := integral_add (sp.add sq) (ip.const_mul 2)
    simp only [Pi.add_apply] at isum
    rw [isum,integral_add sp sq,integral_const_mul,cross,event]
    simp [prev,ih]

/-- At an interior partial likelihood maximum, the total event covariate
equals its fitted risk-set prediction, in each coefficient direction. Risk
sets, failure sets and covariates may all change between event times. -/
theorem coxFittedScore {T J : Type*} [Fintype T] (risk failures : T → Finset J)
    (η x : T → J → ℝ) (nonempty : ∀ t, (risk t).Nonempty) :
    let Z := fun t (b : ℝ) => ∑ i ∈ risk t, exp (η t i+b*x t i)
    let loglik := fun b => ∑ t, ((∑ i ∈ failures t, (η t i+b*x t i)) -
      ((failures t).card:ℝ)*log (Z t b))
    IsLocalMax loglik 0 →
    (∑ t, ∑ i ∈ failures t, x t i) =
      ∑ t, ((failures t).card:ℝ)*(∑ i ∈ risk t, exp (η t i)*x t i)/Z t 0 := by
  intro Z loglik optimum
  have score := HasDerivAt.sum (u := Finset.univ) fun t _ =>
    coxEventScore (risk t) (failures t) (η t) (x t) (nonempty t)
  have zero := optimum.hasDerivAt_eq_zero score
  exact sub_eq_zero.mp ((Finset.sum_sub_distrib ..).symm.trans zero)

/-- A bounded covariate bounds its single-failure Cox score uniformly over
the risk set and over the fitted parameter. This bound controls large
increments in the normalized accumulated score. -/
theorem coxIncrementBound {J : Type*} (risk : Finset J) (event : J) (member : event ∈ risk)
    (η x : J → ℝ) (K : ℝ) (bound : ∀ j ∈ risk, |x j| ≤ K) :
    let Z := ∑ j ∈ risk, exp (η j)
    |x event-(∑ j ∈ risk, exp (η j)*x j)/Z| ≤ 2*K := by
  intro Z
  have pos : 0 < Z := Finset.sum_pos (fun j _ => exp_pos _) ⟨event,member⟩
  have num : |∑ j ∈ risk, exp (η j)*x j| ≤ Z*K := by
    calc
      _ ≤ ∑ j ∈ risk, |exp (η j)*x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ risk, exp (η j)*K := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_left (bound j hj) (exp_pos _).le
      _ = Z*K := (Finset.sum_mul ..).symm
  have mean : |(∑ j ∈ risk, exp (η j)*x j)/Z| ≤ K := by
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
    simpa [mul_comm] using num
  exact (norm_sub_le (x event) _).trans ((add_le_add (bound event member) mean).trans_eq (two_mul K).symm)

/-- Along a coefficient direction, differentiating the Cox risk-set
information gives its third central moment, expressed in raw moments. -/
theorem coxInformationSlope {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) (b : ℝ) :
    let w := fun t i => exp (η i+t*x i)
    let Z := fun t => ∑ i ∈ risk, w t i
    let m := fun (k : ℕ) t => (∑ i ∈ risk, w t i*x i^k)/Z t
    HasDerivAt (fun t => m 2 t-(m 1 t)^2)
      (m 3 b-3*m 1 b*m 2 b+2*(m 1 b)^3) b := by
  intro w Z m
  have weight (i) : HasDerivAt (fun t => w t i) (w b i*x i) b := by
    simpa [w] using (((hasDerivAt_id b).mul_const (x i)).const_add (η i)).exp
  have nz : Z b ≠ 0 := (Finset.sum_pos (fun i (_ : i ∈ risk) => exp_pos _) nonempty).ne'
  have dz : HasDerivAt Z (∑ i ∈ risk, w b i*x i) b := HasDerivAt.sum fun i _ => weight i
  have dm (k : ℕ) : HasDerivAt (m k) (m (k+1) b-m k b*m 1 b) b := by
    have term (i) : HasDerivAt (fun t => w t i*x i^k) (w b i*x i^(k+1)) b := by
      convert (weight i).mul_const (x i^k) using 1
      ring
    convert (HasDerivAt.sum (u := risk) (fun i _ => term i)).div dz nz using 1
    dsimp only [m]
    simp only [pow_one]
    field_simp [nz]
    ring
  convert (dm 2).sub ((dm 1).pow 2) using 1
  norm_num
  ring

/-- Bounded covariates give a bound on every raw risk-set moment,
uniform in the fitted index and in the choice of nonempty risk set. -/
theorem coxRiskMomentBound {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) (K : ℝ) (bound : ∀ i ∈ risk, |x i| ≤ K) (k : ℕ) :
    |(∑ i ∈ risk, exp (η i)*x i^k)/(∑ i ∈ risk, exp (η i))| ≤ K^k := by
  have pos := Finset.sum_pos (fun i (_ : i ∈ risk) => exp_pos (η i)) nonempty
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_pos (exp_pos _),abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (bound i hi) _) (exp_pos _).le

/-- With bounded directional covariates, changing the scalar coefficient
changes the event information by at most 6K³ times the coefficient change.
The constant is uniform over nonempty risk sets. -/
theorem coxInformationChange {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) (K : ℝ) (hk : 0 ≤ K) (bound : ∀ i ∈ risk, |x i| ≤ K)
    (a b : ℝ) :
    let m := fun (k : ℕ) t => (∑ i ∈ risk, exp (η i+t*x i)*x i^k)/(∑ i ∈ risk, exp (η i+t*x i))
    let info := fun t => m 2 t-(m 1 t)^2
    |info b-info a| ≤ (6*K^3)*|b-a| := by
  intro m info
  have mom (k : ℕ) (t : ℝ) : |m k t| ≤ K^k :=
    coxRiskMomentBound risk (fun i => η i+t*x i) x nonempty K bound k
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (coxInformationSlope risk η x nonempty t).hasDerivWithinAt) _ (Set.mem_univ a) (Set.mem_univ b)
  intro t _
  change |m 3 t-3*m 1 t*m 2 t+2*(m 1 t)^3| ≤ _
  have h₁ : |m 1 t| ≤ K := by simpa using mom 1 t
  have h₁₂ := mul_le_mul h₁ (mom 2 t) (abs_nonneg _) hk
  have h₁₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 3
  have tri (u v : ℝ) : |u-v| ≤ |u|+|v| := norm_sub_le u v
  have step := (abs_add_le (m 3 t-3*m 1 t*m 2 t) (2*(m 1 t)^3)).trans
    (add_le_add_right (tri _ _) _)
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at step
  nlinarith only [step,h₁₂,h₁₃,mom 3 t]

/-- For a sequence of changing risk sets, consistency of the scalar
coefficient transfers convergence of the event information at the true
coefficient to the information at the fitted coefficient. -/
theorem coxFittedRiskInformation {J : Type*} (risk : ℕ → Finset J)
    (η x : ℕ → J → ℝ) (nonempty : ∀ n, (risk n).Nonempty)
    (K : ℝ) (hk : 0 ≤ K) (bound : ∀ n i, i ∈ risk n → |x n i| ≤ K)
    (fit : ℕ → ℝ) (a I : ℝ) (consistent : Tendsto fit atTop (𝓝 a)) :
    let m := fun n (k : ℕ) t =>
      (∑ i ∈ risk n, exp (η n i+t*x n i)*x n i^k)/(∑ i ∈ risk n, exp (η n i+t*x n i))
    let info := fun n t => m n 2 t-(m n 1 t)^2
    Tendsto (fun n => info n a) atTop (𝓝 I) → Tendsto (fun n => info n (fit n)) atTop (𝓝 I) := by
  intro m info oracle
  have delta : Tendsto (fun n => |fit n-a|) atTop (𝓝 0) := by
    simpa using (consistent.sub (tendsto_const_nhds (x := a))).abs
  have upper : Tendsto (fun n => (6*K^3)*|fit n-a|) atTop (𝓝 0) := by
    simpa using delta.const_mul (6*K^3)
  have err : Tendsto (fun n => info n (fit n)-info n a) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro n
      exact coxInformationChange (risk n) (η n) (x n) (nonempty n) K hk (bound n) a (fit n)
    · exact upper
  simpa using err.add oracle

/-- Normalized accumulated Cox information sums the risk variance over
observed failures. A uniform risk-variance approximation on the observed
failure times suffices. The limiting integrand need not be continuous in
time, and distinct observations can have the same failure time. -/
theorem coxInformationAtFailures {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i l, i ≠ l → IndepFun (X i) (X l) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time : T → ℝ) (failure : T → Bool) (V : ℝ → ℝ) (Vhat : ℕ → Ω → ℝ → ℝ) :
    let v := fun z => if failure z then V (time z) else 0
    Measurable v → Integrable (fun ω => v (X 0 ω)) P →
    (∀ᵐ ω ∂P, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, 0 ≤ e n ∧
      ∀ i ∈ range n, failure (X i ω) = true →
        |Vhat n ω (time (X i ω))-V (time (X i ω))| ≤ e n) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n,
      if failure (X i ω) then Vhat n ω (time (X i ω)) else 0)/(n:ℝ)) atTop
      (𝓝 (∫ ω, v (X 0 ω) ∂P)) := by
  intro v meas integ uniform
  have ll := strong_law_ae_real (fun i ω => v (X i ω)) integ
    (fun i l h => (ind i l h).comp meas meas) (fun i => (ident i).comp meas)
  filter_upwards [ll,uniform] with ω oracle hu
  obtain ⟨e,he,h⟩ := hu
  let d := fun n i => (if failure (X i ω) then Vhat n ω (time (X i ω)) else 0)-v (X i ω)
  have err : Tendsto (fun n : ℕ => (∑ i ∈ range n, d n i)/(n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ he
    intro n
    by_cases hn : n = 0
    · simpa [hn] using (h 0).1
    have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ range n, e n := Finset.sum_le_sum fun i hi => by
        cases hf : failure (X i ω) <;> simp [d,v,hf,(h n).1,(h n).2 i hi]
      _ = _ := by simp [mul_comm]
  have result := err.add oracle
  simpa [d,Finset.sum_sub_distrib,sub_div] using result

end EconometricsGuide.Survival
open Real Finset Filter Set
open scoped Topology
namespace EconometricsGuide.Survival

/-- At any collection of observed event times, the difference between
exponential Nelson–Aalen survival and the Kaplan–Meier product is bounded
by the sum of squared hazard jumps. -/
theorem productLimitJumpBound {I : Type*} (s : Finset I) (h : I → ℝ)
    (valid : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1) :
    0 ≤ exp (-(∑ i ∈ s, h i)) - ∏ i ∈ s, (1-h i) ∧
    exp (-(∑ i ∈ s, h i)) - (∏ i ∈ s, (1-h i)) ≤ ∑ i ∈ s, (h i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₁ := valid i (mem_insert_self ..)
    have hs j (hj : j ∈ s) := valid j (mem_insert_of_mem hj)
    obtain ⟨lo,up⟩ := ih hs
    have single : 0 ≤ exp (-h i)-(1-h i) := by linarith [add_one_le_exp (-h i)]
    have hi' : exp (-h i)-(1-h i) ≤ (h i)^2 := by
      have aux : exp (-h i) ≤ (1+h i)⁻¹ := by
        rw [exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (h i)])
      have calc' : (1+h i)⁻¹ ≤ 1-h i+(h i)^2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0<1+h i)]
        nlinarith [pow_nonneg h₁.1 3]
      linarith
    let S := ∏ j ∈ s, (1-h j)
    have nonneg : 0 ≤ S := prod_nonneg fun j hj => sub_nonneg.mpr (hs j hj).2
    have cap : S ≤ 1 := prod_le_one (fun j hj => sub_nonneg.mpr (hs j hj).2)
      (fun j hj => by linarith [(hs j hj).1])
    have ex := exp_le_one_iff.mpr (neg_nonpos.mpr h₁.1)
    rw [sum_insert hi,prod_insert hi,sum_insert hi,neg_add,exp_add]
    change 0 ≤ _ - (1-h i)*S ∧ _ - (1-h i)*S ≤ _
    have eqn : exp (-h i)*exp (-(∑ j ∈ s, h j))-(1-h i)*S =
      exp (-h i)*(exp (-(∑ j ∈ s, h j))-S)+(exp (-h i)-(1-h i))*S := by ring
    rw [eqn]
    exact ⟨add_nonneg (mul_nonneg (exp_pos _).le lo) (mul_nonneg single nonneg),
      by linarith [(mul_le_of_le_one_left lo ex).trans up,
        (mul_le_of_le_one_right single cap).trans hi']⟩

/-- For a risk fraction bounded below by c and at most b tied failures per
event time, the survival approximation error is at most b/(c² n).
The bound holds on every prefix of the observed event times. -/
theorem productLimitRiskBound {I : Type*} (s : Finset I) (d r : I → ℝ)
    (n c b : ℝ) (bn : 0 ≤ b) (hn : 0<n) (hc : 0<c) (total : ∑ i ∈ s, d i ≤ n)
    (risk : ∀ i ∈ s, c*n ≤ r i)
    (deaths : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ r i ∧ d i ≤ b) :
    |exp (-(∑ i ∈ s, d i/r i)) - ∏ i ∈ s, (1-d i/r i)| ≤ b/(c^2*n) := by
  have floor := mul_pos hc hn
  have pos i (hi : i ∈ s) := lt_of_lt_of_le floor (risk i hi)
  have h := productLimitJumpBound s (fun i => d i/r i) fun i hi =>
    ⟨div_nonneg (deaths i hi).1 (pos i hi).le,(div_le_one (pos i hi)).mpr (deaths i hi).2.1⟩
  rw [abs_of_nonneg h.1]
  apply h.2.trans
  calc
    _ ≤ ∑ i ∈ s, (b/(c*n)^2)*d i := by
      apply sum_le_sum
      intro i hi
      have di := deaths i hi
      have low := risk i hi
      rw [div_pow]
      calc
        _ ≤ (d i)^2/(c*n)^2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos floor)
          (by nlinarith [mul_self_le_mul_self floor.le low])
        _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right di.2.2 di.1]) (sq_nonneg _)
    _ = (b/(c*n)^2)*(∑ i ∈ s, d i) := (mul_sum ..).symm
    _ ≤ (b/(c*n)^2)*n := mul_le_mul_of_nonneg_left total (div_nonneg bn (sq_nonneg _))
    _ = _ := by field_simp; ring
end EconometricsGuide.Survival

namespace EconometricsGuide.Survival
open Real Finset Filter

/-- Uniform root-n equivalence of the product-limit and exponential cumulative
hazard curves on prefixes with bounded ties and a positive risk fraction. -/
theorem productLimitUniformRootN {I T : Type*} (s : ℕ → T → Finset I)
    (d r : ℕ → I → ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (total : ∀ n t, ∑ i ∈ s n t, d n i ≤ n)
    (risk : ∀ n t i, i ∈ s n t → c*n ≤ r n i)
    (deaths : ∀ n t i, i ∈ s n t → 0 ≤ d n i ∧ d n i ≤ r n i ∧ d n i ≤ b) :
    TendstoUniformly (fun (n : ℕ) t => sqrt n * (exp (-(∑ i ∈ s n t, d n i/r n i)) -
      ∏ i ∈ s n t, (1-d n i/r n i))) (fun _ => 0) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt ((b/(c^2*ε))^2 + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have big : (b/(c^2*ε))^2 + 1 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have pos : 0 < (n : ℝ) := by nlinarith [sq_nonneg (b/(c^2*ε))]
  have sq := Real.sq_sqrt pos.le
  have root : b/(c^2*ε) < sqrt n := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (sqrt_nonneg _) h]
  have small := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hc) he)).mp root
  intro t
  rw [Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (productLimitRiskBound _ _ _ _ _ _ hb pos hc (total n t) (risk n t) (deaths n t))
    (sqrt_nonneg _))
  rw [← mul_div_assoc, div_lt_iff₀ (mul_pos (sq_pos_of_pos hc) pos)]
  nlinarith [mul_lt_mul_of_pos_left small (sqrt_pos.2 pos),
    congrArg (fun x : ℝ => x*(c^2*ε)) sq]
end EconometricsGuide.Survival

namespace EconometricsGuide.Survival
open Real

/-- Equations 9–10. Dividing the Weibull density by survival gives the hazard. -/
theorem weibullDensityOverSurvival (θ α t : ℝ) :
    (α * θ ^ α * t ^ (α - 1) * exp (-((θ*t)^α))) / exp (-((θ*t)^α)) =
      α * θ ^ α * t ^ (α - 1) := by
  field_simp

/-- In a Weibull accelerated failure time model, a unit change multiplies
the time scale by exp β. The inverse time scale θ becomes θ exp(-β);
the hazard multiplier is exp(-β/σ) for AFT scale σ. -/
theorem weibullAftHazardMultiplier {θ : ℝ} (hθ : 0 ≤ θ) (σ β t : ℝ) :
    (1/σ) * (θ * exp (-β)) ^ (1/σ) * t ^ (1/σ - 1) =
    exp (-β/σ) * ((1/σ) * θ ^ (1/σ) * t ^ (1/σ - 1)) := by
  rw [Real.mul_rpow hθ (exp_pos _).le, ← Real.exp_mul]
  rw [show -β * (1/σ) = -β/σ by ring]
  ring
end EconometricsGuide.Survival

namespace EconometricsGuide.Survival
open Finset

/-- At a fixed date let a and b be the uncensored-risk population masses
before any censoring is applied, h and k the stratum failure hazards, and
u and v the respective censor survival probabilities. Conditional independence
gives observed failure masses a*u*h and b*v*k. -/
theorem pooledHazardSelectionBias (a b u v h k : ℝ)
    (population : 0 < a+b) (observed : 0 < a*u+b*v) :
    (a*u*h+b*v*k)/(a*u+b*v) - (a*h+b*k)/(a+b) =
      a*b*(u-v)*(h-k)/((a*u+b*v)*(a+b)) := by
  field_simp [population.ne', observed.ne']
  <;> ring

/-- With positive censor survival in each stratum, inverse censor weights
recover the marginal hazard from the factorized observed failure and risk
masses, for any finite number of strata. -/
theorem inverseCensorWeightedHazard {I : Type*} (s : Finset I)
    (risk uncensored hazard : I → ℝ) (positive : ∀ i ∈ s, 0 < uncensored i)
    (_riskPositive : 0 < ∑ i ∈ s, risk i) :
    (∑ i ∈ s, risk i * uncensored i * hazard i / uncensored i) /
    (∑ i ∈ s, risk i * uncensored i / uncensored i) =
    (∑ i ∈ s, risk i * hazard i) / (∑ i ∈ s, risk i) := by
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;> field_simp [(positive i hi).ne'] <;> ring
end EconometricsGuide.Survival

namespace EconometricsGuide.Survival
open Real

/-- Log-logistic hazard, written in terms of the scale raised to shape k. -/
noncomputable def logLogisticHazard (k scalePow t : ℝ) : ℝ :=
  k * t ^ (k-1) / (scalePow + t^k)

/-- With common positive shape, equality of two log-logistic hazard ratios
at two distinct positive times is equivalent to equality of the scales
(parameterized by their positive k-th powers). -/
theorem logLogisticRatioEqual_iff {k a b s t : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : s < t) :
    logLogisticHazard k a s / logLogisticHazard k b s =
    logLogisticHazard k a t / logLogisticHazard k b t ↔ a = b := by
  have ratio (x : ℝ) (hx : 0 < x) :
      logLogisticHazard k a x / logLogisticHazard k b x = (b+x^k)/(a+x^k) := by
    unfold logLogisticHazard
    have hp := rpow_pos_of_pos hx k
    have hq := rpow_pos_of_pos hx (k-1)
    field_simp [hk.ne', hq.ne', (add_pos ha hp).ne', (add_pos hb hp).ne']
    <;> ring
  rw [ratio s hs, ratio t (hs.trans ht)]
  constructor
  · intro h
    have cross := (div_eq_div_iff (add_pos ha (rpow_pos_of_pos hs k)).ne'
      (add_pos ha (rpow_pos_of_pos (hs.trans ht) k)).ne').mp h
    have prod : (a-b)*(t^k-s^k) = 0 := by nlinarith only [cross]
    have strict := Real.rpow_lt_rpow hs.le ht hk
    rcases mul_eq_zero.mp prod with eq | eq <;> linarith
  · rintro rfl
    simp [(add_pos ha (rpow_pos_of_pos hs k)).ne',
      (add_pos ha (rpow_pos_of_pos (hs.trans ht) k)).ne']
end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- On any event-time prefix with bounded ties and at least c*n survivors
in each risk set after failures, Greenwood's relative variance differs
from the Nelson–Aalen variance sum by at most b/(c³*n²). -/
theorem greenwoodRiskBound {I : Type*} (s : Finset I) (d r : I → ℝ)
    (n c b : ℝ) (hn : 0 < n) (hc : 0 < c) (hb : 0 ≤ b)
    (total : ∑ i ∈ s, d i ≤ n)
    (risk : ∀ i ∈ s, c*n ≤ r i - d i)
    (deaths : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ b) :
    |(∑ i ∈ s, d i/(r i*(r i-d i))) - ∑ i ∈ s, d i/(r i)^2| ≤ b/(c^3*n^2) := by
  have floor := mul_pos hc hn
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ s, (b/(c*n)^3)*d i := by
      apply sum_le_sum
      intro i hi
      have di := deaths i hi
      have post := risk i hi
      have pre : c*n ≤ r i := by linarith
      have rp := floor.trans_le pre
      have pp := floor.trans_le post
      have eqn : d i/(r i*(r i-d i)) - d i/(r i)^2 =
          (d i)^2/((r i)^2*(r i-d i)) := by field_simp; ring
      rw [eqn, abs_of_nonneg (by positivity)]
      have dom : (c*n)^3 ≤ (r i)^2*(r i-d i) := by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ floor.le pre 2) post floor.le (sq_nonneg _)
      calc
        _ ≤ (d i)^2/(c*n)^3 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) dom
        _ ≤ _ := by rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ (by positivity)
                    nlinarith [mul_le_mul_of_nonneg_right di.2 di.1]
    _ = (b/(c*n)^3)*(∑ i ∈ s, d i) := (mul_sum ..).symm
    _ ≤ (b/(c*n)^3)*n := mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by field_simp; ring

end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- Replacing empirical risk fractions by population fractions in the
scaled Nelson–Aalen variance costs at most twice the uniform risk error
divided by the cube of their common positive lower bound. The failure
masses are normalized by sample size, so their sum is at most one. -/
theorem nelsonAalenVarianceRiskError {I : Type*} (s : Finset I) (w p q : I → ℝ)
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 ≤ δ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i ≤ 1) (hp : ∀ i ∈ s, c ≤ p i)
    (hq : ∀ i ∈ s, c ≤ q i) (err : ∀ i ∈ s, |p i-q i| ≤ δ) :
    |(∑ i ∈ s, w i/(p i)^2) - ∑ i ∈ s, w i/(q i)^2| ≤ 2*δ/c^3 := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ s, w i * (2*δ/c^3) := by
      apply sum_le_sum
      intro i hi
      have a := hc.trans_le (hp i hi)
      have b := hc.trans_le (hq i hi)
      have invp := one_div_le_one_div_of_le hc (hp i hi)
      have invq := one_div_le_one_div_of_le hc (hq i hi)
      have eqn : w i/(p i)^2-w i/(q i)^2 =
          w i*(q i-p i)*((1/p i)*(1/q i)*(1/p i+1/q i)) := by field_simp; ring
      rw [eqn, abs_mul, abs_mul, abs_of_nonneg (hw i hi), abs_sub_comm (q i),
        abs_of_nonneg (by positivity : 0 ≤ 1/p i*(1/q i)*(1/p i+1/q i))]
      calc
        _ ≤ (w i*δ)*((1/c)*(1/c)*(1/c+1/c)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (err i hi) (hw i hi)) _ (by positivity)
            (mul_nonneg (hw i hi) hδ)
          exact mul_le_mul (mul_le_mul invp invq (by positivity) (by positivity))
            (add_le_add invp invq) (by positivity) (by positivity)
        _ = _ := by ring
    _ = (∑ i ∈ s, w i)*(2*δ/c^3) := (sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (by positivity) mass

end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- A uniform discrepancy in cumulative failure mass controls integration
against any bounded nonnegative increasing event-time weight. -/
theorem weightedFailurePrefixBound (n : ℕ) (a z : ℕ → ℝ) (M δ : ℝ)
    (hδ : 0 ≤ δ) (ha : ∀ k, 0 ≤ a k) (mono : Monotone a) (cap : ∀ k, a k ≤ M)
    (hprefix : ∀ k ≤ n, |∑ i ∈ range k, z i| ≤ δ) :
    |∑ i ∈ range n, a i * z i| ≤ 2*M*δ := by
  have parts := sum_range_by_parts a z n
  simp only [smul_eq_mul] at parts
  rw [parts]
  apply (abs_sub ..).trans
  have head : |a (n-1)*(∑ i ∈ range n, z i)| ≤ M*δ := by
    rw [abs_mul,abs_of_nonneg (ha _)]
    exact mul_le_mul (cap _) (hprefix n le_rfl) (abs_nonneg _) ((ha _).trans (cap 0))
  have tailBound : |∑ i ∈ range (n-1), (a (i+1)-a i)*(∑ j ∈ range (i+1), z j)| ≤ M*δ := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i ∈ range (n-1), (a (i+1)-a i)*δ := by
        apply sum_le_sum
        intro i hi
        have pos := sub_nonneg.mpr (mono (Nat.le_succ i))
        rw [abs_mul,abs_of_nonneg pos]
        exact mul_le_mul_of_nonneg_left (hprefix _ (by have := mem_range.mp hi; omega)) pos
      _ = (a (n-1)-a 0)*δ := by rw [← sum_mul, sum_range_sub]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [cap (n-1), ha 0]) hδ
  linarith

/-- Joint error bound for the scaled variance estimator on an ordered
event grid: empirical risk fractions and cumulative failures may both vary. -/
theorem nelsonAalenVariancePrefixError (n : ℕ) (w v p q : ℕ → ℝ) (c δ ε : ℝ)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hw : ∀ i ∈ range n, 0 ≤ w i)
    (mass : ∑ i ∈ range n, w i ≤ 1) (hp : ∀ i ∈ range n, c ≤ p i)
    (hq : ∀ i, c ≤ q i) (decr : Antitone q)
    (risk : ∀ i ∈ range n, |p i-q i| ≤ δ)
    (fail : ∀ k ≤ n, |∑ i ∈ range k, (w i-v i)| ≤ ε) :
    |(∑ i ∈ range n, w i/(p i)^2) - ∑ i ∈ range n, v i/(q i)^2| ≤
      2*δ/c^3 + 2*(1/c^2)*ε := by
  apply (abs_sub_le _ (∑ i ∈ range n, w i/(q i)^2) _).trans
  apply add_le_add (nelsonAalenVarianceRiskError _ _ _ _ _ _ hc hδ hw mass hp
    (fun i _ => hq i) risk)
  rw [← sum_sub_distrib]
  simp_rw [← sub_div, div_eq_inv_mul]
  apply weightedFailurePrefixBound _ _ _ _ _ hε (fun i => by positivity) _ _ fail
  · intro i j hij
    exact inv_anti₀ (sq_pos_of_pos (hc.trans_le (hq j)))
      (pow_le_pow_left₀ (hc.trans_le (hq j)).le (decr hij) 2)
  · intro i
    simpa using inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hq i) 2)

end EconometricsGuide.Survival
open MeasureTheory Finset
namespace EconometricsGuide.Survival

/-- For a finite failure-time measure (restricted to the horizon of interest),
assign each failure time to its grid cell. The population variance sum differs
from the continuous-time integral by at most total failure mass times the
within-cell error of the inverse squared risk fraction. -/
theorem varianceGridIntegralError {I : Type*} [Fintype I] [DecidableEq I]
    (F : Measure ℝ) [IsFiniteMeasure F] (cell : ℝ → I)
    (meas : ∀ i, MeasurableSet {t | cell t = i}) (q : I → ℝ) (risk : ℝ → ℝ)
    (hi : Integrable (fun t => 1/(risk t)^2) F) (ε : ℝ)
    (osc : ∀ᵐ t ∂F, |1/(q (cell t))^2 - 1/(risk t)^2| ≤ ε) :
    |(∑ i, F.real {t | cell t = i}/(q i)^2) - ∫ t, 1/(risk t)^2 ∂F| ≤ F.real Set.univ * ε := by
  classical
  let w := fun i => 1/(q i)^2
  have piece (t : ℝ) : (∑ i, ({s | cell s = i} : Set ℝ).indicator (fun _ => w i) t) =
      w (cell t) := by simp [Set.indicator, eq_comm]
  have intg i : Integrable (({s | cell s = i} : Set ℝ).indicator (fun _ => w i)) F :=
    (integrable_const _).indicator (meas i)
  have grid : (∑ i, F.real {t | cell t = i}/(q i)^2) = ∫ t, w (cell t) ∂F := by
    simp_rw [← piece, integral_finset_sum _ fun i _ => intg i, integral_indicator_const _ (meas _)]
    simp [w,div_eq_mul_inv]
  have hstep : Integrable (fun t => w (cell t)) F := by
    simp_rw [← piece]
    exact integrable_finset_sum _ fun i _ => intg i
  rw [grid, ← integral_sub hstep hi]
  calc
    _ ≤ ∫ t, |w (cell t)-1/(risk t)^2| ∂F := by
      simp only [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm (μ := F) (fun t => w (cell t)-1/(risk t)^2)
    _ ≤ ∫ _ : ℝ, ε ∂F := integral_mono_ae (hstep.sub hi).abs (integrable_const _) osc
    _ = _ := by simp [smul_eq_mul]

end EconometricsGuide.Survival
open MeasureTheory Filter Finset
open scoped Topology
namespace EconometricsGuide.Survival

/-- On a compact horizon with positive continuous risk, refining measurable
failure-time partitions recovers the continuous-time variance integral. -/
theorem varianceGridIntegralLimit {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (F : Measure ℝ) [IsFiniteMeasure F] (K : Set ℝ) (compact : IsCompact K)
    (support : ∀ᵐ t ∂F, t ∈ K) (risk : ℝ → ℝ) (cont : ContinuousOn risk K)
    (pos : ∀ t ∈ K, 0 < risk t) (hi : Integrable (fun t => 1/(risk t)^2) F)
    (cell : ∀ n, ℝ → I n) (meas : ∀ n i, MeasurableSet {t | cell n t = i})
    (tag : ∀ n, I n → ℝ) (tags : ∀ n i, tag n i ∈ K)
    (mesh : ℕ → ℝ) (shrinks : Tendsto mesh atTop (𝓝 0))
    (diam : ∀ n, ∀ᵐ t ∂F, dist (tag n (cell n t)) t ≤ mesh n) :
    Tendsto (fun n => ∑ i, F.real {t | cell n t = i}/(risk (tag n i))^2)
      atTop (𝓝 (∫ t, 1/(risk t)^2 ∂F)) := by
  have smooth : ContinuousOn (fun t => 1/(risk t)^2) K :=
    continuousOn_const.div (cont.pow 2) (fun t ht => pow_ne_zero _ (pos t ht).ne')
  have uniform := Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous smooth)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := F.real Set.univ
  have hm : 0 ≤ M := ENNReal.toReal_nonneg
  have hM : 0 < M+1 := by linarith
  obtain ⟨δ, hd, hδ⟩ := uniform (ε/(M+1)) (div_pos he hM)
  filter_upwards [shrinks.eventually_lt_const hd] with n hn
  rw [Real.dist_eq]
  apply (varianceGridIntegralError F (cell n) (meas n) (fun i => risk (tag n i)) risk hi _ _).trans_lt
  · change M * (ε/(M+1)) < ε
    rw [← mul_div_assoc, div_lt_iff₀ hM]
    linarith
  · filter_upwards [support, diam n] with t ht hdia
    exact (hδ _ (tags n _) t ht (hdia.trans_lt hn)).le

end EconometricsGuide.Survival
open MeasureTheory Filter Finset
open scoped Topology
namespace EconometricsGuide.Survival

/-- Consistency of the scaled Nelson–Aalen variance along any sample path
with uniformly accurate risk fractions and cumulative failure fractions. -/
theorem nelsonAalenVarianceIntegralLimit (F : Measure ℝ) [IsFiniteMeasure F]
    (K : Set ℝ) (compact : IsCompact K) (support : ∀ᵐ t ∂F, t ∈ K)
    (risk : ℝ → ℝ) (cont : ContinuousOn risk K) (c : ℝ) (hc : 0 < c)
    (floor : ∀ t ∈ K, c ≤ risk t) (hi : Integrable (fun t => 1/(risk t)^2) F)
    (N : ℕ → ℕ) (cell : ∀ n, ℝ → Fin (N n))
    (meas : ∀ n i, MeasurableSet {t | cell n t = i}) (tag : ℕ → ℕ → ℝ)
    (tags : ∀ n i, tag n i ∈ K) (decr : ∀ n, Antitone (fun i => risk (tag n i)))
    (mesh : ℕ → ℝ) (shrinks : Tendsto mesh atTop (𝓝 0))
    (diam : ∀ n, ∀ᵐ t ∂F, dist (tag n (cell n t)) t ≤ mesh n)
    (w p : ℕ → ℕ → ℝ) (hw : ∀ n i, i ∈ range (N n) → 0 ≤ w n i)
    (mass : ∀ n, ∑ i ∈ range (N n), w n i ≤ 1) (hp : ∀ n i, i ∈ range (N n) → c ≤ p n i)
    (δ ε : ℕ → ℝ) (hd : ∀ n, 0 ≤ δ n) (he : ∀ n, 0 ≤ ε n)
    (ld : Tendsto δ atTop (𝓝 0)) (le : Tendsto ε atTop (𝓝 0))
    (rd : ∀ n i, i ∈ range (N n) → |p n i-risk (tag n i)| ≤ δ n)
    (fd : ∀ n k, k ≤ N n → |∑ i ∈ range k,
      (w n i - F.real {t | (cell n t).val = i})| ≤ ε n) :
    Tendsto (fun n => ∑ i ∈ range (N n), w n i/(p n i)^2) atTop
      (𝓝 (∫ t, 1/(risk t)^2 ∂F)) := by
  let v := fun n i => F.real {t | (cell n t).val = i}
  let pop := fun n => ∑ i ∈ range (N n), v n i/(risk (tag n i))^2
  have grid := varianceGridIntegralLimit F K compact support risk cont
    (fun t ht => hc.trans_le (floor t ht)) hi cell meas (fun n i => tag n i)
    (fun n i => tags n i) mesh shrinks diam
  have poplim : Tendsto pop atTop (𝓝 (∫ t, 1/(risk t)^2 ∂F)) := by
    apply grid.congr
    intro n
    dsimp [pop,v]
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Fin.val_inj]
  have gap : Tendsto (fun n => (∑ i ∈ range (N n), w n i/(p n i)^2)-pop n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => nelsonAalenVariancePrefixError (N n) (w n) (v n) (p n)
      (fun i => risk (tag n i)) c (δ n) (ε n) hc (hd n) (he n) (hw n) (mass n) (hp n)
      (fun i => floor _ (tags n i)) (decr n) (rd n) (fd n))
    have hlim : Tendsto (fun n => 2*δ n/c^3 + 2*(1/c^2)*ε n) atTop (𝓝 (2*0/c^3 + 2*(1/c^2)*0)) := ((ld.const_mul 2).div_const _).add (le.const_mul _)
    simpa using hlim
  simpa only [sub_add_cancel,zero_add] using gap.add poplim

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Filter Set Finset
namespace EconometricsGuide.Survival

/-- The empirical fraction of subjects with an observed failure by time t
converges almost surely uniformly on compact horizons. The event mark may
depend on exit time, allowing censored observations in the same sample. -/
theorem empiricalObservedFailureCDF {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i l, i ≠ l → IndepFun (X i) (X l) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time : T → ℝ) (mt : Measurable time) (event : Set T) (me : MeasurableSet event)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let mark := event.indicator (fun _ => (1:ℝ))
    let term := fun t z => if time z ≤ t then mark z else 0
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n t => (∑ i ∈ range n, term t (X i ω))/(n:ℝ))
        (fun t => ∫ a, term t (X 0 a) ∂P) atTop K := by
  intro mark term
  have mm : Measurable mark := measurable_const.indicator me
  have mz := (ident 0).aemeasurable_fst
  have integ : Integrable (fun ω => mark (X 0 ω)) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono' (mm.comp_aemeasurable mz).aestronglyMeasurable
    exact .of_forall fun ω => by by_cases h : X 0 ω ∈ event <;> simp [mark,h]
  have negatom (r : ℝ) : ∀ᵐ ω ∂P, -time (X 0 ω) ≠ r := by
    filter_upwards [atom (-r)] with ω h
    exact fun he => h (by linarith)
  have cont := riskTailContinuous P (fun ω => -time (X 0 ω)) _ (mt.comp_aemeasurable mz).neg integ negatom
  have law := empiricalWeightedRisk P X ind ident (fun z => -time z) mark mt.neg mm
    (fun z => by by_cases h : z ∈ event <;> simp [mark,h]) integ cont
  filter_upwards [law] with ω h
  intro K hk
  have reflected := Metric.tendstoUniformlyOn_iff.mp (h ((fun t : ℝ => -t) '' K) (hk.image continuous_neg))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [reflected ε he] with n hn
  intro t ht
  simpa [term] using hn (-t) ⟨t, ht, rfl⟩

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology
namespace EconometricsGuide.Survival

/-- Uniform risk convergence controls variance replacement even at random
failure times chosen using the very same subjects. Only times carrying
failure mass on the chosen horizon enter the sums. -/
theorem varianceAtObservedTimes {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : Set ℝ} (p : ℕ → Ω → ℝ → ℝ) (q : ℝ → ℝ)
    (c : ℝ) (hc : 0 < c) (floor : ∀ t ∈ K, 2*c ≤ q t)
    (uniform : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => p n ω) q atTop K)
    (s : ℕ → Ω → Finset I) (t w : ℕ → Ω → I → ℝ)
    (tags : ∀ n ω i, i ∈ s n ω → t n ω i ∈ K)
    (nonneg : ∀ n ω i, i ∈ s n ω → 0 ≤ w n ω i)
    (mass : ∀ n ω, ∑ i ∈ s n ω, w n ω i ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ s n ω, w n ω i/(p n ω (t n ω i))^2) -
      ∑ i ∈ s n ω, w n ω i/(q (t n ω i))^2) atTop (𝓝 0) := by
  filter_upwards [uniform] with ω h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min c (ε*c^3/4)
  have hd : 0 < δ := lt_min hc (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hd] with n hn
  have close i (hi : i ∈ s n ω) : |p n ω (t n ω i)-q (t n ω i)| < δ := by
    simpa only [Real.dist_eq, abs_sub_comm] using hn _ (tags n ω i hi)
  rw [Real.dist_eq, sub_zero]
  apply (nelsonAalenVarianceRiskError _ _ _ _ c δ hc hd.le (nonneg n ω) (mass n ω) _ _
    (fun i hi => (close i hi).le)).trans_lt
  · apply (div_lt_iff₀ (pow_pos hc 3)).2
    have small : δ ≤ ε*c^3/4 := min_le_right .. 
    linarith [mul_pos he (pow_pos hc 3)]
  · intro i hi
    have := (abs_lt.mp (close i hi)).1
    have small : δ ≤ c := min_le_left .. 
    linarith [floor _ (tags n ω i hi)]
  · intro i hi
    linarith [floor _ (tags n ω i hi)]

/-- Subject-level version using the empirical fraction still at risk. -/
theorem empiricalVarianceAtObservedTimes {Ω T I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) (time : T → ℝ) (mt : Measurable time)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) (K : Set ℝ) (compact : IsCompact K)
    (s : ℕ → Ω → Finset I) (t w : ℕ → Ω → I → ℝ)
    (tags : ∀ n ω i, i ∈ s n ω → t n ω i ∈ K)
    (nonneg : ∀ n ω i, i ∈ s n ω → 0 ≤ w n ω i)
    (mass : ∀ n ω, ∑ i ∈ s n ω, w n ω i ≤ 1) (c : ℝ) (hc : 0 < c) :
    let atRisk := fun u z => if u ≤ time z then (1:ℝ) else 0
    let p := fun (n : ℕ) ω u => (∑ i ∈ range n, atRisk u (X i ω))/(n:ℝ)
    let q := fun u => ∫ ω, atRisk u (X 0 ω) ∂P
    (∀ u ∈ K, 2*c ≤ q u) →
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ s n ω, w n ω i/(p n ω (t n ω i))^2) -
      ∑ i ∈ s n ω, w n ω i/(q (t n ω i))^2) atTop (𝓝 0) := by
  intro atRisk p q floor
  apply varianceAtObservedTimes P p q c hc floor _ s t w tags nonneg mass
  filter_upwards [empiricalSignedRisk P X ind ident time (fun _ => 1) mt measurable_const
    (integrable_const 1) atom] with ω h
  exact h K compact

end EconometricsGuide.Survival
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology Classical
namespace EconometricsGuide.Survival

/-- Strong consistency of the scaled Nelson–Aalen variance over a compact
horizon, using the same subjects for observed failures and risk sets. -/
theorem observedNelsonAalenVariance {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) (time : T → ℝ) (mt : Measurable time)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) (K : Set ℝ) (compact : IsCompact K)
    (event : Set T) (me : MeasurableSet event) (c : ℝ) (hc : 0 < c) :
    let atRisk := fun u z => if u ≤ time z then (1:ℝ) else 0
    let p := fun (n : ℕ) ω u => (∑ i ∈ Finset.range n, atRisk u (X i ω))/(n:ℝ)
    let q := fun u => ∫ ω, atRisk u (X 0 ω) ∂P
    let A := event ∩ time ⁻¹' K
    (∀ u ∈ K, 2*c ≤ q u) →
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ (Finset.range n).filter (fun i => X i ω ∈ A),
      (1/(n:ℝ))/(p n ω (time (X i ω)))^2) atTop
      (𝓝 (∫ a, A.indicator (fun z => 1/(q (time z))^2) (X 0 a) ∂P)) := by
  classical
  intro atRisk p q A floor
  let s := fun n ω => (Finset.range n).filter (fun i => X i ω ∈ A)
  have mass n ω : (∑ _i ∈ s n ω, 1/(n:ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n, 1/(n:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
      _ ≤ _ := by by_cases h : n = 0 <;> simp [h]
  have gap := empiricalVarianceAtObservedTimes P X ind ident time mt atom K compact s
    (fun _ ω i => time (X i ω)) (fun n _ _ => 1/(n:ℝ))
    (fun _ _ _ hi => (mem_filter.mp hi).2.2) (by intros; positivity) mass c hc floor
  have cq : Continuous q := riskTailContinuous P (fun ω => time (X 0 ω)) (fun _ => 1)
    (mt.comp_aemeasurable (ident 0).aemeasurable_fst) (integrable_const _) atom
  let Z := A.indicator (fun z => 1/(q (time z))^2)
  have mz : Measurable Z := (measurable_const.div ((cq.measurable.comp mt).pow_const 2)).indicator
    (me.inter (mt compact.isClosed.measurableSet))
  have iz : Integrable (fun a => Z (X 0 a)) P := by
    apply (integrable_const (μ := P) (1/c^2)).mono' (mz.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
    filter_upwards with a
    change ‖Z (X 0 a)‖ ≤ 1/c^2
    by_cases h : X 0 a ∈ A
    · have hq : c ≤ q (time (X 0 a)) := by linarith [floor _ h.2]
      simp only [Z, indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/q (time (X 0 a))^2)]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hq 2)
    · simp [Z,h,sq_nonneg]
  have law := strong_law_ae_real (fun i a => Z (X i a)) iz
    (fun i j h => (ind i j h).comp mz mz) (fun i => (ident i).comp mz)
  filter_upwards [gap, law] with ω hg hl
  have eqn n : (∑ i ∈ s n ω, (1/(n:ℝ))/(q (time (X i ω)))^2) =
      (∑ i ∈ Finset.range n, Z (X i ω))/(n:ℝ) := by
    rw [sum_div]
    simp only [s, sum_filter, Z, indicator_apply]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  change Tendsto (fun n => (∑ i ∈ s n ω, (1/(n:ℝ))/(p n ω (time (X i ω)))^2) - ∑ i ∈ s n ω, (1/(n:ℝ))/(q (time (X i ω)))^2) atTop (𝓝 0) at hg
  simp_rw [eqn] at hg
  simpa only [sub_add_cancel, zero_add] using hg.add hl

end EconometricsGuide.Survival
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology Classical
namespace EconometricsGuide.Survival
/-- Strong consistency of the observed Nelson–Aalen cumulative hazard on a compact horizon. -/
theorem observedNelsonAalenHazard {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) (time : T → ℝ) (mt : Measurable time)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) (K : Set ℝ) (compact : IsCompact K)
    (event : Set T) (me : MeasurableSet event) (c : ℝ) (hc : 0 < c) :
    let atRisk := fun u z => if u ≤ time z then (1:ℝ) else 0
    let p := fun (n : ℕ) ω u => (∑ i ∈ Finset.range n, atRisk u (X i ω))/(n:ℝ)
    let q := fun u => ∫ ω, atRisk u (X 0 ω) ∂P
    let A := event ∩ time ⁻¹' K
    (∀ u ∈ K, 2*c ≤ q u) →
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ (Finset.range n).filter (fun i => X i ω ∈ A),
      (1/(n:ℝ))/(p n ω (time (X i ω)))) atTop
      (𝓝 (∫ a, A.indicator (fun z => 1/(q (time z))) (X 0 a) ∂P)) := by
  classical
  intro atRisk p q A floor
  let s := fun n ω => (Finset.range n).filter (fun i => X i ω ∈ A)
  have mass n ω : (∑ _i ∈ s n ω, 1/(n:ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n, 1/(n:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
      _ ≤ _ := by by_cases h : n = 0 <;> simp [h]
  have lawRisk := empiricalSignedRisk P X ind ident time (fun _ => 1) mt measurable_const
    (integrable_const 1) atom
  have gap : ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ s n ω, (1/(n:ℝ))/p n ω (time (X i ω))) -
      ∑ i ∈ s n ω, (1/(n:ℝ))/q (time (X i ω))) atTop (𝓝 0) := by
    filter_upwards [lawRisk] with ω h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let δ := min c (ε*c^2/2)
    have hd : 0 < δ := lt_min hc (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K compact) δ hd] with n hn
    rw [Real.dist_eq, sub_zero, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans_lt
    calc
      _ ≤ ∑ _i ∈ s n ω, (1/(n:ℝ))*(δ/c^2) := by
        apply sum_le_sum
        intro i hi
        let u := time (X i ω)
        have hu : u ∈ K := (mem_filter.mp hi).2.2
        have close : |p n ω u-q u| < δ := by simpa only [Real.dist_eq,abs_sub_comm] using hn u hu
        have hq : c ≤ q u := by linarith [floor u hu]
        have hp : c ≤ p n ω u := by linarith [(abs_lt.mp close).1, floor u hu, show δ ≤ c from min_le_left ..]
        have pp := hc.trans_le hp
        have qq := hc.trans_le hq
        change |(1/(n:ℝ))/p n ω u - (1/(n:ℝ))/q u| ≤ _
        rw [show (1/(n:ℝ))/p n ω u - (1/(n:ℝ))/q u =
          (1/(n:ℝ))*((q u-p n ω u)/(p n ω u*q u)) by by_cases hn0 : (n:ℝ) = 0 <;> field_simp [hn0, pp.ne', qq.ne'] <;> ring]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)), abs_div, abs_sub_comm (q u),
          abs_of_pos (mul_pos pp qq)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div₀ hd.le close.le (sq_pos_of_pos hc)
          (by simpa [sq] using mul_le_mul hp hq hc.le pp.le)
      _ = _ := (sum_mul ..).symm
      _ ≤ δ/c^2 := mul_le_of_le_one_left (by positivity) (mass n ω)
      _ < ε := (div_lt_iff₀ (sq_pos_of_pos hc)).2 (by linarith [show δ ≤ ε*c^2/2 from min_le_right .., mul_pos he (sq_pos_of_pos hc)])
  have cq : Continuous q := riskTailContinuous P (fun ω => time (X 0 ω)) (fun _ => 1)
    (mt.comp_aemeasurable (ident 0).aemeasurable_fst) (integrable_const _) atom
  let Z := A.indicator (fun z => 1/(q (time z)))
  have mz : Measurable Z := (measurable_const.div (cq.measurable.comp mt)).indicator
    (me.inter (mt compact.isClosed.measurableSet))
  have iz : Integrable (fun a => Z (X 0 a)) P := by
    apply (integrable_const (μ := P) (1/c)).mono' (mz.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
    filter_upwards with a
    change ‖Z (X 0 a)‖ ≤ 1/c
    by_cases h : X 0 a ∈ A
    · have hq : c ≤ q (time (X 0 a)) := by linarith [floor _ h.2]
      simp only [Z, indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/q (time (X 0 a)))]
      exact one_div_le_one_div_of_le hc hq
    · simp [Z,h,hc.le]
  have law := strong_law_ae_real (fun i a => Z (X i a)) iz
    (fun i j h => (ind i j h).comp mz mz) (fun i => (ident i).comp mz)
  filter_upwards [gap, law] with ω hg hl
  have eqn n : (∑ i ∈ s n ω, (1/(n:ℝ))/(q (time (X i ω)))) =
      (∑ i ∈ Finset.range n, Z (X i ω))/(n:ℝ) := by
    rw [sum_div]
    simp only [s, sum_filter, Z, indicator_apply]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  change Tendsto (fun n => (∑ i ∈ s n ω, (1/(n:ℝ))/(p n ω (time (X i ω)))) - ∑ i ∈ s n ω, (1/(n:ℝ))/(q (time (X i ω)))) atTop (𝓝 0) at hg
  simp_rw [eqn] at hg
  simpa only [sub_add_cancel, zero_add] using hg.add hl

end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- With bounded failure marks, the reciprocal-risk remainder is controlled by
the average squared risk error. Risk lower bounds are needed only at failures. -/
theorem hazardAverageRiskRemainder (n : ℕ) (mark p q : Fin n → ℝ)
    (c : ℝ) (hc : 0 < c) (hm : ∀ i, mark i ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i, mark i ≠ 0 → c ≤ p i) (hq : ∀ i, mark i ≠ 0 → c ≤ q i) :
    let R := (∑ i, (mark i / p i - mark i / q i + mark i*(p i-q i)/(q i)^2))/(n:ℝ)
    0 ≤ R ∧ R ≤ ((∑ i, (p i-q i)^2)/(n:ℝ))/c^3 := by
  intro R
  let d := fun i => mark i / p i - mark i / q i + mark i*(p i-q i)/(q i)^2
  have bounds i : 0 ≤ d i ∧ d i ≤ (p i-q i)^2/c^3 := by
    by_cases hz : mark i = 0
    · simp only [d,hz,zero_div,sub_zero,zero_mul,add_zero]
      exact ⟨le_rfl, by positivity⟩
    have pi := hc.trans_le (hp i hz)
    have qi := hc.trans_le (hq i hz)
    have eq : d i = mark i*((p i-q i)^2/(p i*(q i)^2)) := by
      dsimp [d]
      field_simp [pi.ne',qi.ne']
      ring
    rw [eq]
    constructor
    · exact mul_nonneg (hm i).1 (by positivity)
    · apply (mul_le_of_le_one_left (by positivity) (hm i).2).trans
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      rw [pow_succ, mul_comm (c^2)]
      exact mul_le_mul (hp i hz) (pow_le_pow_left₀ hc.le (hq i hz) 2) (sq_nonneg _) pi.le
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (bounds i).1) (Nat.cast_nonneg _)
  · calc
      R ≤ (∑ i, (p i-q i)^2/c^3)/(n:ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => (bounds i).2) (Nat.cast_nonneg _)
      _ = _ := by rw [← sum_div]; ring

/-- Linearizing the empirical risk denominator in Nelson–Aalen gives a
nonnegative remainder bounded by the squared uniform risk error / c³. -/
theorem hazardRiskLinearization {I : Type*} (s : Finset I) (w p q : I → ℝ)
    (c δ : ℝ) (hc : 0 < c) (hw : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i ≤ 1) (hp : ∀ i ∈ s, c ≤ p i) (hq : ∀ i ∈ s, c ≤ q i)
    (err : ∀ i ∈ s, |p i-q i| ≤ δ) :
    let R := (∑ i ∈ s, w i/p i) - (∑ i ∈ s, w i/q i) +
      ∑ i ∈ s, w i*(p i-q i)/(q i)^2
    0 ≤ R ∧ R ≤ δ^2/c^3 := by
  intro R
  have expansion : R = ∑ i ∈ s, w i*((p i-q i)^2/(p i*(q i)^2)) := by
    dsimp [R]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have pp := (hc.trans_le (hp i hi)).ne'
    have qq := (hc.trans_le (hq i hi)).ne'
    field_simp [pp,qq]
    ring
  rw [expansion]
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hw i hi)
      (div_nonneg (sq_nonneg _) (mul_nonneg (hc.trans_le (hp i hi)).le (sq_nonneg _)))
  calc
    _ ≤ ∑ i ∈ s, w i*(δ^2/c^3) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      apply div_le_div₀ (sq_nonneg _)
      · simpa using pow_le_pow_left₀ (abs_nonneg _) (err i hi) 2
      · positivity
      · rw [pow_succ, mul_comm (c^2)]
        exact mul_le_mul (hp i hi) (pow_le_pow_left₀ hc.le (hq i hi) 2)
          (sq_nonneg _) (hc.trans_le (hp i hi)).le
    _ = (∑ i ∈ s, w i)*(δ^2/c^3) := (sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (by positivity) mass

end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- The first-order hazard correction uses all ordered subject pairs,
including the diagonal. Subtracting a one-subject projection leaves the
centered pair average. For the population projection, the latter is the
second-order term in the von Mises expansion. -/
theorem hazardPairProjection (n : ℕ) (hn : 0 < n)
    (failure q a : Fin n → ℝ) (risk : Fin n → Fin n → ℝ) :
    let p := fun i => (∑ j, risk i j)/(n:ℝ)
    let kernel := fun i j => failure i * (risk i j - q i)/(q i)^2
    (∑ i, failure i * (p i-q i)/(q i)^2)/(n:ℝ) =
      (∑ j, a j)/(n:ℝ) + (∑ i, ∑ j, (kernel i j - a j))/(n:ℝ)^2 := by
  intro p kernel
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have row i : failure i * (p i-q i)/(q i)^2 = (∑ j, kernel i j)/(n:ℝ) := by
    simp only [kernel,p, ← sum_div, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    by_cases h : q i = 0
    · simp [h]
    · field_simp [nn,h]; ring_nf; simp
  simp_rw [row]
  simp only [← sum_div, sum_sub_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [nn]
  ring

end EconometricsGuide.Survival
open MeasureTheory
namespace EconometricsGuide.Survival

/-- Population projection of the hazard denominator correction. Here B(x)
is the failure mark divided by squared population risk and Y(x,y) records
whether subject y is at risk at subject x's exit. -/
theorem hazardKernelDegeneracy {T : Type*} [MeasurableSpace T]
    (P : Measure T) [IsProbabilityMeasure P] (B : T → ℝ) (Y : T → T → ℝ)
    (hY : ∀ x, Integrable (Y x) P) :
    let q := fun x => ∫ y, Y x y ∂P
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    Integrable (Function.uncurry H) (P.prod P) →
    (∫ y, a y ∂P) = 0 ∧
      (∀ᵐ x ∂P, (∫ y, H x y - a y ∂P) = 0) ∧
      (∀ᵐ y ∂P, (∫ x, H x y - a y ∂P) = 0) := by
  intro q H a hH
  have row x : (∫ y, H x y ∂P) = 0 := by
    dsimp only [H]
    rw [integral_const_mul, integral_sub (hY x) (integrable_const _)]
    simp [q]
  have centered : (∫ y, a y ∂P) = 0 := by
    change (∫ y, ∫ x, H x y ∂P ∂P) = 0
    rw [← integral_integral_swap hH]
    simp only [row, integral_zero]
  refine ⟨centered, ?_, ?_⟩
  · filter_upwards [hH.prod_right_ae] with x hx
    rw [integral_sub (f := H x) (g := a) hx hH.integral_prod_right, row, centered, sub_zero]
  · filter_upwards [hH.prod_left_ae] with y hy
    rw [integral_sub (f := fun x => H x y) (g := fun _ => a y) hy (integrable_const _)]
    simp [a]

end EconometricsGuide.Survival
open MeasureTheory Finset
namespace EconometricsGuide.Survival

/-- If unequal unordered pairs have zero cross moment, each ordered pair
has at most two nonzero contributions to the second moment of the sum.
Use zero on the diagonal when applying this to the off-diagonal kernel. -/
theorem pairAverageSecondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (hn : 0 < n) (H : Fin n × Fin n → Ω → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (lp : ∀ a, MemLp (H a) 2 P)
    (bound : ∀ a b, (∫ ω, H a ω * H b ω ∂P) ≤ C)
    (orth : ∀ a b, b ≠ a → b ≠ a.swap → (∫ ω, H a ω * H b ω ∂P) = 0) :
    (∫ ω, ((∑ a, H a ω)/(n:ℝ)^2)^2 ∂P) ≤ 2*C/(n:ℝ)^2 := by
  classical
  let M := fun a b => ∫ ω, H a ω * H b ω ∂P
  have row a : (∑ b, M a b) ≤ 2*C := by
    calc
      _ ≤ ∑ b, ((if b=a then C else 0)+(if b=a.swap then C else 0)) := by
        apply sum_le_sum
        intro b _
        have hb := bound a b
        change M a b ≤ _
        change M a b ≤ C at hb
        by_cases h : b=a
        · rw [if_pos h]
          split_ifs <;> linarith
        · rw [if_neg h,zero_add]
          by_cases k : b=a.swap
          · rwa [if_pos k]
          · rw [if_neg k]; exact (orth a b h k).le
      _ = _ := by simp [sum_add_distrib]; ring
  have expand ω : (∑ a, H a ω)^2 = ∑ a, ∑ b, H a ω*H b ω := by
    rw [pow_two,sum_mul]; simp_rw [mul_sum]
  simp only [div_pow,expand,integral_div]
  rw [integral_finset_sum (f := fun a ω => ∑ b, H a ω * H b ω) _ (fun a _ =>
    integrable_finset_sum _ fun b _ => (lp a).integrable_mul (lp b)),
    ]
  have inner a := integral_finset_sum (μ := P) (f := fun b ω => H a ω * H b ω) univ (fun b _ => (lp a).integrable_mul (lp b))
  simp_rw [inner]
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ _a : Fin n × Fin n, 2*C := sum_le_sum fun a _ => row a
    _ = _ := by simp; field_simp; ring

/-- With a bounded diagonal kernel, same-subject pairs contribute at most
C/n to the full ordered-pair average. -/
theorem pairDiagonalBound (n : ℕ) (hn : 0 < n) (D : Fin n → ℝ) (C : ℝ)
    (bound : ∀ i, |D i| ≤ C) : |(∑ i, D i)/(n:ℝ)^2| ≤ C/n := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), div_le_iff₀ (sq_pos_of_pos nn)]
  calc
    _ ≤ ∑ i, |D i| := abs_sum_le_sum_abs .. 
    _ ≤ ∑ _i : Fin n, C := sum_le_sum fun i _ => bound i
    _ = _ := by simp; field_simp; ring

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Survival

/-- Two pair terms with one common subject are orthogonal when one
kernel averages to zero over its unshared subject. Reversing either
kernel covers shared indices in different argument positions. -/
theorem sharedSubjectPairMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (i j k : ℕ) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (H G : T × T → ℝ) (mh : Measurable H) (mg : Measurable G)
    (center : ∀ᵐ x ∂P.map (X i), (∫ y, H (x,y) ∂P.map (X j)) = 0)
    (hi : Integrable (fun z : T × (T × T) => H (z.1,z.2.1)*G (z.1,z.2.2))
      ((P.map (X i)).prod ((P.map (X j)).prod (P.map (X k))))) :
    (∫ ω, H (X i ω,X j ω)*G (X i ω,X k ω) ∂P) = 0 := by
  let Y := fun ω => (X j ω, X k ω)
  have my : Measurable Y := (mx j).prodMk (mx k)
  have pair := (indepFun_iff_map_prod_eq_prod_map_map (mx j).aemeasurable
    (mx k).aemeasurable).1 (ind.indepFun jk)
  have triple := (indepFun_iff_map_prod_eq_prod_map_map (mx i).aemeasurable
    my.aemeasurable).1 (ind.indepFun_prodMk mx j k i ji ki).symm
  let f := fun z : T × (T × T) => H (z.1,z.2.1)*G (z.1,z.2.2)
  have mf : Measurable f := by dsimp [f]; fun_prop
  change (∫ ω, f (X i ω,Y ω) ∂P) = 0
  rw [← integral_map ((mx i).prodMk my).aemeasurable mf.aestronglyMeasurable, triple]
  change (∫ z, f z ∂(P.map (X i)).prod (P.map (fun ω => (X j ω,X k ω)))) = 0
  rw [pair, integral_prod f hi]
  apply integral_eq_zero_of_ae
  filter_upwards [center] with x hx
  change (∫ z, H (x,z.1)*G (x,z.2) ∂(P.map (X j)).prod (P.map (X k))) = 0
  rw [integral_prod_mul (fun y => H (x,y)) (fun y => G (x,y)), hx, zero_mul]

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Survival

/-- When two ordered subject pairs share no index, centering one kernel
over its second argument suffices for the cross moment to vanish. -/
theorem disjointSubjectPairMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (i j k l : ℕ) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (H G : T × T → ℝ) (mh : Measurable H) (mg : Measurable G)
    (hi : Integrable H ((P.map (X i)).prod (P.map (X j))))
    (center : ∀ᵐ x ∂P.map (X i), (∫ y, H (x,y) ∂P.map (X j)) = 0) :
    (∫ ω, H (X i ω,X j ω)*G (X k ω,X l ω) ∂P) = 0 := by
  have pair := (indepFun_iff_map_prod_eq_prod_map_map (mx i).aemeasurable
    (mx j).aemeasurable).1 (ind.indepFun ij)
  have zero : (∫ ω, H (X i ω,X j ω) ∂P) = 0 := by
    rw [← integral_map ((mx i).prodMk (mx j)).aemeasurable mh.aestronglyMeasurable,
      pair,integral_prod H hi]
    exact integral_eq_zero_of_ae center
  have h := (ind.indepFun_prodMk_prodMk mx i j k l ik il jk jl).comp mh mg
  have split := h.integral_mul ((mh.comp ((mx i).prodMk (mx j))).aestronglyMeasurable)
    ((mg.comp ((mx k).prodMk (mx l))).aestronglyMeasurable)
  simpa [Function.comp_def, zero] using split

end EconometricsGuide.Survival
open MeasureTheory Set
open scoped Classical
namespace EconometricsGuide.Survival

/-- For observed failures on the study horizon the centered hazard kernel
is bounded, including on the diagonal, and has zero projections in both
arguments under the subject law. -/
theorem observedHazardKernel {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (time : T → ℝ) (mt : Measurable time)
    (A : Set T) (ma : MeasurableSet A) (c : ℝ) (hc : 0 < c) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂P
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    (∀ x ∈ A, c ≤ q x) →
    (∀ x y, |H x y - a y| ≤ 2/c^2) ∧ (∫ y, a y ∂P) = 0 ∧
      (∀ᵐ x ∂P, (∫ y, H x y - a y ∂P) = 0) ∧
      (∀ᵐ y ∂P, (∫ x, H x y - a y ∂P) = 0) := by
  intro Y q B H a floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have iy x : Integrable (Y x) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono' ((my.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards with y
    simp [Y]; split_ifs <;> norm_num
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have qb x : 0 ≤ q x ∧ q x ≤ 1 := by
    constructor
    · apply integral_nonneg; intro y; simp only [Y]; split_ifs <;> norm_num
    · simpa using integral_mono (iy x) (integrable_const (μ := P) (1:ℝ))
        (fun y => show Y x y ≤ 1 by simp only [Y]; split_ifs <;> norm_num)
  have cap x y : |H x y| ≤ 1/c^2 := by
    change |B x * (Y x y - q x)| ≤ _
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) _).trans
    · by_cases hx : x ∈ A
      · simp only [B,indicator_of_mem hx,abs_of_nonneg (by positivity : 0 ≤ 1/(q x)^2)]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (floor x hx) 2)
      · simp [B,hx,sq_nonneg]
    · apply abs_le.mpr
      have := qb x
      dsimp only [Y]; split_ifs <;> constructor <;> linarith [this.1,this.2]
  have ih : Integrable (Function.uncurry H) (P.prod P) := by
    apply (integrable_const (μ := P.prod P) (1/c^2)).mono' mh.aestronglyMeasurable
    exact .of_forall fun z => cap z.1 z.2
  refine ⟨?_, hazardKernelDegeneracy P B Y iy ih⟩
  intro x y
  have bound := norm_integral_le_of_norm_le_const (μ := P) (C := 1/c^2) (f := fun x => H x y)
    (.of_forall fun x => cap x y)
  calc
    _ ≤ |H x y| + |a y| := abs_sub _ _
    _ ≤ 1/c^2 + 1/c^2 := add_le_add (cap x y) (by simpa [a, Real.norm_eq_abs] using bound)
    _ = _ := by ring

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Survival

/-- All overlap patterns for two distinct unordered off-diagonal subject
pairs. No symmetry of the kernel is required. -/
theorem distinctPairMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (B : ℝ) (bound : ∀ z, |H z| ≤ B)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0)
    (col : ∀ᵐ x ∂μ, (∫ y, H (y,x) ∂μ) = 0)
    (i j k l : ℕ) (ij : i ≠ j) (kl : k ≠ l)
    (distinct : (i,j) ≠ (k,l)) (rev : (i,j) ≠ (l,k)) :
    (∫ ω, H (X i ω,X j ω)*H (X k ω,X l ω) ∂P) = 0 := by
  let S := H ∘ Prod.swap
  have ms : Measurable S := mh.comp measurable_swap
  have bs (z : T × T) : |S z| ≤ B := bound z.swap
  have shared (a b d : ℕ) (ba : b ≠ a) (da : d ≠ a) (bd : b ≠ d)
      (U V : T × T → ℝ) (mu : Measurable U) (mv : Measurable V)
      (bu : ∀ z, |U z| ≤ B) (bv : ∀ z, |V z| ≤ B)
      (zero : ∀ᵐ x ∂μ, (∫ y, U (x,y) ∂μ) = 0) :=
    sharedSubjectPairMoment P X mx ind a b d ba da bd U V mu mv (by simpa [law] using zero)
      (by simp only [law]
          apply (integrable_const (μ := μ.prod (μ.prod μ)) (B*B)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
          exact .of_forall fun z => by
            change |U (z.1,z.2.1)*V (z.1,z.2.2)| ≤ B*B
            rw [abs_mul]
            exact mul_le_mul (bu _) (bv _) (abs_nonneg _) ((abs_nonneg _).trans (bu (z.1,z.2.1))))
  by_cases ik : i=k
  · subst k
    exact shared i j l ij.symm kl.symm (by rintro rfl; exact distinct rfl) H H mh mh bound bound row
  by_cases il : i=l
  · subst l
    exact shared i j k ij.symm kl (by rintro rfl; exact rev rfl) H S mh ms bound bs row
  by_cases jk : j=k
  · subst k
    exact shared j i l ij kl.symm il S H ms mh bs bound col
  by_cases jl : j=l
  · subst l
    exact shared j i k ij kl ik S S ms ms bs bs col
  apply disjointSubjectPairMoment P X mx ind i j k l ij ik il jk jl H H mh mh
  · simp only [law]
    exact (integrable_const (μ := μ.prod μ) B).mono' mh.aestronglyMeasurable (.of_forall bound)
  · simpa [law] using row

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.Survival

/-- Finite-sample second moment of the off-diagonal remainder under iid
sampling. Both argumentwise centering conditions are under the subject law. -/
theorem iidPairRemainderBound {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (B : ℝ) (hb : 0 ≤ B) (cap : ∀ z, |H z| ≤ B)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (col : ∀ᵐ y ∂μ, (∫ x, H (x,y) ∂μ) = 0)
    (n : ℕ) (hn : 0 < n) :
    let F := fun (a : Fin n × Fin n) ω => if a.1 = a.2 then 0 else H (X a.1 ω,X a.2 ω)
    (∫ ω, ((∑ a, F a ω)/(n:ℝ)^2)^2 ∂P) ≤ 2*B^2/(n:ℝ)^2 := by
  intro F
  have bound a ω : |F a ω| ≤ B := by dsimp [F]; split_ifs <;> simp_all
  have lp a : MemLp (F a) 2 P := by
    apply MemLp.of_bound _ B (.of_forall (bound a))
    dsimp [F]; split_ifs <;> exact Measurable.aestronglyMeasurable (by fun_prop)
  apply pairAverageSecondMoment P n hn F (B^2) (sq_nonneg _) lp
  · intro a b
    calc
      _ ≤ ∫ _ : Ω, B^2 ∂P := by
        apply integral_mono ((lp a).integrable_mul (lp b)) (integrable_const _)
        intro ω
        change F a ω * F b ω ≤ B^2
        exact (le_abs_self _).trans (by rw [abs_mul,pow_two]; exact mul_le_mul (bound a ω) (bound b ω) (abs_nonneg _) hb)
      _ = _ := by simp
  · rintro ⟨i,j⟩ ⟨k,l⟩ h1 h2
    by_cases ij : i=j
    · simp [F,ij]
    by_cases kl : k=l
    · simp [F,kl]
    simp only [F, if_neg ij, if_neg kl]
    apply distinctPairMoment P X mx ind μ law H mh B cap row col
    · exact fun h => ij (Fin.ext h)
    · exact fun h => kl (Fin.ext h)
    · intro h
      apply h1
      exact Prod.ext (Fin.ext (congrArg Prod.fst h).symm) (Fin.ext (congrArg Prod.snd h).symm)
    · intro h
      apply h2
      exact Prod.ext (Fin.ext (congrArg Prod.snd h).symm) (Fin.ext (congrArg Prod.fst h).symm)

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical
namespace EconometricsGuide.Survival

/-- Second moment of the off-diagonal Nelson–Aalen projection remainder,
with the failure mark and the at-risk comparison taken from observed data. -/
theorem observedHazardPairRate {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂μ
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂μ
    let F := fun (ij : Fin n × Fin n) ω => if ij.1 = ij.2 then 0 else
      H (X ij.1 ω) (X ij.2 ω) - a (X ij.2 ω)
    (∀ x ∈ A, c ≤ q x) →
    (∫ ω, ((∑ ij, F ij ω)/(n:ℝ)^2)^2 ∂P) ≤ 8/(c^4*(n:ℝ)^2) := by
  intro Y q B H a F floor
  have h := observedHazardKernel μ time mt A ma c hc floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have mproj : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  apply (iidPairRemainderBound P X mx ind μ law (fun z => H z.1 z.2 - a z.2)
    (mh.sub (mproj.comp measurable_snd)) (2/c^2) (by positivity) (fun z => h.1 z.1 z.2)
    h.2.2.1 h.2.2.2 n hn).trans
  exact le_of_eq (by ring)

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.Survival

/-- At a given subject's exit time, the risk errors from the other subjects
are uncorrelated after averaging over that subject. Normalization is by the
full sample size, even though the subject's own term is omitted. -/
theorem leaveOneRiskSecondMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (cap : ∀ z, |H z| ≤ 1)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (n : ℕ) (hn : 0 < n) (i : Fin n) :
    let Z := fun (j : Fin n) ω => if j=i then 0 else H (X i ω,X j ω)
    (∫ ω, ((∑ j, Z j ω)/(n:ℝ))^2 ∂P) ≤ 1/n := by
  intro Z
  have bound j ω : |Z j ω| ≤ 1 := by dsimp [Z]; split_ifs <;> simp_all
  have lp j : MemLp (Z j) 2 P := by
    apply MemLp.of_bound _ 1 (.of_forall (bound j))
    dsimp [Z]; split_ifs <;> exact Measurable.aestronglyMeasurable (by fun_prop)
  have cross j k : (∫ ω, Z j ω*Z k ω ∂P) ≤ if j=k then 1 else 0 := by
    by_cases eq : j=k
    · subst k
      simp only [if_pos rfl]
      apply (integral_mono ((lp j).integrable_mul (lp j)) (integrable_const (μ := P) (1:ℝ)) _).trans_eq (by simp)
      intro ω
      change Z j ω*Z j ω ≤ 1
      simpa [← sq_abs, sq] using mul_le_mul (bound j ω) (bound j ω) (abs_nonneg _) zero_le_one
    rw [if_neg eq]
    by_cases ji : j=i
    · simp [Z,ji]
    by_cases ki : k=i
    · simp [Z,ki]
    simp only [Z,if_neg ji,if_neg ki]
    apply le_of_eq
    apply sharedSubjectPairMoment P X mx ind i j k (fun h => ji (Fin.ext h))
      (fun h => ki (Fin.ext h)) (fun h => eq (Fin.ext h)) H H mh mh
    · simpa [law] using row
    · simp only [law]
      apply (integrable_const (μ := μ.prod (μ.prod μ)) (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      exact .of_forall fun z => by
        change |H (z.1,z.2.1)*H (z.1,z.2.2)| ≤ 1
        rw [abs_mul]; exact mul_le_one₀ (cap _) (abs_nonneg _) (cap _)
  have expand ω : (∑ j, Z j ω)^2 = ∑ j, ∑ k, Z j ω*Z k ω := by
    rw [pow_two,sum_mul]; simp_rw [mul_sum]
  simp only [div_pow,expand,integral_div]
  rw [integral_finset_sum (f := fun j ω => ∑ k, Z j ω*Z k ω) _ (fun j _ =>
    integrable_finset_sum _ fun k _ => (lp j).integrable_mul (lp k))]
  have inner j := integral_finset_sum (μ := P) (f := fun k ω => Z j ω*Z k ω) univ
    (fun k _ => (lp j).integrable_mul (lp k))
  simp_rw [inner]
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (sq_pos_of_pos pos)).2
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, (if j=k then (1:ℝ) else 0) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => cross j k
    _ = _ := by simp; field_simp; ring

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.Survival

/-- Restoring the subject's own contribution in the empirical risk row
retains the inverse-sample-size mean-square rate. -/
theorem fullRiskSecondMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (cap : ∀ z, |H z| ≤ 1)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (∫ ω, ((∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ))^2 ∂P) ≤ 2/n + 2/(n:ℝ)^2 := by
  let Z := fun (j : Fin n) ω => if j=i then 0 else H (X i ω,X j ω)
  let S := fun ω => (∑ j, Z j ω)/(n:ℝ)
  have lp j : MemLp (Z j) 2 P := by
    have bound ω : |Z j ω| ≤ 1 := by dsimp [Z]; split_ifs <;> simp_all
    apply MemLp.of_bound _ 1 (.of_forall bound)
    dsimp [Z]; split_ifs <;> exact Measurable.aestronglyMeasurable (by fun_prop)
  have ls : MemLp S 2 P := by
    simpa [S,div_eq_mul_inv,mul_comm] using (memLp_finset_sum univ fun j _ => lp j).const_mul (n:ℝ)⁻¹
  have hs := (memLp_two_iff_integrable_sq ls.aestronglyMeasurable).1 ls
  have total (ω : Ω) : (∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ) =
      S ω + H (X i ω,X i ω)/(n:ℝ) := by
    have split (j : Fin n) : H (X i ω,X j ω) = Z j ω + (if j=i then H (X i ω,X i ω) else 0) := by
      by_cases h : j=i <;> simp [Z,h]
    rw [sum_congr rfl (fun j _ => split j)]
    simp [S,sum_add_distrib,add_div]
  have ld : MemLp (fun ω => H (X i ω,X i ω)/(n:ℝ)) 2 P := by
    have h : MemLp (fun ω => H (X i ω,X i ω)) 2 P :=
      MemLp.of_bound (mh.comp ((mx _).prodMk (mx _))).aestronglyMeasurable 1 (.of_forall fun _ => cap _)
    simpa [div_eq_mul_inv,mul_comm] using h.const_mul (n:ℝ)⁻¹
  simp_rw [total]
  calc
    _ ≤ ∫ ω, 2*(S ω)^2 + 2/(n:ℝ)^2 ∂P := by
      apply integral_mono ((memLp_two_iff_integrable_sq (ls.add ld).aestronglyMeasurable).1 (ls.add ld))
        ((hs.const_mul 2).add (integrable_const _))
      intro ω
      change (S ω + H (X i ω,X i ω)/(n:ℝ))^2 ≤ _
      have bd : (H (X i ω,X i ω)/(n:ℝ))^2 ≤ 1/(n:ℝ)^2 := by
        rw [div_pow]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        simpa using pow_le_pow_left₀ (abs_nonneg _) (cap (X i ω,X i ω)) 2
      change (S ω + H (X i ω,X i ω)/(n:ℝ))^2 ≤ 2*(S ω)^2 + 2/(n:ℝ)^2
      have alg (s d : ℝ) : (s+d)^2 ≤ 2*s^2+2*d^2 := by nlinarith [sq_nonneg (s-d)]
      exact (alg _ _).trans (add_le_add_left (by simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 2)) _)
    _ ≤ _ := by
      rw [integral_add (f := fun ω => 2*(S ω)^2) (hs.const_mul 2) (integrable_const _),integral_const_mul]
      simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      have h : (∫ ω, (S ω)^2 ∂P) ≤ 1/n := leaveOneRiskSecondMoment P X mx ind μ law H mh cap row n hn i
      exact add_le_add_right (by simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) _
/-- Expected average squared error over all sampled risk-set rows. -/
theorem averageRiskSecondMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (cap : ∀ z, |H z| ≤ 1)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (n : ℕ) (hn : 0 < n) :
    (∫ ω, (∑ i : Fin n, ((∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ))^2)/(n:ℝ) ∂P)
      ≤ 2/n + 2/(n:ℝ)^2 := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have integ (i : Fin n) : Integrable
      (fun ω => ((∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ))^2) P := by
    have term (j : Fin n) : MemLp (fun ω => H (X i ω,X j ω)) 2 P :=
      MemLp.of_bound (mh.comp ((mx _).prodMk (mx _))).aestronglyMeasurable 1
        (.of_forall fun _ => cap _)
    have lp := (memLp_finset_sum univ fun j _ => term j).const_mul (n:ℝ)⁻¹
    simpa [div_eq_mul_inv,mul_comm] using
      (memLp_two_iff_integrable_sq lp.aestronglyMeasurable).1 lp
  rw [integral_div, integral_finset_sum _ (fun i _ => integ i), div_le_iff₀ pos]
  calc
    _ ≤ ∑ _i : Fin n, (2/(n:ℝ) + 2/(n:ℝ)^2) :=
      sum_le_sum fun i _ => fullRiskSecondMoment P X mx ind μ law H mh cap row n hn i
    _ = _ := by simp [mul_comm, mul_add]

/-- Mean square error of the empirical risk fraction evaluated at the sample's
own follow-up times, including each subject in their own risk set. -/
theorem observedRiskMeanSquare {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (time : T → ℝ) (mt : Measurable time) (n : ℕ) (hn : 0 < n) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂μ
    let p := fun (i : Fin n) ω => (∑ j : Fin n, Y (X i ω) (X j ω))/(n:ℝ)
    (∫ ω, (∑ i : Fin n, (p i ω - q (X i ω))^2)/(n:ℝ) ∂P) ≤ 2/n + 2/(n:ℝ)^2 := by
  intro Y q p
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have iy x : Integrable (Y x) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' ((my.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards with y
    simp [Y]; split_ifs <;> norm_num
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have qb x : 0 ≤ q x ∧ q x ≤ 1 := by
    constructor
    · apply integral_nonneg; intro y; simp only [Y]; split_ifs <;> norm_num
    · simpa using integral_mono (iy x) (integrable_const (μ := μ) (1:ℝ))
        (fun y => show Y x y ≤ 1 by simp only [Y]; split_ifs <;> norm_num)
  let H := fun z : T × T => Y z.1 z.2 - q z.1
  have mh : Measurable H := my.sub (mq.comp measurable_fst)
  have cap z : |H z| ≤ 1 := by
    obtain ⟨lo,hi⟩ := qb z.1
    apply abs_le.mpr
    dsimp [H,Y]; split_ifs <;> constructor <;> linarith
  have row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0 := by
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [H]
    rw [integral_sub (iy x) (integrable_const _)]
    simp [q]
  have center (i : Fin n) ω :
      (∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ) = p i ω - q (X i ω) := by
    simp [H,p,sum_sub_distrib,sub_div, Nat.ne_of_gt hn]
  simpa only [center] using averageRiskSecondMoment P X mx ind μ law H mh cap row n hn

/-- Markov bound for the root-n reciprocal-risk remainder on the event that
both denominators exceed the risk floor at every marked failure. -/
theorem hazardRemainderTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (p q m : Fin n → Ω → ℝ)
    (hm : ∀ i ω, m i ω ∈ Set.Icc (0:ℝ) 1) (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    let G := {ω | ∀ i, m i ω ≠ 0 → c ≤ p i ω ∧ c ≤ q i ω}
    let D := fun ω => (∑ i, (p i ω-q i ω)^2)/(n:ℝ)
    let R := fun ω => (∑ i, (m i ω/p i ω - m i ω/q i ω +
      m i ω*(p i ω-q i ω)/(q i ω)^2))/(n:ℝ)
    Integrable D P → (∫ ω, D ω ∂P) ≤ 2/n + 2/(n:ℝ)^2 →
    P.real (G ∩ {ω | ε ≤ Real.sqrt n * |R ω|}) ≤
      (2/n + 2/(n:ℝ)^2)/(ε*c^3/Real.sqrt n) := by
  intro G D R integ rate
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have threshold : 0 < ε*c^3/Real.sqrt n := by positivity
  have sub : G ∩ {ω | ε ≤ Real.sqrt n * |R ω|} ⊆ {ω | ε*c^3/Real.sqrt n ≤ D ω} := by
    rintro ω ⟨good,large⟩
    obtain ⟨lo,hi⟩ := hazardAverageRiskRemainder n (fun i => m i ω) (fun i => p i ω)
      (fun i => q i ω) c hc (fun i => hm i ω) (fun i h => (good i h).1)
      (fun i h => (good i h).2)
    change 0 ≤ R ω at lo
    change R ω ≤ D ω/c^3 at hi
    change ε ≤ Real.sqrt n * |R ω| at large
    rw [abs_of_nonneg lo] at large
    apply (div_le_iff₀ sn).2
    have h := mul_le_mul_of_nonneg_right large (pow_nonneg hc.le 3)
    calc
      _ ≤ _ := h
      _ = Real.sqrt n * (R ω*c^3) := by ring
      _ ≤ _ := by rw [mul_comm (D ω)]; exact mul_le_mul_of_nonneg_left
                    ((le_div_iff₀ (pow_pos hc 3)).1 hi) sn.le
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (le_div_iff₀ threshold).2
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (μ := P) (f := D)
    (.of_forall fun ω => div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n))
    integ _).trans rate

/-- Positive survival at the horizon gives a simultaneous eventual lower
bound at all earlier times, including in the presence of ties. -/
theorem horizonRiskFloor {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time : T → ℝ) (mt : Measurable time) (τ c : ℝ) :
    let Y := fun t z => if t ≤ time z then (1:ℝ) else 0
    let q := fun t => ∫ ω, Y t (X 0 ω) ∂P
    let p := fun (n : ℕ) ω t => (∑ i ∈ range n, Y t (X i ω))/(n:ℝ)
    c < q τ → ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ∀ t ≤ τ, c ≤ p n ω t ∧ c ≤ q t := by
  intro Y q p floor
  have my t : Measurable (Y t) := measurable_const.piecewise
    (measurableSet_le measurable_const mt) measurable_const
  have integ t : Integrable (fun ω => Y t (X 0 ω)) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono'
      ((my t).comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
    filter_upwards with ω
    simp only [Function.comp_apply,Y]; split_ifs <;> norm_num
  have monoY t (ht : t ≤ τ) z : Y τ z ≤ Y t z := by
    simp only [Y]; split_ifs <;> (try norm_num) <;> linarith
  have law := strong_law_ae_real (fun i ω => Y τ (X i ω)) (integ τ)
    (fun i j h => (ind i j h).comp (my τ) (my τ)) (fun i => (ident i).comp (my τ))
  filter_upwards [law] with ω h
  filter_upwards [h.eventually (lt_mem_nhds floor)] with n hn
  intro t ht
  exact ⟨le_trans (le_of_lt hn) (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => monoY t ht (X i ω)) (Nat.cast_nonneg n)),
    floor.le.trans (integral_mono (integ τ) (integ t) fun a => monoY t ht (X 0 a))⟩

open Filter Set
open scoped Topology

/-- Removing the eventual risk floor from the root-n tail estimate. -/
theorem hazardRemainderInProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℕ → Set Ω) (R : ℕ → Ω → ℝ)
    (mg : ∀ n, MeasurableSet (G n)) (floor : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ G n)
    (c : ℝ) (hc : 0 < c)
    (tail : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      P.real (G n ∩ {ω | ε ≤ Real.sqrt n * |R n ω|}) ≤
      (2/n + 2/(n:ℝ)^2)/(ε*c^3/Real.sqrt n)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * R n ω) atTop (fun _ => 0) := by
  let bad := fun n => (G n)ᶜ.indicator (fun _ => (1:ℝ))
  have lim : Tendsto (fun n => ∫ ω, bad n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (measurable_const.indicator (mg n).compl).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact .of_forall fun ω => by by_cases h : ω ∈ G n <;> simp [bad,h]
    · filter_upwards [floor] with ω h
      apply tendsto_const_nhds.congr'
      filter_upwards [h] with n hn
      simp [bad,hn]
  have badlim : Tendsto (fun n => P.real (G n)ᶜ) atTop (𝓝 0) := by
    simpa [bad,integral_indicator (mg _).compl] using lim
  intro ε he
  let A := fun n : ℕ => {ω | ε ≤ Real.sqrt n * |R n ω|}
  have invlim := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have rootlim := Real.continuous_sqrt.continuousAt.tendsto.comp invlim
  have rate : Tendsto (fun n : ℕ => (2/n + 2/(n:ℝ)^2)/(ε*c^3/Real.sqrt n)) atTop (𝓝 0) := by
    have h := ((rootlim.const_mul 2).mul (tendsto_const_nhds.add invlim :
      Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 (1+0)))).div_const (ε*c^3)
    have lim0 : Tendsto (fun n : ℕ => 2*(Real.sqrt (1/(n:ℝ)))*(1+1/(n:ℝ))/(ε*c^3)) atTop (𝓝 0) := by simpa using h
    apply lim0.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
    field_simp [pos.ne',he.ne',hc.ne',(Real.sqrt_pos.2 pos).ne']
    ring_nf
    simp [Real.sq_sqrt pos.le] <;> ring
  have realLim : Tendsto (fun n => P.real (A n)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (by simpa using badlim.add rate)
    filter_upwards [tail ε he] with n hn
    calc
      _ ≤ P.real ((G n)ᶜ ∪ (G n ∩ A n)) := measureReal_mono (by
        intro ω ha; by_cases hg : ω ∈ G n
        · exact Or.inr ⟨hg,ha⟩
        · exact Or.inl hg)
      _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add_left hn _)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp realLim
  simpa [A,Function.comp_def,Real.dist_eq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    measureReal_def,ENNReal.ofReal_toReal,measure_ne_top] using h
end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.Survival

/-- Root-n negligibility of the nonlinear denominator correction in the
observed Nelson–Aalen estimator through a fixed horizon. -/
theorem observedHazardRemainder {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (τ c : ℝ)
    (horizon : ∀ z ∈ A, time z ≤ τ) (hc : 0 < c) :
    let Y := fun t z => if t ≤ time z then (1:ℝ) else 0
    let q := fun t => ∫ z, Y t z ∂μ
    let p := fun n ω t => (∑ j : Fin n, Y t (X j ω))/(n:ℝ)
    let m := A.indicator (fun _ => (1:ℝ))
    c < q τ → TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      ((∑ i : Fin n, let z := X i ω
                      let u := p n ω (time z)
                      let v := q (time z)
                      m z/u - m z/v + m z*(u-v)/v^2)/(n:ℝ))) atTop (fun _ => 0) := by
  classical
  intro Y q p m floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le measurable_fst (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have myt t : Measurable (Y t) := my.comp (measurable_const.prodMk measurable_id)
  have eq t : (∫ ω, Y t (X 0 ω) ∂P) = q t := by
    rw [← integral_map (mx 0).aemeasurable (myt t).aestronglyMeasurable,law]
  have ident i : IdentDistrib (X i) (X 0) P P :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩
  have strong := horizonRiskFloor P X (fun i j h => ind.indepFun h) ident time mt τ c
    (by change c < ∫ ω, Y τ (X 0 ω) ∂P; rwa [eq])
  let G := fun n => {ω | c ≤ p n ω τ}
  have mg n : MeasurableSet (G n) := by
    apply measurableSet_le measurable_const
    exact (Finset.measurable_sum _ fun (j : Fin n) _ => (myt τ).comp (mx j)).div_const _
  have good : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ G n := by
    filter_upwards [strong] with ω h
    filter_upwards [h] with n hn
    change c ≤ (∑ j : Fin n, (fun k : ℕ => Y τ (X k ω)) j)/(n:ℝ)
    rw [Fin.sum_univ_eq_sum_range (fun k => Y τ (X k ω)) n]; exact (hn τ le_rfl).1
  apply hazardRemainderInProbability P G _ mg good c hc
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with n hn
  let u := fun (i : Fin n) ω => p n ω (time (X i ω))
  let v := fun (i : Fin n) ω => q (time (X i ω))
  let w := fun (i : Fin n) ω => m (X i ω)
  have lpY (f : Ω → ℝ) (g : Ω → T) (mf : Measurable f) (mg' : Measurable g) :
      MemLp (fun ω => Y (f ω) (g ω)) 2 P := by
    apply MemLp.of_bound (my.comp (mf.prodMk mg')).aestronglyMeasurable 1
    exact .of_forall fun ω => by dsimp [Y]; split_ifs <;> norm_num
  have lpU i : MemLp (u i) 2 P := by
    have h := (memLp_finset_sum univ fun (j : Fin n) _ =>
      lpY _ _ (mt.comp (mx i)) (mx j)).const_mul (n:ℝ)⁻¹
    simpa [u,p,div_eq_mul_inv,mul_comm] using h
  have cap t : ‖q t‖ ≤ 1 := by
    simpa [q] using norm_integral_le_of_norm_le_const (μ := μ) (f := Y t) (C := 1)
        (.of_forall fun z => by change ‖Y t z‖ ≤ 1; dsimp [Y]; split_ifs <;> norm_num)
  have lpV i : MemLp (v i) 2 P := MemLp.of_bound
    ((mq.comp (mt.comp (mx i))).aestronglyMeasurable) 1 (.of_forall fun _ => cap _)
  have rate := observedRiskMeanSquare P X mx ind μ law time mt n hn
  have tail := hazardRemainderTail P n hn u v w
    (fun i ω => by by_cases h : X i ω ∈ A <;> simp [w,m,h]) c ε hc he
    ((integrable_finset_sum _ fun i _ => ((lpU i).sub (lpV i)).integrable_sq).div_const _) rate
  apply (measureReal_mono _ (measure_ne_top _ _)).trans tail
  rintro ω ⟨hg,large⟩
  refine ⟨?_,large⟩
  intro i marked
  have ha : X i ω ∈ A := by by_contra h; simp [w,m,h] at marked
  have mono z : Y τ z ≤ Y (time (X i ω)) z := by
    have := horizon _ ha
    dsimp [Y]; split_ifs <;> (try norm_num) <;> linarith
  have integ t : Integrable (Y t) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (myt t).aestronglyMeasurable
    exact .of_forall fun z => by dsimp [Y]; split_ifs <;> norm_num
  exact ⟨le_trans hg (div_le_div_of_nonneg_right (sum_le_sum fun j _ => mono (X j ω))
    (Nat.cast_nonneg _)), floor.le.trans (integral_mono (integ _) (integ _) mono)⟩
end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- Exact centered Nelson–Aalen expansion. Taking a to be the population
projection gives the one-subject influence term; the double sum includes
the diagonal and the last term is the nonlinear reciprocal-risk remainder. -/
theorem centeredHazardExpansion (n : ℕ) (hn : 0 < n) (target : ℝ)
    (failure q a : Fin n → ℝ) (risk : Fin n → Fin n → ℝ) :
    let p := fun i => (∑ j, risk i j)/(n:ℝ)
    let influence := fun i => failure i/q i - target - a i
    let pair := fun i j => failure i*(risk i j-q i)/(q i)^2 - a j
    let remainder := fun i => failure i/p i - failure i/q i + failure i*(p i-q i)/(q i)^2
    (∑ i, failure i/p i)/(n:ℝ) - target =
      (∑ i, influence i)/(n:ℝ) - (∑ i, ∑ j, pair i j)/(n:ℝ)^2 +
      (∑ i, remainder i)/(n:ℝ) := by
  intro p influence pair remainder
  have proj := hazardPairProjection n hn failure q a risk
  change (∑ i, failure i*(p i-q i)/(q i)^2)/(n:ℝ) =
    (∑ i, a i)/(n:ℝ) + (∑ i, ∑ j, pair i j)/(n:ℝ)^2 at proj
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [influence,remainder,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,add_div,sub_div,mul_div_cancel_left₀ _ nn]
  linarith
end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical
namespace EconometricsGuide.Survival
/-- Second moment of the full ordered-pair correction, including repeated subjects. -/
theorem observedHazardFullPairRate {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂μ
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂μ
    (∀ x ∈ A, c ≤ q x) →
    (∫ ω, ((∑ i : Fin n, ∑ j : Fin n, (H (X i ω) (X j ω)-a (X j ω)))/(n:ℝ)^2)^2 ∂P)
      ≤ 24/(c^4*(n:ℝ)^2) := by
  intro Y q B H a floor
  have cap := (observedHazardKernel μ time mt A ma c hc floor).1
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have mproj : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  let k := fun (i j : Fin n) ω => H (X i ω) (X j ω)-a (X j ω)
  let f := fun (ij : Fin n × Fin n) ω => if ij.1 = ij.2 then 0 else k ij.1 ij.2 ω
  let off := fun ω => (∑ ij, f ij ω)/(n:ℝ)^2
  let diag := fun ω => (∑ i, k i i ω)/(n:ℝ)^2
  have split ω : (∑ i, ∑ j, k i j ω)/(n:ℝ)^2 = off ω + diag ω := by
    have term i j : k i j ω = f (i,j) ω + (if j=i then k i i ω else 0) := by
      by_cases h : i=j <;> simp_all [f,eq_comm]
    simp only [off,diag,Fintype.sum_prod_type]
    conv_lhs => enter [1,2,i,2,j]; rw [term i j]
    simp [sum_add_distrib,add_div]
  have lp (ij : Fin n × Fin n) : MemLp (f ij) 2 P := by
    dsimp [f]; split_ifs
    · exact memLp_const 0
    · exact MemLp.of_bound (((mh.comp ((mx _).prodMk (mx _))).sub
        (mproj.comp (mx _))).aestronglyMeasurable) _ (.of_forall fun ω => cap _ _)
  have olp : MemLp off 2 P := by
    simpa [off,div_eq_mul_inv,mul_comm] using
      (memLp_finset_sum univ fun ij _ => lp ij).const_mul ((n:ℝ)^2)⁻¹
  have moment : (∫ ω, (off ω)^2 ∂P) ≤ 8/(c^4*(n:ℝ)^2) :=
    observedHazardPairRate P X mx ind μ law time mt A ma c hc n hn floor
  change (∫ ω, ((∑ i, ∑ j, k i j ω)/(n:ℝ)^2)^2 ∂P) ≤ _
  simp_rw [split]
  calc
    _ ≤ ∫ ω, 2*(off ω)^2 + 2*((2/c^2)/(n:ℝ))^2 ∂P := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        ((olp.integrable_sq.const_mul 2).add (integrable_const _))
      apply Filter.Eventually.of_forall
      intro ω
      have db := pairDiagonalBound n hn (fun i => k i i ω) (2/c^2) (fun i => cap _ _)
      have ds : (diag ω)^2 ≤ ((2/c^2)/(n:ℝ))^2 := by
        simpa [diag] using pow_le_pow_left₀ (abs_nonneg _) db 2
      change (off ω + diag ω)^2 ≤ 2*(off ω)^2 + 2*((2/c^2)/(n:ℝ))^2
      nlinarith [sq_nonneg (off ω-diag ω)]
    _ ≤ _ := by
      rw [integral_add (f := fun ω => 2*(off ω)^2) (olp.integrable_sq.const_mul 2)
        (integrable_const _),integral_const_mul]
      simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      calc
        _ ≤ 2*(8/(c^4*(n:ℝ)^2)) + 2*((2/c^2)/(n:ℝ))^2 := by linarith
        _ = _ := by ring
end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace EconometricsGuide.Survival
/-- The population influence function for the observed cumulative hazard
has mean zero and a finite second moment under a positive risk floor. -/
theorem hazardInfluenceMoments {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (time : T → ℝ) (mt : Measurable time)
    (A : Set T) (ma : MeasurableSet A) (c : ℝ) (hc : 0 < c) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂P
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    let z := A.indicator (fun x => 1/q x)
    let ψ := fun y => z y - (∫ x, z x ∂P) - a y
    (∀ x ∈ A, c ≤ q x) → Measurable ψ ∧ MemLp ψ 2 P ∧ (∫ y, ψ y ∂P) = 0 := by
  intro Y q B H a z ψ floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have iy x : Integrable (Y x) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono' ((my.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards with y
    simp [Y]; split_ifs <;> norm_num
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have qb x : 0 ≤ q x ∧ q x ≤ 1 := by
    constructor
    · apply integral_nonneg; intro y; simp only [Y]; split_ifs <;> norm_num
    · simpa using integral_mono (iy x) (integrable_const (μ := P) (1:ℝ))
        (fun y => show Y x y ≤ 1 by simp only [Y]; split_ifs <;> norm_num)
  have cap x y : |H x y| ≤ 1/c^2 := by
    change |B x * (Y x y - q x)| ≤ _
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) _).trans
    · by_cases hx : x ∈ A
      · simp only [B,indicator_of_mem hx,abs_of_nonneg (by positivity : 0 ≤ 1/(q x)^2)]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (floor x hx) 2)
      · simp [B,hx,sq_nonneg]
    · apply abs_le.mpr
      have := qb x
      dsimp only [Y]; split_ifs <;> constructor <;> linarith [this.1,this.2]
  have ma' : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  have mz : Measurable z := (measurable_const.div mq).indicator ma
  have lz : MemLp z 2 P := by
    apply MemLp.of_bound mz.aestronglyMeasurable (1/c)
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ A
    · simp only [z,indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos (one_div_pos.2 (hc.trans_le (floor x hx)))]
      exact one_div_le_one_div_of_le hc (floor x hx)
    · simp [z,hx,hc.le]
  have la : MemLp a 2 P := by
    apply MemLp.of_bound ma'.aestronglyMeasurable (1/c^2)
    apply Filter.Eventually.of_forall
    intro y
    simpa [a] using norm_integral_le_of_norm_le_const (μ := P) (f := fun x => H x y)
      (.of_forall fun x => cap x y)
  refine ⟨(mz.sub measurable_const).sub ma', (lz.sub (memLp_const _)).sub la, ?_⟩
  have iz := lz.integrable (by norm_num)
  have ia := la.integrable (by norm_num)
  dsimp only [ψ]
  rw [integral_sub (f := fun y => z y - ∫ x, z x ∂P) (iz.sub (integrable_const _)) ia,integral_sub iz (integrable_const _)]
  have mean := (observedHazardKernel P time mt A ma c hc floor).2.1
  change (∫ y, a y ∂P) = 0 at mean
  simp [mean]
/-- Each observed failure contributes its risk-set variance. Normalizing by
the number of subjects preserves the single-event Lipschitz constant. -/
theorem coxSampleInformationChange (n : ℕ) (hn : 0 < n) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (K : ℝ) (hk : 0 ≤ K)
    (bound : ∀ j, |x j| ≤ K) (a b : ℝ) :
    let m := fun i (k : ℕ) t =>
      (∑ j ∈ risk i, exp (η j+t*x j)*x j^k)/(∑ j ∈ risk i, exp (η j+t*x j))
    let V := fun i t => m i 2 t-(m i 1 t)^2
    let I := fun t => (∑ i ∈ events, V i t)/(n:ℝ)
    |I b-I a| ≤ (6*K^3)*|b-a| := by
  intro m V I
  let C := (6*K^3)*|b-a|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have row i (hi : i ∈ events) : |V i b-V i a| ≤ C :=
    coxInformationChange (risk i) η x ⟨i,member i hi⟩ K hk (fun j _ => bound j) a b
  have count : (events.card : ℝ) ≤ n := by exact_mod_cast (events.card_le_univ.trans_eq (Fintype.card_fin n))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp only [I]
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos np]
  apply (div_le_iff₀ np).2
  calc
    _ ≤ ∑ i ∈ events, |V i b-V i a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ events, C := sum_le_sum row
    _ = events.card*C := by simp
    _ ≤ (n:ℝ)*C := mul_le_mul_of_nonneg_right count hC
    _ = _ := mul_comm _ _

/-- The derivative of the normalized sample score at any coefficient is
minus the normalized sum of the observed risk-set variances. -/
theorem coxSampleScoreDerivative (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (b : ℝ) :
    let w := fun t j => exp (η j+t*x j)
    let Z := fun i t => ∑ j ∈ risk i, w t j
    let M := fun i t => ∑ j ∈ risk i, w t j*x j
    let V := fun i t => (∑ j ∈ risk i, w t j*x j^2)/Z i t-(M i t/Z i t)^2
    HasDerivAt (fun t => (∑ i ∈ events, (x i-M i t/Z i t))/(n:ℝ))
      (-((∑ i ∈ events, V i b)/(n:ℝ))) b := by
  intro w Z M V
  have dw j : HasDerivAt (fun t => w t j) (w b j*x j) b := by
    simpa [w] using (((hasDerivAt_id b).mul_const (x j)).const_add (η j)).exp
  have row i (hi : i ∈ events) : HasDerivAt (fun t => x i-M i t/Z i t) (-V i b) b := by
    have nz : Z i b ≠ 0 := (sum_pos (fun j _ => exp_pos _) ⟨i,member i hi⟩).ne'
    have dz : HasDerivAt (Z i) (M i b) b := HasDerivAt.sum fun j _ => dw j
    have dm : HasDerivAt (M i) (∑ j ∈ risk i, w b j*x j^2) b := by
      apply HasDerivAt.sum
      intro j _
      simpa [sq,mul_assoc] using (dw j).mul_const (x j)
    convert ((dm.div dz nz).neg.const_add (x i)) using 1
    · dsimp [V]; field_simp [nz]; ring
  simpa only [sum_neg_distrib,neg_div] using (HasDerivAt.sum row).div_const (n:ℝ)

end EconometricsGuide.Survival


open Real Finset
namespace EconometricsGuide.Survival
/-- The normalized observed Cox score is nonincreasing in the coefficient. -/
theorem coxSampleScoreAntitone (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) :
    let w := fun t j => exp (η j+t*x j)
    let Z := fun i t => ∑ j ∈ risk i, w t j
    let M := fun i t => ∑ j ∈ risk i, w t j*x j
    Antitone (fun t => (∑ i ∈ events, (x i-M i t/Z i t))/(n:ℝ)) := by
  intro w Z M
  have der := coxSampleScoreDerivative n events risk η x member
  apply antitone_of_deriv_nonpos (fun t => (der t).differentiableAt)
  intro t
  rw [(der t).deriv]
  apply neg_nonpos.mpr
  apply div_nonneg _ (Nat.cast_nonneg n)
  apply sum_nonneg
  intro i hi
  have h := (coxConditionalMoments (risk i) (fun j => η j+t*x j) x ⟨i,member i hi⟩).2
  simp only [div_mul_eq_mul_div,← sum_div] at h
  dsimp only
  rw [← h]
  exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
    (sum_nonneg fun k _ => (exp_pos _).le)
end EconometricsGuide.Survival
