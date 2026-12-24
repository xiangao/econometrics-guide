import Mathlib
open Real Finset
namespace EconometricsGuide.Responses
open MeasureTheory ProbabilityTheory in
/-- Equation 1. For a binary outcome, its conditional mean given the
information set equals the conditional kernel probability of success. -/
theorem binaryConditionalMean {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (y : Ω → ℝ) (meas : Measurable y) (binary : ∀ᵐ ω ∂P, y ω = 0 ∨ y ω = 1) :
    P[y | m] =ᵐ[P] fun ω => (condExpKernel P m ω).real {t | y t = 1} := by
  classical
  let s : Set Ω := {t | y t = 1}
  have hs : MeasurableSet s := meas (measurableSet_singleton 1)
  have same : y =ᵐ[P] s.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [binary] with ω h
    rcases h with h | h <;> simp [Set.indicator, s, h]
  exact (condExp_congr_ae (m := m) same).trans (condExpKernel_ae_eq_condExp hm hs).symm

/-- Ch. 7, eq. 7. A Bernoulli observation with a differentiable response
probability contributes this score in any coefficient direction. -/
theorem binaryScore {p : ℝ → ℝ} {x dp : ℝ} (y : ℝ) (h : HasDerivAt p dp x)
    (h0 : 0 < p x) (h1 : p x < 1) :
    HasDerivAt (fun t => y*log (p t) + (1-y)*log (1-p t))
    (((y-p x)*dp)/(p x*(1-p x))) x := by
  have hd := ((h.log h0.ne').const_mul y).add
    ((((hasDerivAt_const x (1:ℝ)).sub h).log (sub_ne_zero.mpr h1.ne')).const_mul (1-y))
  convert hd using 1
  field_simp [h0.ne', sub_ne_zero.mpr h1.ne']
  ring

/-- Equation 6. Independent binary observations contribute the probability
of their observed branch to the product likelihood. -/
theorem binaryLogLikelihood {ι : Type*} (sample : Finset ι) (y : ι → Bool)
    (p : ι → ℝ) (pos : ∀ i ∈ sample, 0 < p i) (ltOne : ∀ i ∈ sample, p i < 1) :
    log (∏ i ∈ sample, if y i then p i else 1 - p i) =
      ∑ i ∈ sample, ((if y i then 1 else 0) * log (p i) +
        (1 - (if y i then 1 else 0)) * log (1 - p i)) := by
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i hi
    cases h : y i <;> simp [h]
  · intro i hi
    cases h : y i <;> simp [h, (pos i hi).ne', (sub_pos.mpr (ltOne i hi)).ne']

/-- Equation 7 along a coefficient direction. Choosing the corresponding
design column as the index direction gives each likelihood equation. -/
theorem binaryLikelihoodEquation {ι : Type*} (sample : Finset ι)
    (y η direction : ι → ℝ) (F f : ℝ → ℝ) (diff : ∀ x, HasDerivAt F (f x) x)
    (pos : ∀ i ∈ sample, 0 < F (η i)) (ltOne : ∀ i ∈ sample, F (η i) < 1)
    (maximum : IsLocalMax (fun t : ℝ => ∑ i ∈ sample,
      (y i * log (F (η i + t * direction i)) +
      (1 - y i) * log (1 - F (η i + t * direction i)))) 0) :
    ∑ i ∈ sample, (y i - F (η i)) * (f (η i) * direction i) /
      (F (η i) * (1 - F (η i))) = 0 := by
  apply maximum.hasDerivAt_eq_zero
  apply HasDerivAt.sum
  intro i hi
  have along := (hasDerivAt_const (0 : ℝ) (η i)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (direction i))
  have link : HasDerivAt (fun t => F (η i + t * direction i))
      (f (η i) * direction i) 0 := by
    simpa [Function.comp_def] using (diff _).comp 0 along
  simpa using binaryScore (y i) link (by simpa using pos i hi) (by simpa using ltOne i hi)

/-- Complete or quasi-complete separation for a symmetric binary link.
The index and direction are signed by the observed outcome, so each
observed probability is F of the signed index. A nonnegative direction
with at least one strict improvement raises the likelihood along the ray. -/
theorem separatedBinaryLikelihood {ι : Type*} (sample : Finset ι)
    (index direction : ι → ℝ) (F : ℝ → ℝ) (inc : StrictMono F)
    (pos : ∀ x, 0 < F x) (weak : ∀ i ∈ sample, 0 ≤ direction i)
    (strict : ∃ i ∈ sample, 0 < direction i) :
    StrictMono (fun t : ℝ => ∑ i ∈ sample, log (F (index i + t * direction i))) := by
  intro a b hab
  obtain ⟨j, hj, hd⟩ := strict
  apply Finset.sum_lt_sum _ ⟨j, hj, Real.log_lt_log (pos _) (inc
    (add_lt_add_left (mul_lt_mul_of_pos_right hab hd) _))⟩
  intro i hi
  exact Real.log_le_log (pos _) (inc.monotone
    (add_le_add_left (mul_le_mul_of_nonneg_right hab.le (weak i hi)) _))

/-- With full rank and no separating direction, every unit coefficient
direction has a negative signed index. Compactness makes the loss uniform. -/
theorem uniformNegativeIndex {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (sample : Finset ι) (index : ι → E → ℝ)
    (cts : ∀ i ∈ sample, Continuous (index i))
    (negative : ∀ b : E, ‖b‖ = 1 → ∃ i ∈ sample, index i b < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : E, ‖b‖ = 1 → ∃ i ∈ sample, index i b ≤ -δ := by
  by_cases sphere : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu⟩ := sphere
    have normUnit (v : E) : v ∈ Metric.sphere (0 : E) 1 ↔ ‖v‖ = 1 := by
      simp [Metric.mem_sphere]
    obtain ⟨j, hj, _⟩ := negative u ((normUnit u).mp hu)
    have nonempty : sample.Nonempty := ⟨j, hj⟩
    let m := fun v : E => sample.inf' nonempty (fun i => index i v)
    have cm : Continuous m := Continuous.finset_inf'_apply nonempty cts
    obtain ⟨v, hv, top⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
      ⟨u, hu⟩ cm.continuousOn
    obtain ⟨k, hk, below⟩ := negative v ((normUnit v).mp hv)
    have bound : m v ≤ index k v := Finset.inf'_le _ hk
    refine ⟨-m v, neg_pos.mpr (bound.trans_lt below), ?_⟩
    intro b hb
    obtain ⟨i, hi, eqn⟩ := sample.exists_mem_eq_inf' nonempty (fun i => index i b)
    refine ⟨i, hi, ?_⟩
    rw [← eqn, neg_neg]
    exact top ((normUnit b).mpr hb)
  · refine ⟨1, zero_lt_one, fun b hb => False.elim (sphere ⟨b, ?_⟩)⟩
    simpa [Metric.mem_sphere] using hb

/-- A continuous nonpositive log link with arbitrarily negative left tail
attains a finite sample maximum under overlap of the signed design. -/
theorem binaryMaximumExists {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (sample : Finset ι) (index : ι → E →L[ℝ] ℝ)
    (negative : ∀ b : E, ‖b‖ = 1 → ∃ i ∈ sample, index i b < 0)
    (g : ℝ → ℝ) (cts : Continuous g) (inc : Monotone g)
    (nonpos : ∀ x, g x ≤ 0) (tail : ∀ z : ℝ, ∃ t : ℝ, g t ≤ z) :
    ∃ b : E, ∀ v : E, ∑ i ∈ sample, g (index i v) ≤ ∑ i ∈ sample, g (index i b) := by
  classical
  let L := fun b : E => ∑ i ∈ sample, g (index i b)
  have continuousL : Continuous L := continuous_finset_sum _ fun i _ =>
    cts.comp (index i).continuous
  obtain ⟨δ, hδ, bound⟩ := uniformNegativeIndex sample (fun i => index i)
    (fun i _ => (index i).continuous) negative
  obtain ⟨t, ht⟩ := tail (L 0)
  let R := max 0 (-t / δ)
  have hr : 0 ≤ R := le_max_left _ _
  have zeroMem : (0 : E) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hr
  obtain ⟨b, _, best⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, zeroMem⟩ continuousL.continuousOn
  refine ⟨b, fun v => ?_⟩
  by_cases inside : v ∈ Metric.closedBall 0 R
  · exact best inside
  have large : R < ‖v‖ := by simpa [Metric.mem_closedBall] using inside
  have hv := lt_of_le_of_lt hr large
  let u := ‖v‖⁻¹ • v
  have unit : ‖u‖ = 1 := by simp [u, norm_smul, abs_of_pos hv, hv.ne']
  obtain ⟨i, hi, bad⟩ := bound u unit
  have scale : ‖v‖ • u = v := by simp [u, smul_smul, hv.ne']
  have small : index i v ≤ t := calc
    index i v = ‖v‖ * index i u := by
      simpa only [scale, smul_eq_mul] using (index i).map_smul ‖v‖ u
    _ ≤ ‖v‖ * (-δ) := mul_le_mul_of_nonneg_left bad hv.le
    _ ≤ t := by
      have h := (div_le_iff₀ hδ).mp ((le_max_right 0 (-t / δ)).trans large.le)
      linarith
  have oneTerm : L v ≤ g (index i v) := by
    dsimp [L]
    rw [← sample.sum_erase_add _ hi]
    exact add_le_of_nonpos_left (Finset.sum_nonpos fun j _ => nonpos _)
  exact oneTerm.trans ((inc small).trans (ht.trans (best zeroMem)))

/-- Full column rank distinguishes any two coefficient vectors in at
least one sample row. A strictly concave signed log link then makes the
sum strictly concave in the coefficient vector. -/
theorem binarySampleStrictConcavity {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (sample : Finset ι) (index : ι → E →L[ℝ] ℝ)
    (rank : ∀ x y : E, x ≠ y → ∃ i ∈ sample, index i x ≠ index i y)
    (g : ℝ → ℝ) (curve : StrictConcaveOn ℝ Set.univ g) :
    StrictConcaveOn ℝ Set.univ (fun x : E => ∑ i ∈ sample, g (index i x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  obtain ⟨j, hj, diff⟩ := rank x y hxy
  simp only [map_add, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    exact curve.concaveOn.2 (Set.mem_univ (index i x)) (Set.mem_univ (index i y))
      ha.le hb.le hab
  · exact ⟨j, hj, curve.2 (Set.mem_univ _) (Set.mem_univ _) diff ha hb hab⟩

/-- Ch. 7. Marginal effects for binary logit. -/
theorem logitMarginal (η β x : ℝ) :
    let p := exp (η+β*x)/(1+exp (η+β*x))
    HasDerivAt (fun t => exp (η+β*t)/(1+exp (η+β*t))) (β*p*(1-p)) x := by
  intro p
  have e := ((hasDerivAt_const x η).add ((hasDerivAt_id x).const_mul β)).exp
  have nz : 1+exp (η+β*x) ≠ 0 := by positivity
  convert e.div ((hasDerivAt_const x (1:ℝ)).add e) nz using 1
  dsimp [p]
  field_simp
  ring

/-- The observed-branch logit log probability is strictly concave in
the outcome-signed linear index. Its slope is the complementary probability. -/
theorem logitStrictConcavity :
    StrictConcaveOn ℝ Set.univ (fun x : ℝ => log (exp x / (1 + exp x))) := by
  let L := fun x : ℝ => log (exp x / (1 + exp x))
  have slope (x : ℝ) : HasDerivAt L (1 / (1 + exp x)) x := by
    have den : 0 < 1 + exp x := by positivity
    have h := ((Real.hasDerivAt_exp x).div
      ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)) den.ne').log
      (div_pos (exp_pos x) den).ne'
    convert h using 1
    field_simp [den.ne', (exp_pos x).ne']
    <;> ring
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun x => (slope x).continuousAt
  · intro x y h
    change deriv L y < deriv L x
    rw [(slope y).deriv, (slope x).deriv]
    exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left (exp_lt_exp.mpr h) 1)

/-- Finite and unique binary logit MLE under full column rank and absence
of complete or quasi-complete separation. Each design row is signed by
its observed binary outcome. -/
theorem logitUniqueMaximum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (sample : Finset ι) (index : ι → E →L[ℝ] ℝ)
    (rank : ∀ x y : E, x ≠ y → ∃ i ∈ sample, index i x ≠ index i y)
    (overlap : ∀ v : E, (∀ i ∈ sample, 0 ≤ index i v) → ∀ i ∈ sample, index i v ≤ 0) :
    let g := fun x : ℝ => log (exp x / (1 + exp x))
    ∃! b : E, ∀ v : E, ∑ i ∈ sample, g (index i v) ≤ ∑ i ∈ sample, g (index i b) := by
  intro g
  have negative (v : E) (unit : ‖v‖ = 1) : ∃ i ∈ sample, index i v < 0 := by
    by_contra! all
    have nz : v ≠ 0 := by intro h; simp [h] at unit
    obtain ⟨i, hi, diff⟩ := rank v 0 nz
    exact diff (by simpa using le_antisymm (overlap v all i hi) (all i hi))
  have den (x : ℝ) : 0 < 1 + exp x := by positivity
  have prob (x : ℝ) := div_pos (exp_pos x) (den x)
  have cts : Continuous g := (Real.continuous_exp.div
    (continuous_const.add Real.continuous_exp) (fun x => (den x).ne')).log
      (fun x => (prob x).ne')
  have inc : Monotone g := by
    intro x y h
    apply Real.log_le_log (prob x)
    rw [div_le_div_iff₀ (den x) (den y)]
    nlinarith [exp_le_exp.mpr h]
  have nonpos (x : ℝ) : g x ≤ 0 := Real.log_nonpos (prob x).le
    ((div_le_one (den x)).mpr (by linarith))
  have tail (t : ℝ) : ∃ x, g x ≤ t := by
    refine ⟨t, ?_⟩
    dsimp [g]
    rw [Real.log_div (exp_pos t).ne' (den t).ne', Real.log_exp]
    exact sub_le_self _ (Real.log_nonneg (by linarith [exp_pos t]))
  obtain ⟨b, best⟩ := binaryMaximumExists sample index negative g cts inc nonpos tail
  refine ⟨b, best, fun v other => ?_⟩
  exact (binarySampleStrictConcavity sample index rank g logitStrictConcavity).eq_of_isMaxOn
    (isMaxOn_univ_iff.mpr other) (isMaxOn_univ_iff.mpr best) trivial trivial

/-- Chapter 8, equation 27. Evaluating the logistic derivative at the
mean fitted probability differs from averaging individual derivatives
by the coefficient times the variance of the fitted probabilities.
Equal weights give the book's sample average. -/
theorem logitAverageMarginalGap {ι : Type*} (sample : Finset ι) (w p : ι → ℝ)
    (β : ℝ) (total : ∑ i ∈ sample, w i = 1) :
    let m := ∑ i ∈ sample, w i * p i
    β * m * (1-m) - (∑ i ∈ sample, w i * (β * p i * (1-p i))) =
      β * ∑ i ∈ sample, w i * (p i - m)^2 := by
  intro m
  have row (i : ι) : w i * (β * p i * (1-p i)) + β * (w i * (p i-m)^2) =
      (β - 2*β*m) * (w i*p i) + (β*m^2) * w i := by ring
  have combined := Finset.sum_congr (s₁ := sample) rfl (fun i _ => row i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, total, mul_one] at combined
  change _ + _ = (β - 2*β*m)*m + β*m^2 at combined
  linarith only [combined, show (β - 2*β*m)*m + β*m^2 = β*m*(1-m) by ring]

/-- Equation 30. Switching the dummy from zero to one for every record
changes the mean prediction by the mean of the paired discrete changes. -/
theorem averageDiscreteChange {ι : Type*} (sample : Finset ι) (η : ι → ℝ)
    (β : ℝ) (F : ℝ → ℝ) :
    let mean := fun d : ℝ => (∑ i ∈ sample, F (η i + β*d)) / sample.card
    mean 1 - mean 0 = (∑ i ∈ sample, (F (η i + β) - F (η i))) / sample.card := by
  simp [Finset.sum_sub_distrib, sub_div]

/-- Ch. 8. Profiling the unit intercept in fixed-effect Poisson:
conditional on the unit total, the share of each date is proportional
to its exp index. This gives zero score for the unit intercept. -/
theorem fePoissonTotal {T : Type*} [Fintype T] [Nonempty T] (η y : T → ℝ)
    (positiveCount : 0 < ∑ t, y t) :
    let α := log ((∑ t, y t)/(∑ t, exp (η t)))
    (∑ t, (y t-exp (α+η t))) = 0 := by
  intro α
  have pos : 0 < ∑ t, exp (η t) := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  simp only [sum_sub_distrib, Real.exp_add, ← Finset.mul_sum, α,
    Real.exp_log (div_pos positiveCount pos), div_mul_cancel₀ _ pos.ne', sub_self]

/-- The unit-intercept score solution is a global maximum. Its value
equals the conditional allocation log criterion plus a term depending
only on the observed total, with factorial constants omitted on both sides. -/
theorem fixedEffectPoissonProfile {T : Type*} [Fintype T] [Nonempty T]
    (η y : T → ℝ) (positiveCount : 0 < ∑ t, y t) :
    let n := ∑ t, y t
    let z := ∑ t, exp (η t)
    let a := log (n/z)
    let L := fun α : ℝ => ∑ t, (y t*(α+η t) - exp (α+η t))
    (∀ α, L α ≤ L a) ∧ L a =
      (∑ t, y t * log (exp (η t)/z)) + (n*log n-n) := by
  intro n z a L
  have hn : 0 < n := positiveCount
  have hz : 0 < z := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  have closed (α : ℝ) : L α = n*α + (∑ t, y t*η t) - exp α*z := by
    simp only [L, n, z, mul_add, exp_add, sum_sub_distrib, sum_add_distrib,
      ← sum_mul, ← mul_sum]
  have fitted : exp a * z = n := by
    rw [show exp a = n/z from exp_log (div_pos hn hz), div_mul_cancel₀ _ hz.ne']
  constructor
  · intro α
    rw [closed, closed, fitted]
    have scale : exp α * z = n * exp (α-a) := by
      rw [← fitted, exp_sub]
      field_simp
      <;> ring
    rw [scale]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (α-a)) hn.le]
  · rw [closed, fitted, show a = log n-log z from Real.log_div hn.ne' hz.ne']
    simp_rw [Real.log_div (exp_pos _).ne' hz.ne', log_exp, mul_sub, sum_sub_distrib, ← sum_mul]
    change _ = _ - n*log z + _
    ring

open Filter in
open scoped Topology in
/-- An all-zero unit has no finite maximizing intercept. As the intercept
tends to minus infinity, its log likelihood tends to zero for every slope. -/
theorem fixedEffectPoissonZeroTotal {T : Type*} [Fintype T] [Nonempty T] (η : T → ℝ) :
    let L := fun α : ℝ => ∑ t, -exp (α+η t)
    (∀ α, L α < 0) ∧ Tendsto L atBot (𝓝 0) := by
  intro L
  let z := ∑ t, exp (η t)
  have hz : 0 < z := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  have form : L = fun α => -(exp α*z) := by
    funext α
    simp [L, z, Finset.sum_neg_distrib, Real.exp_add, Finset.mul_sum]
  rw [form]
  exact ⟨fun α => neg_neg_of_pos (mul_pos (exp_pos α) hz),
    by simpa using (Real.tendsto_exp_atBot.const_mul z).neg.congr'
         (Eventually.of_forall fun α => by rw [mul_comm z])⟩

/-- Ch. 7, eqs. 9–12. Adjacent thresholds in an ordered latent-index model.
The CDF here is the left limit, so the result also records the endpoint convention. -/
theorem orderedCategory (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (lo hi η : ℝ) (order : lo ≤ hi) :
    μ.real (Set.Ico (lo-η) (hi-η)) = μ.real (Set.Iio (hi-η)) - μ.real (Set.Iio (lo-η)) := by
  rw [← Set.Iio_diff_Iio, MeasureTheory.measureReal_diff (Set.Iio_subset_Iio (sub_le_sub_right order η))
    measurableSet_Iio]

/-- Two ordered response parameterizations with a strictly increasing error
CDF yield identical lower and upper category probabilities exactly when the
thresholds and index share one positive affine transformation (at this
covariate value). The middle probability is determined by the other two. -/
theorem orderedLocationScale (F : ℝ → ℝ) (strict : StrictMono F)
    (lo hi η σ lo' hi' η' σ' : ℝ) (hs : 0 < σ) (hs' : 0 < σ') :
    (F ((lo-η)/σ) = F ((lo'-η')/σ') ∧ 1-F ((hi-η)/σ) = 1-F ((hi'-η')/σ')) ↔
    ∃ a b : ℝ, 0 < a ∧ σ' = a*σ ∧ η' = a*η+b ∧ lo' = a*lo+b ∧ hi' = a*hi+b := by
  constructor
  · rintro ⟨hl,hh⟩
    have h₁ := (div_eq_div_iff hs.ne' hs'.ne').mp (strict.injective hl)
    have h₂ := (div_eq_div_iff hs.ne' hs'.ne').mp (strict.injective (by linarith))
    refine ⟨σ'/σ,η'-(σ'/σ)*η,div_pos hs' hs,?_,by ring,?_,?_⟩ <;>
      field_simp <;> nlinarith
  · rintro ⟨a,b,ha,rfl,rfl,rfl,rfl⟩
    have same (v : ℝ) : (a*v+b-(a*η+b))/(a*σ) = (v-η)/σ := by
      field_simp; ring
    rw [same lo, same hi]
    exact ⟨rfl,rfl⟩

/-- Three ordered-category probabilities, formed from the lower and upper
cumulative probabilities. Taking total mass zero gives their derivatives. -/
def orderedMass (y : Fin 3) (total lower upper : ℝ) : ℝ :=
  if y = 0 then lower else if y = 1 then upper-lower else total-upper

/-- Chapter 7, equations 10–12. For independent observations the likelihood
is the product of the observed category masses. Its log score allows both
cutoffs and the regression index to move along the parameter direction. -/
theorem orderedSampleScore {ι : Type*} [Fintype ι] (y : ι → Fin 3)
    (F f : ℝ → ℝ) (diff : ∀ u, HasDerivAt F (f u) u)
    (lo hi dlo dhi : ι → ℝ) :
    let p : ι → ℝ → ℝ := fun i t => orderedMass (y i) 1
      (F (lo i+t*dlo i)) (F (hi i+t*dhi i))
    (∀ i, 0 < p i 0) →
    log (∏ i, p i 0) = ∑ i, log (p i 0) ∧
    HasDerivAt (fun t => ∑ i, log (p i t))
      (∑ i, orderedMass (y i) 0 (f (lo i)*dlo i) (f (hi i)*dhi i) / p i 0) 0 := by
  intro p pos
  refine ⟨Real.log_prod univ _ (fun i _ => (pos i).ne'), ?_⟩
  apply HasDerivAt.sum
  intro i _
  apply HasDerivAt.log _ (pos i).ne'
  have along (u v : ℝ) : HasDerivAt (fun t => F (u+t*v)) (f u*v) 0 := by
    have h := (hasDerivAt_const (0:ℝ) u).add ((hasDerivAt_id (0:ℝ)).mul_const v)
    simpa [Function.comp_def] using (diff _).comp 0 h
  dsimp only [p]
  by_cases h₀ : y i = 0
  · simpa [orderedMass,h₀] using along (lo i) (dlo i)
  by_cases h₁ : y i = 1
  · simpa [orderedMass,h₀,h₁] using (along (hi i) (dhi i)).sub (along (lo i) (dlo i))
  · simpa [orderedMass,h₀,h₁] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (along (hi i) (dhi i))

/-- Conditional on the covariates the ordered-category score has mean zero.
The information in one direction is the sum of squared changes in mass
divided by category probability. -/
theorem orderedScoreInformation (l h dl dh : ℝ) (hl : 0 < l) (hm : l < h) (hh : h < 1) :
    let p := fun j => orderedMass j 1 l h
    let q := fun j => orderedMass j 0 dl dh / p j
    (∑ j, p j*q j) = 0 ∧ (∑ j, p j*(q j)^2) =
      dl^2/l + (dh-dl)^2/(h-l) + dh^2/(1-h) := by
  intro p q
  have hp := (sub_pos.mpr hm).ne'
  have ht := (sub_pos.mpr hh).ne'
  constructor <;> simp [Fin.sum_univ_succ,p,q,orderedMass] <;>
    field_simp [hl.ne',hp,ht] <;> ring

/-- Multinomial logit at fixed covariates. Two utility vectors generate
identical choice probabilities exactly when all utilities shift by one
constant. Fixing a reference utility therefore identifies every contrast. -/
theorem multinomialLocation {J : Type*} [Fintype J] (base : J) (u v : J → ℝ) :
    let prob := fun (a : J → ℝ) j => exp (a j) / ∑ k, exp (a k)
    (∀ j, prob u j = prob v j) ↔ ∃ c : ℝ, ∀ j, v j = u j+c := by
  intro prob
  have odds (a : J → ℝ) (j : J) : prob a j / prob a base = exp (a j-a base) := by
    have nz : 0 < ∑ k, exp (a k) := Finset.sum_pos (fun k _ => exp_pos _) ⟨base,mem_univ _⟩
    dsimp [prob]
    rw [Real.exp_sub]
    field_simp [nz.ne']
  constructor
  · intro h
    refine ⟨v base-u base, fun j => ?_⟩
    have rel : exp (u j-u base) = exp (v j-v base) := by rw [← odds, ← odds, h j, h base]
    have := Real.exp_injective rel
    linarith
  · rintro ⟨c,h⟩ j
    dsimp [prob]
    simp only [h,Real.exp_add, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (Real.exp_ne_zero c)]

/-- With one coefficient vector fixed at zero, multinomial regression
identifies every alternative's coefficient vector on a full-column-rank
design. The normalization holds across all rows. -/
theorem multinomialCoefficientIdentification {n k J : Type*} [Fintype k] [Fintype J]
    (X : Matrix n k ℝ) (rank : Function.Injective X.mulVec) (base : J)
    (β γ : J → k → ℝ) (hb : β base = 0) (hg : γ base = 0) :
    let prob := fun (b : J → k → ℝ) i j =>
      exp (X.mulVec (b j) i) / ∑ a, exp (X.mulVec (b a) i)
    (∀ i j, prob β i j = prob γ i j) ↔ β = γ := by
  intro prob
  constructor
  · intro same
    funext j
    apply rank
    funext i
    obtain ⟨c,shift⟩ := (multinomialLocation base
      (fun a => X.mulVec (β a) i) (fun a => X.mulVec (γ a) i)).mp (same i)
    have zero := shift base
    have hc : c = 0 := by simpa [hb,hg] using zero.symm
    simpa [hc] using (shift j).symm
  · rintro rfl i j
    rfl

/-- For positive ordered-category probabilities, directional information
vanishes exactly when both cumulative probabilities have zero derivative. -/
theorem orderedInformationKernel (l h dl dh : ℝ) (hl : 0 < l) (hm : l < h) (hh : h < 1) :
    dl^2/l + (dh-dl)^2/(h-l) + dh^2/(1-h) = 0 ↔ dl = 0 ∧ dh = 0 := by
  have hm' := sub_pos.mpr hm
  have hh' := sub_pos.mpr hh
  constructor
  · intro eqn
    have a : 0 ≤ dl^2/l := by positivity
    have b : 0 ≤ (dh-dl)^2/(h-l) := by positivity
    have c : 0 ≤ dh^2/(1-h) := by positivity
    have za : dl^2/l = 0 := by linarith
    have zc : dh^2/(1-h) = 0 := by linarith
    have da := (div_eq_zero_iff.mp za).resolve_right hl.ne'
    have dc := (div_eq_zero_iff.mp zc).resolve_right hh'.ne'
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- At a fixed covariate value, twice differentiable ordered-category
probabilities give the information identity along any coefficient direction.
The three second derivatives of the probabilities sum to zero. -/
theorem orderedInformationIdentity (l h dl dh ddl ddh : ℝ)
    (hl : 0 < l) (hm : l < h) (hh : h < 1)
    (p dp : Fin 3 → ℝ → ℝ) (t : ℝ)
    (value : ∀ j, p j t = orderedMass j 1 l h)
    (first : ∀ j, HasDerivAt (p j) (dp j t) t)
    (slope : ∀ j, dp j t = orderedMass j 0 dl dh)
    (second : ∀ j, HasDerivAt (dp j) (orderedMass j 0 ddl ddh) t) :
    -(∑ j, p j t * deriv (fun s => dp j s / p j s) t) =
      dl^2/l + (dh-dl)^2/(h-l) + dh^2/(1-h) := by
  have hp (j) : p j t ≠ 0 := by
    rw [value]; fin_cases j <;> simp [orderedMass,hl.ne',(sub_pos.mpr hm).ne',(sub_pos.mpr hh).ne']
  have curvature (j) := ((second j).div (first j) (hp j)).deriv
  simp only [curvature, value, slope, Fin.sum_univ_succ]
  simp [orderedMass]
  field_simp [hl.ne',(sub_pos.mpr hm).ne',(sub_pos.mpr hh).ne'] <;> ring

end EconometricsGuide.Responses
open Real Finset
namespace EconometricsGuide.Responses
/-- Identification for choice-varying designs, with either common or
alternative-specific slopes: the design must identify parameters from
utility differences across alternatives within observations. -/
theorem choiceDesignIdentification {I J Θ : Type*} [Fintype J] (base : J)
    (utility : Θ → I → J → ℝ) :
    let prob := fun θ i j => exp (utility θ i j) / ∑ a, exp (utility θ i a)
    Function.Injective prob ↔ Function.Injective
      (fun θ i j => utility θ i j - utility θ i base) := by
  intro prob
  have equiv (θ γ : Θ) : prob θ = prob γ ↔
      (fun i j => utility θ i j - utility θ i base) =
      (fun i j => utility γ i j - utility γ i base) := by
    constructor
    · intro h
      funext i j
      obtain ⟨c,hc⟩ := (multinomialLocation base _ _).mp
        (fun a => congrFun (congrFun h i) a)
      rw [hc j,hc base]
      ring
    · intro h
      funext i j
      apply (multinomialLocation base _ _).mpr _ j
      refine ⟨utility γ i base-utility θ i base, fun a => ?_⟩
      have e := congrFun (congrFun h i) a
      linarith
  exact ⟨fun hp θ γ h => hp ((equiv θ γ).mpr h), fun hd θ γ h => hd ((equiv θ γ).mp h)⟩

/-- Marginal effect for a differentiable change in any set of utilities.
The probability derivative subtracts the probability-weighted mean utility
derivative from the chosen alternative's derivative. -/
theorem choiceMarginalEffect {J : Type*} [Fintype J] (j : J)
    (u : J → ℝ → ℝ) (d : J → ℝ) (x : ℝ) (h : ∀ a, HasDerivAt (u a) (d a) x) :
    let p := fun a => exp (u a x) / ∑ b, exp (u b x)
    HasDerivAt (fun t => exp (u j t) / ∑ a, exp (u a t))
      (p j*(d j - ∑ a, p a*d a)) x := by
  intro p
  have nz : 0 < ∑ a, exp (u a x) := sum_pos (fun _ _ => exp_pos _) ⟨j,mem_univ _⟩
  have hd := HasDerivAt.sum (u := univ) (fun a _ => (h a).exp)
  convert ((h j).exp.div hd nz.ne') using 1
  dsimp [p]
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  field_simp [nz.ne']
  ring
end EconometricsGuide.Responses
