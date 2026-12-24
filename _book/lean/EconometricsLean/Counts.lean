import EconometricsLean.Selection
open ProbabilityTheory Real Finset
open scoped NNReal
namespace EconometricsGuide.Counts

private theorem poissonShift (r : ℝ≥0) (n : ℕ) :
    (n+1:ℝ)*poissonPMFReal r (n+1) = r*poissonPMFReal r n := by
  simp only [poissonPMFReal, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have f : (0:ℝ) < n.factorial := by positivity
  have nn : (0:ℝ) < n+1 := by positivity
  field_simp
  ring

/-- Equation 4. The log of the product of Poisson masses with a log
link retains the factorial term, including for zero counts. -/
theorem poissonLogLikelihood {ι : Type*} (sample : Finset ι) (η : ι → ℝ) (y : ι → ℕ) :
    let rate := fun i => (⟨exp (η i), (exp_pos _).le⟩ : ℝ≥0)
    log (∏ i ∈ sample, poissonPMFReal (rate i) (y i)) =
      ∑ i ∈ sample, (-exp (η i) + y i * η i - log ((y i).factorial : ℝ)) := by
  intro rate
  have mass (i : ι) : 0 < poissonPMFReal (rate i) (y i) := by
    dsimp [poissonPMFReal, rate]
    positivity
  rw [Real.log_prod _ _ (fun i _ => (mass i).ne')]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [poissonPMFReal, rate]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_exp]

open MeasureTheory in
/-- Equations 15–16. Mixing a structural zero with a count law gives
a probability measure. Both components contribute to a zero, while
positive counts receive mass only from the count component. -/
theorem zeroInflatedCountLaw (P : Measure ℕ) [IsProbabilityMeasure P]
    (ψ : ℝ) (lo : 0 ≤ ψ) (hi : ψ ≤ 1) :
    let M := ENNReal.ofReal ψ • Measure.dirac (0 : ℕ) + ENNReal.ofReal (1-ψ) • P
    IsProbabilityMeasure M ∧ ∀ k : ℕ, M {k} = if k = 0 then
      ENNReal.ofReal ψ + ENNReal.ofReal (1-ψ) * P {0}
      else ENNReal.ofReal (1-ψ) * P {k} := by
  intro M
  constructor
  · constructor
    simp [M, ← ENNReal.ofReal_add lo (sub_nonneg.mpr hi)]
  · intro k
    by_cases hk : k = 0
    · subst k
      simp [M, Measure.smul_apply, smul_eq_mul]
    · simp [M, Measure.smul_apply, smul_eq_mul, hk, Ne.symm hk]

/-- Independent Poisson counts factor into the Poisson mass of the
unit total and the multinomial allocation mass. This includes zero totals.
Here r is the total intensity and p gives the period intensity shares. -/
theorem fixedEffectPoissonFactorization {T : Type*} [Fintype T] (y : T → ℕ)
    (r : ℝ≥0) (p : T → ℝ≥0) (shares : ∑ t, (p t : ℝ) = 1) :
    let n := ∑ t, y t
    (∏ t, poissonPMFReal (r * p t) (y t)) =
      poissonPMFReal r n * ((n.factorial : ℝ) *
        ∏ t, ((p t : ℝ)^(y t) / ((y t).factorial : ℝ))) := by
  intro n
  have row (t : T) : poissonPMFReal (r*p t) (y t) =
      exp (-((r:ℝ)*(p t:ℝ))) * (r:ℝ)^(y t) *
        ((p t:ℝ)^(y t) / ((y t).factorial:ℝ)) := by
    simp only [poissonPMFReal, NNReal.coe_mul, mul_pow]
    ring
  simp_rw [row]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum, shares, mul_one, Finset.prod_pow_eq_pow_sum]
  dsimp [poissonPMFReal, n]
  field_simp
  ring

/-- Eq. 2. First moment of the actual normalized Poisson pmf. -/
theorem poissonMean (r : ℝ≥0) : HasSum (fun n : ℕ => (n:ℝ)*poissonPMFReal r n) (r:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [poissonShift] using (poissonPMFRealSum r).mul_left (r:ℝ)

/-- Factorial second moment, derived from the first moment. -/
theorem poissonFactorialMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ => ((n:ℝ)-1) * ((n:ℝ)*poissonPMFReal r n)) ((r:ℝ)^2) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [poissonShift, sq, mul_left_comm] using (poissonMean r).mul_left (r:ℝ)

/-- Eq. 2. The centered second moment equals the rate. -/
theorem poissonVariance (r : ℝ≥0) :
    HasSum (fun n : ℕ => ((n:ℝ)-r)^2 * poissonPMFReal r n) (r:ℝ) := by
  convert ((poissonFactorialMoment r).add ((poissonMean r).mul_left (1-2*(r:ℝ)))).add
    ((poissonPMFRealSum r).mul_left ((r:ℝ)^2)) using 1
  · funext n
    ring
  · ring

/-- Eq. 11. Marginalize the Poisson likelihood over gamma heterogeneity
with shape and rate θ. This integral is the negative-binomial pmf. -/
theorem gammaPoisson (θ rate : ℝ) (k : ℕ) (hθ : 0 < θ) (hr : 0 < rate) :
    (∫ t : ℝ in Set.Ioi 0,
      (exp (-(rate*t))*(rate*t)^k/k.factorial) *
      (θ^θ/Gamma θ * t^(θ-1)*exp (-(θ*t)))) =
    θ^θ * rate^k * Gamma (θ+k) / ((k.factorial:ℝ)*Gamma θ*(rate+θ)^(θ+(k:ℝ))) := by
  let C := θ^θ * rate^k / ((k.factorial:ℝ)*Gamma θ)
  have integrand (t : ℝ) (ht : t ∈ Set.Ioi (0:ℝ)) :
      (exp (-(rate*t))*(rate*t)^k/k.factorial) * (θ^θ/Gamma θ*t^(θ-1)*exp (-(θ*t))) =
      C*(t^(θ+(k:ℝ)-1)*exp (-((rate+θ)*t))) := by
    have hp : t^(θ+(k:ℝ)-1) = t^(θ-1)*t^k := by
      rw [show θ+(k:ℝ)-1 = (θ-1)+(k:ℝ) by ring, Real.rpow_add ht, Real.rpow_natCast]
    rw [hp,add_mul,neg_add,Real.exp_add,mul_pow]
    dsimp [C]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi integrand, MeasureTheory.integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity),
    Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
  dsimp [C]; ring

/-- A normalized count mass restricted to the positive counts. The argument
n represents the observed count n+1. -/
theorem positiveCountNormalization (p : ℕ → ℝ) (total : HasSum p 1) (hz : p 0 < 1) :
    HasSum (fun n => p (n+1)/(1-p 0)) 1 := by
  have tail := (hasSum_nat_add_iff' 1).mpr total
  simpa [Finset.sum_range_one, div_self (sub_pos.mpr hz).ne'] using tail.div_const (1-p 0)

/-- The hurdle sample log likelihood separates into a Bernoulli term for
zero versus positive and a truncated count term on positive observations. -/
theorem hurdleLogLikelihood {ι : Type*} [Fintype ι] (y : ι → ℕ)
    (zeroProb : ι → ℝ) (p : ι → ℕ → ℝ) (hp : ∀ i, 0 < zeroProb i ∧ zeroProb i < 1)
    (hz : ∀ i, p i 0 < 1) (observed : ∀ i, y i ≠ 0 → 0 < p i (y i)) :
    let mass := fun i => if y i = 0 then zeroProb i else (1-zeroProb i)*(p i (y i)/(1-p i 0))
    log (∏ i, mass i) =
      (∑ i, if y i = 0 then log (zeroProb i) else log (1-zeroProb i)) +
      ∑ i, if y i = 0 then 0 else log (p i (y i))-log (1-p i 0) := by
  intro mass
  have nonzero (i) : mass i ≠ 0 := by
    by_cases h : y i = 0
    · simpa [mass,h] using (hp i).1.ne'
    · simpa [mass,h] using mul_ne_zero (sub_pos.mpr (hp i).2).ne'
        (div_ne_zero (observed i h).ne' (sub_pos.mpr (hz i)).ne')
  rw [Real.log_prod _ _ (fun i _ => nonzero i), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i = 0
  · simp [mass,h]
  · simp [mass,h,Real.log_mul (sub_pos.mpr (hp i).2).ne'
      (div_ne_zero (observed i h).ne' (sub_pos.mpr (hz i)).ne'),
      Real.log_div (observed i h).ne' (sub_pos.mpr (hz i)).ne']

/-- Chapter 8, eq. 12. Differentiation in the log-mean index of a
positive Poisson count centers the score at the truncated mean. -/
theorem truncatedPoissonScore (y : ℕ) (η : ℝ) :
    HasDerivAt (fun t => (y:ℝ)*t - exp t - log y.factorial - log (1-exp (-exp t)))
      (y-exp η/(1-exp (-exp η))) η := by
  have e := Real.hasDerivAt_exp η
  have nz : 1-exp (-exp η) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _)))).ne'
  have first := ((((hasDerivAt_id η).const_mul (y:ℝ)).sub e).sub_const (log y.factorial))
  have corr := ((hasDerivAt_const η (1:ℝ)).sub e.neg.exp).log nz
  convert first.sub corr using 1
  simp
  field_simp [nz]
  ring

/-- Chapter 8, eq. 12. With fixed negative-binomial shape θ, zero
truncation centers the index score at μ/(1−p₀) and scales it by θ/(θ+μ).
The constant contains the gamma and factorial terms independent of η. -/
theorem truncatedNegBinScore (y : ℕ) (η θ C : ℝ) (ht : 0 < θ) :
    let p₀ := fun t => exp (θ*(log θ-log (θ+exp t)))
    HasDerivAt (fun t => C+(y:ℝ)*t-((y:ℝ)+θ)*log (θ+exp t)-log (1-p₀ t))
      (θ/(θ+exp η)*((y:ℝ)-exp η/(1-p₀ η))) η := by
  intro p₀
  have pos : 0 < θ+exp η := by positivity
  have lt : log θ < log (θ+exp η) := Real.strictMonoOn_log ht pos (lt_add_of_pos_right _ (exp_pos _))
  have nz : 1-p₀ η ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ht (sub_neg.mpr lt)))).ne'
  have logden := ((Real.hasDerivAt_exp η).const_add θ).log pos.ne'
  have zeroD := (((hasDerivAt_const η (log θ)).sub logden).const_mul θ).exp
  have corr := ((hasDerivAt_const η (1:ℝ)).sub zeroD).log nz
  have first := (((hasDerivAt_id η).const_mul (y:ℝ)).const_add C).sub (logden.const_mul ((y:ℝ)+θ))
  convert first.sub corr using 1
  change θ/(θ+exp η)*((y:ℝ)-exp η/(1-p₀ η)) = _
  rw [show exp (θ*(log θ-log (θ+exp η))) = p₀ η from rfl]
  field_simp [pos.ne',nz]
  ring

/-- Removing the zero count removes no first moment. Dividing by the
retained probability gives the conditional mean used by both scores. -/
theorem positiveCountMean (p : ℕ → ℝ) (μ : ℝ)
    (mean : HasSum (fun n : ℕ => (n:ℝ)*p n) μ) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*(p (n+1)/(1-p 0))) (μ/(1-p 0)) := by
  have tail := (hasSum_nat_add_iff' 1).mpr mean
  simpa [Finset.sum_range_one, mul_div_assoc] using tail.div_const (1-p 0)

/-- The log-domain zero mass used in the truncated negative-binomial
score equals the power expression in the chapter. -/
theorem negBinZeroMass (μ θ : ℝ) (hm : 0 < μ) (ht : 0 < θ) :
    exp (θ*(log θ-log (θ+μ))) = (θ/(θ+μ))^θ := by
  rw [Real.rpow_def_of_pos (div_pos ht (add_pos ht hm)), Real.log_div ht.ne' (add_pos ht hm).ne', mul_comm]

open Filter MeasureTheory Matrix
open scoped Topology

private theorem poissonSandwichLimit {k : Type*} [Fintype k] [DecidableEq k]
    {A B : ℕ → Matrix k k ℝ} {H S : Matrix k k ℝ} (rank : H.det ≠ 0)
    (ha : Tendsto A atTop (𝓝 H)) (hb : Tendsto B atTop (𝓝 S)) :
    Tendsto (fun n => (A n)⁻¹ * B n * (A n)⁻¹ᵀ) atTop (𝓝 (H⁻¹*S*H⁻¹ᵀ)) := by
  have ci := continuousAt_matrix_inv H (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ rank)
  have ct : Continuous (fun u : Matrix k k ℝ × Matrix k k ℝ => u.1*u.2*u.1ᵀ) :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_transpose
  have lim := ct.continuousAt.tendsto.comp ((ci.tendsto.comp ha).prodMk_nhds hb)
  exact lim

private theorem sandwichOfJointMoments {Ω k : Type*} [MeasurableSpace Ω] [Fintype k] [DecidableEq k]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (avg : ℕ → Ω → (Bool × k × k) → ℝ) (pop : (Bool × k × k) → ℝ)
    (joint : TendstoInMeasure P avg atTop (fun _ => pop)) :
    let mat := fun (b : Bool) (u : (Bool × k × k) → ℝ) => Matrix.of (fun a c => u (b,a,c))
    let cov := fun u => (mat true u)⁻¹ * mat false u * (mat true u)⁻¹ᵀ
    (mat true pop).det ≠ 0 → (∀ n, AEStronglyMeasurable (fun ω => cov (avg n ω)) P) →
    TendstoInMeasure (E := k → k → ℝ) P (fun n ω => cov (avg n ω)) atTop (fun _ => cov pop) := by
  intro mat cov rank hc
  have cm (b) : Continuous (mat b) :=
    continuous_pi fun a => continuous_pi fun c => continuous_apply (b,a,c)
  apply (exists_seq_tendstoInMeasure_atTop_iff hc).2
  intro ns hn
  obtain ⟨ms,hs,h⟩ := (joint.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hs,h.mono fun ω hω => ?_⟩
  have curvature := (cm true).continuousAt.tendsto.comp hω
  have meat := (cm false).continuousAt.tendsto.comp hω
  exact poissonSandwichLimit rank curvature meat

set_option maxHeartbeats 800000 in
/-- The sample robust Poisson sandwich uses the fitted conditional mean in
the curvature and the squared fitted residual in the score covariance. An
integrable uniform envelope on a compact parameter set and a consistent
estimate suffice when the population curvature is invertible. -/
theorem fittedPoissonSandwich {Θ Ω T k : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [Fintype k] [DecidableEq k] [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace C(Θ, ℝ)] [BorelSpace C(Θ, ℝ)]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ a b, a ≠ b → IndepFun (X a) (X b) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (y : T → ℝ) (x : T → k → ℝ) (η : T → C(Θ, ℝ))
    (est : ℕ → Ω → Θ) (θ : Θ) (consistent : TendstoInMeasure P est atTop (fun _ => θ)) :
    let J := Bool × k × k
    let m := fun (j : J) z => (⟨fun t => x z j.2.1 * x z j.2.2 *
      (if j.1 then exp (η z t) else (y z-exp (η z t))^2), by
        split <;> exact continuous_const.mul (by fun_prop)⟩ : C(Θ, ℝ))
    let pop := fun j => ∫ ω, m j (X 0 ω) θ ∂P
    let avg := fun (n : ℕ) ω j => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, m j (X i ω) (est n ω)
    let mat := fun (b : Bool) (u : J → ℝ) => Matrix.of (fun a c => u (b,a,c))
    let cov := fun u => (mat true u)⁻¹ * mat false u * (mat true u)⁻¹ᵀ
    (∀ j, Measurable (m j)) → (∀ j, Integrable (fun ω => m j (X 0 ω)) P) →
    (mat true pop).det ≠ 0 → (∀ n, AEStronglyMeasurable (avg n) P) →
    (∀ n, AEStronglyMeasurable (fun ω => cov (avg n ω)) P) →
    TendstoInMeasure (E := k → k → ℝ) P (fun n ω => cov (avg n ω)) atTop (fun _ => cov pop) := by
  intro J m pop avg mat cov mm env rank hm hc
  have joint := EconometricsGuide.Selection.fittedJointMoments P X ind ident m mm env est θ consistent hm
  exact sandwichOfJointMoments P avg pop joint rank hc

end EconometricsGuide.Counts
namespace EconometricsGuide.Counts
/-- Equation 14. Mixing a point mass at zero with the positive part of
a count law gives the hurdle mean, retaining the truncation denominator. -/
theorem hurdleCountMean (p : ℕ → ℝ) (μ gate : ℝ)
    (mean : HasSum (fun n : ℕ => (n:ℝ)*p n) μ) :
    let mass : ℕ → ℝ := fun n => if n = 0 then gate else (1-gate)*(p n/(1-p 0))
    HasSum (fun n : ℕ => (n:ℝ)*mass n) ((1-gate)*(μ/(1-p 0))) := by
  intro mass
  apply (hasSum_nat_add_iff' 1).mp
  simpa [mass, Finset.sum_range_one, mul_left_comm, mul_assoc] using
    (positiveCountMean p μ mean).mul_left (1-gate)

/-- A covariate shared by both hurdle equations affects the zero mass,
the count mean, and the probability used to truncate the baseline law. -/
theorem hurdleMarginalEffect (gate μ p₀ : ℝ → ℝ) (x dGate dμ dp₀ : ℝ)
    (hp : HasDerivAt gate dGate x) (hm : HasDerivAt μ dμ x)
    (hz : HasDerivAt p₀ dp₀ x) (retained : p₀ x < 1) :
    HasDerivAt (fun t => (1-gate t)*(μ t/(1-p₀ t)))
      (-dGate*(μ x/(1-p₀ x)) + (1-gate x)*(dμ*(1-p₀ x)+μ x*dp₀)/(1-p₀ x)^2) x := by
  have h := ((hasDerivAt_const x (1:ℝ)).sub hp).mul
    (hm.div ((hasDerivAt_const x (1:ℝ)).sub hz) (sub_pos.mpr retained).ne')
  convert h using 1
  dsimp
  ring
end EconometricsGuide.Counts

namespace EconometricsGuide.Counts
/-- For a fixed baseline count law with positive mass away from zero,
a hurdle distribution with positive-count probability g can also be
written as a zero-inflated version of that law exactly when g ≤ 1−p(0).
The structural-zero weight is then uniquely determined. -/
theorem hurdleZeroInflatedEquivalence (p : ℕ → ℝ) (g : ℝ)
    (base : p 0 < 1) (gate : 0 ≤ g) :
    let hurdle := fun k : ℕ => if k = 0 then 1-g else g*p k/(1-p 0)
    let mixture := fun (ψ : ℝ) (k : ℕ) =>
      if k = 0 then ψ+(1-ψ)*p 0 else (1-ψ)*p k
    (∃ ψ ∈ Set.Icc (0:ℝ) 1, mixture ψ = hurdle) ↔ g ≤ 1-p 0 := by
  intro hurdle mixture
  have pos := sub_pos.mpr base
  constructor
  · rintro ⟨ψ,hψ,equal⟩
    have zero := congrFun equal 0
    simp [mixture,hurdle] at zero
    nlinarith [mul_nonneg hψ.1 pos.le]
  · intro bound
    let ψ := 1-g/(1-p 0)
    have low : 0 ≤ ψ := sub_nonneg.mpr ((div_le_one pos).mpr bound)
    have high : ψ ≤ 1 := sub_le_self _ (div_nonneg gate pos.le)
    refine ⟨ψ, ⟨low,high⟩, ?_⟩
    funext k
    by_cases h : k = 0
    · subst k
      simp only [mixture,hurdle,if_pos rfl,ψ]
      field_simp [pos.ne']
      <;> ring
    · simp only [mixture,hurdle,if_neg h,ψ,sub_sub_cancel]
      ring

/-- The zero cell alone determines the structural-zero weight once the
baseline zero probability is fixed and strictly below one. -/
theorem structuralZeroWeight (p₀ q ψ : ℝ) (base : p₀ < 1) :
    q = ψ+(1-ψ)*p₀ ↔ ψ = (q-p₀)/(1-p₀) := by
  rw [eq_div_iff (sub_pos.mpr base).ne']
  constructor <;> intro h <;> linarith
end EconometricsGuide.Counts
