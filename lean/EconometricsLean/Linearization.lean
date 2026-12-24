import Mathlib.MeasureTheory.Measure.Portmanteau
import EconometricsLean.Consistency
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open Matrix MeasureTheory Filter
open scoped Matrix Topology
namespace EconometricsGuide.Linearization
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Chapter 2. The score equation with an integrated Jacobian H gives an
exact linear representation. Scaling both sides by sqrt(n) preserves it. -/
theorem scoreRepresentation (H : Matrix k k ℝ) (h : IsUnit H.det)
    (score est target : k → ℝ) (root : score + H *ᵥ (est-target) = 0) (n : ℕ) :
    Real.sqrt n • (est-target) = (-H⁻¹) *ᵥ (Real.sqrt n • score) := by
  have eq : H *ᵥ (est-target) = -score := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have hr := congrArg H⁻¹.mulVec eq
  rw [mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec,mulVec_neg] at hr
  rw [hr,neg_mulVec,mulVec_smul,smul_neg]

omit [DecidableEq k] in
/-- The law of an influence vector with a fixed inverse Jacobian follows
by continuous mapping from a score CLT. The score law is an explicit input. -/
theorem mapScoreLimit (laws : ℕ → ProbabilityMeasure (k → ℝ))
    (limitLaw : ProbabilityMeasure (k → ℝ)) (A : Matrix k k ℝ)
    (clt : Tendsto laws atTop (𝓝 limitLaw)) :
    Tendsto (fun n => (laws n).map
      (show Measurable (fun v => A *ᵥ v) by fun_prop).aemeasurable) atTop
      (𝓝 (limitLaw.map (show Measurable (fun v => A *ᵥ v) by fun_prop).aemeasurable)) := by
  have cont : Continuous (fun v => A *ᵥ v) := continuous_const.matrix_mulVec continuous_id
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ clt cont

omit [DecidableEq k] in
/-- Chapter 2. Integrating the Jacobian along the coefficient segment gives
the exact score expansion, including for vector scores. -/
theorem integratedScore {l : Type*} (score : (k → ℝ) → l → ℝ) (target est : k → ℝ)
    (J : ℝ → Matrix l k ℝ)
    (hd : ∀ i t, t ∈ Set.uIcc (0:ℝ) 1 →
      HasDerivAt (fun s : ℝ => score (target + s • (est-target)) i)
        ((J t *ᵥ (est-target)) i) t)
    (hc : ∀ i j, ContinuousOn (fun t => J t i j) (Set.uIcc (0:ℝ) 1)) :
    score est - score target =
      (Matrix.of fun i j => ∫ t in (0:ℝ)..1, J t i j) *ᵥ (est-target) := by
  funext i
  have hi (j : k) : IntervalIntegrable (fun t => J t i j * (est-target) j) volume 0 1 :=
    ((hc i j).mul continuousOn_const).intervalIntegrable
  have hsum : IntervalIntegrable (fun t => ∑ j, J t i j * (est-target) j) volume 0 1 :=
    (continuousOn_finset_sum _ (fun j _ => (hc i j).mul continuousOn_const)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (hd i) hsum
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  change _ = ∑ j, (∫ t in (0:ℝ)..1, J t i j) * (est-target) j
  change (∫ t in (0:ℝ)..1, ∑ j, J t i j * (est-target) j) = _ at h
  rw [intervalIntegral.integral_finset_sum (fun j _ => hi j)] at h
  simp_rw [intervalIntegral.integral_mul_const] at h
  simpa [Pi.sub_apply, add_comm target] using h.symm

/-- Chapter 2, stochastic linearization. Replacing an estimated inverse
Jacobian by its operator-norm probability limit changes its action on a
tight normalized score by a term converging to zero in probability. -/
theorem replaceRandomJacobian {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℕ → Ω → E →L[ℝ] F) (limit : E →L[ℝ] F) (Z : ℕ → Ω → E)
    (consistent : TendstoInMeasure μ A atTop (fun _ => limit))
    (tight : ∀ δ : ENNReal, 0 < δ → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, μ {ω | M ≤ ‖Z n ω‖} ≤ δ) :
    TendstoInMeasure μ (fun n ω => A n ω (Z n ω) - limit (Z n ω)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at consistent ⊢
  intro ε hε
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  have half := ENNReal.half_pos hδ.ne'
  obtain ⟨M,hM,tail⟩ := tight _ half
  obtain ⟨n₁,h₁⟩ := eventually_atTop.mp tail
  obtain ⟨n₂,h₂⟩ := ENNReal.tendsto_atTop_zero.mp (consistent (ε/M) (div_pos hε hM)) _ half
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have inclusion : {ω | ε ≤ ‖A n ω (Z n ω) - limit (Z n ω) - 0‖} ⊆
      {ω | ε/M ≤ ‖A n ω - limit‖} ∪ {ω | M ≤ ‖Z n ω‖} := by
    intro ω bad
    by_contra outside
    change ¬ (ε/M ≤ ‖A n ω-limit‖ ∨ M ≤ ‖Z n ω‖) at outside
    push_neg at outside
    have bound := (A n ω-limit).le_opNorm (Z n ω)
    change ε ≤ ‖A n ω (Z n ω) - limit (Z n ω) - 0‖ at bad
    rw [sub_zero] at bad
    change ‖A n ω (Z n ω) - limit (Z n ω)‖ ≤ _ at bound
    exact (not_lt_of_ge (bad.trans bound)) ((mul_le_mul_of_nonneg_left outside.2.le
      (norm_nonneg _)).trans_lt ((lt_div_iff₀ hM).mp outside.1))
  exact (measure_mono inclusion).trans ((measure_union_le _ _).trans
    ((add_le_add (h₂ _ (le_trans (le_max_right ..) hn)) (h₁ _ (le_trans (le_max_left ..) hn))).trans
    (ENNReal.add_halves δ).le))

/-- Weak convergence of the normalized score laws supplies the tail bound
needed for random-Jacobian replacement. -/
theorem scoreLawTail {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (laws : ℕ → ProbabilityMeasure E) (P : ProbabilityMeasure E)
    (h : Tendsto laws atTop (𝓝 P)) (δ : ENNReal) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (laws n : Measure E) {z | M ≤ ‖z‖} ≤ δ := by
  let S (j : ℕ) := {z : E | (j:ℝ)+1 ≤ ‖z‖}
  have closed (j : ℕ) : IsClosed (S j) := isClosed_le continuous_const continuous_norm
  have anti : Antitone S := by
    intro a b hab z hz
    exact le_trans (add_le_add_right (show (a:ℝ) ≤ b by exact_mod_cast hab) 1) hz
  have empty : (⋂ j, S j) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨j,hj⟩ := exists_nat_gt ‖z‖
    have low : (j:ℝ)+1 ≤ ‖z‖ := Set.mem_iInter.mp hz j
    linarith
  have tail := tendsto_measure_iInter_atTop (μ := (P : Measure E))
    (fun j => (closed j).measurableSet.nullMeasurableSet) anti ⟨0,measure_ne_top (P : Measure E) (S 0)⟩
  rw [empty,measure_empty] at tail
  obtain ⟨j,hj⟩ := (tail.eventually_lt_const hδ).exists
  refine ⟨(j:ℝ)+1,by positivity,?_⟩
  exact (eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (closed j)).trans_lt hj)).mono
      (fun _ hlt => hlt.le)

end EconometricsGuide.Linearization
