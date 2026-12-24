import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory
open scoped Topology
namespace EconometricsGuide.Extremum
variable {Θ : Type*} [PseudoMetricSpace Θ]

/-- Chapters 2 and 5. A separated population minimum and uniform objective
convergence imply consistency for approximate minimizers. The statement
also applies sample-path by sample-path on an almost-sure convergence event. -/
theorem argminLimit (Q : Θ → ℝ) (sample : ℕ → Θ → ℝ) (target : Θ) (est : ℕ → Θ)
    (separated : ∀ ε > 0, ∃ δ > 0, ∀ t, ε ≤ dist t target → Q target + δ ≤ Q t)
    (uniform : ∀ δ > 0, ∀ᶠ n in atTop, ∀ t, |sample n t - Q t| < δ)
    (optimal : ∀ δ > 0, ∀ᶠ n in atTop, sample n (est n) ≤ sample n target + δ) :
    Tendsto est atTop (𝓝 target) := by
  apply Metric.tendsto_nhds.mpr
  intro ε εpos
  obtain ⟨δ, δpos, gap⟩ := separated ε εpos
  have small : 0 < δ/4 := by positivity
  filter_upwards [uniform _ small, optimal _ small] with n close near
  by_contra! far
  have g := gap (est n) far
  have h₁ := (abs_lt.mp (close (est n))).1
  have h₂ := (abs_lt.mp (close target)).2
  linarith

/-- Compactness turns strict identification of a continuous criterion into
the uniform population gap required by the argmin theorem. -/
theorem compactCriterionGap [CompactSpace Θ] (Q : Θ → ℝ) (target : Θ)
    (continuousQ : Continuous Q) (identified : ∀ t, t ≠ target → Q target < Q t) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, ε ≤ dist t target → Q target + δ ≤ Q t := by
  intro ε hε
  let outside := {t : Θ | ε ≤ dist t target}
  have closed : IsClosed outside := isClosed_le continuous_const (continuous_id.dist continuous_const)
  by_cases nonempty : outside.Nonempty
  · obtain ⟨x, hx, minimum⟩ := closed.isCompact.exists_isMinOn nonempty continuousQ.continuousOn
    have ne : x ≠ target := by
      intro same
      change ε ≤ dist x target at hx
      simpa [same, not_le.mpr hε] using hx
    refine ⟨Q x - Q target, sub_pos.mpr (identified x ne), fun t ht => ?_⟩
    have h := isMinOn_iff.mp minimum t ht
    linarith
  · exact ⟨1, by norm_num, fun t ht => (nonempty ⟨t, ht⟩).elim⟩

/-- Weak consistency for a selected approximate GMM minimizer. The random
bound covers the uniform criterion error and the optimization tolerance. -/
theorem argminInProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q : Θ → ℝ) (sample : ℕ → Ω → Θ → ℝ) (target : Θ) (est : ℕ → Ω → Θ)
    (bound : ℕ → Ω → ℝ)
    (separated : ∀ ε > 0, ∃ δ > 0, ∀ t, ε ≤ dist t target → Q target + δ ≤ Q t)
    (uniform : ∀ n, ∀ᵐ ω ∂P, ∀ t, |sample n ω t - Q t| ≤ bound n ω)
    (optimal : ∀ n, ∀ᵐ ω ∂P, sample n ω (est n ω) ≤ sample n ω target + bound n ω)
    (small : TendstoInMeasure P bound atTop (fun _ => 0)) :
    TendstoInMeasure P est atTop (fun _ => target) := by
  intro ε hε
  obtain ⟨δ, hδ, gap⟩ := separated ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (small (δ/3) (by positivity)) (fun _ => zero_le _)
  intro n
  apply measure_mono_ae
  filter_upwards [uniform n, optimal n] with ω hu ho
  intro far
  have g := gap (est n ω) far
  have lower := (abs_le.mp (hu (est n ω))).1
  have upper := (abs_le.mp (hu target)).2
  change δ/3 ≤ dist (bound n ω) 0
  rw [Real.dist_eq, sub_zero]
  linarith [le_abs_self (bound n ω)]

/-- The finite-dimensional weighted GMM criterion as a continuous function
on the parameter space. Each coordinate of the moment vector is a function. -/
def gmmCriterion {ι : Type*} [Fintype ι]
    (p : (ι → C(Θ, ℝ)) × (ι → ι → ℝ)) : C(Θ, ℝ) :=
  ∑ i, ∑ j, p.2 i j • (p.1 i * p.1 j)

/-- On a compact parameter space, joint uniform convergence of the moments
and convergence of the estimated weight in probability imply uniform
convergence of the quadratic criterion in probability. -/
theorem uniformGmmCriterion [CompactSpace Θ] {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω)
    (sample : ℕ → Ω → (ι → C(Θ, ℝ)) × (ι → ι → ℝ))
    (population : (ι → C(Θ, ℝ)) × (ι → ι → ℝ))
    (consistent : TendstoInMeasure P sample atTop (fun _ => population)) :
    TendstoInMeasure P (fun n ω => gmmCriterion (sample n ω)) atTop
      (fun _ => gmmCriterion population) := by
  have cont : Continuous (gmmCriterion (Θ := Θ) (ι := ι)) := by
    unfold gmmCriterion
    fun_prop
  intro ε hε
  obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := population)) ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (consistent δ hδ) (fun _ => zero_le _)
  intro n
  apply measure_mono
  intro ω h
  exact le_of_not_gt fun near => (not_lt_of_ge h) (close near)

/-- Consistency of an exact sample GMM minimizer under compact identification,
uniform moment consistency and consistent estimated weights. -/
theorem consistentGmmMinimizer [CompactSpace Θ] {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω)
    (sample : ℕ → Ω → (ι → C(Θ, ℝ)) × (ι → ι → ℝ))
    (population : (ι → C(Θ, ℝ)) × (ι → ι → ℝ))
    (target : Θ) (est : ℕ → Ω → Θ)
    (consistent : TendstoInMeasure P sample atTop (fun _ => population))
    (identified : ∀ t, t ≠ target → gmmCriterion population target < gmmCriterion population t)
    (optimal : ∀ n, ∀ᵐ ω ∂P, gmmCriterion (sample n ω) (est n ω) ≤
      gmmCriterion (sample n ω) target) :
    TendstoInMeasure P est atTop (fun _ => target) := by
  let Q := gmmCriterion population
  let Qn := fun n ω => gmmCriterion (sample n ω)
  apply argminInProbability P Q (fun n ω => Qn n ω) target est
    (fun n ω => ‖Qn n ω - Q‖) (compactCriterionGap Q target Q.continuous identified)
  · intro n
    exact Filter.Eventually.of_forall fun ω t =>
      ContinuousMap.norm_coe_le_norm (Qn n ω - Q) t
  · intro n
    filter_upwards [optimal n] with ω h
    exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro ε hε
    simpa only [Real.dist_eq, sub_zero, norm_norm, dist_eq_norm, Qn, Q] using
      uniformGmmCriterion P sample population consistent ε hε

section
open ProbabilityTheory

/-- An observation is a vector of continuous moment functions on a compact
parameter space. Integrability in the uniform norm supplies the envelope.
The estimated weights may use the same observations. -/
theorem sampledGmmMinimizer [CompactSpace Θ] {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (ι → C(Θ, ℝ))] [BorelSpace (ι → C(Θ, ℝ))]
    (X : ℕ → Ω → ι → C(Θ, ℝ)) (integrable : Integrable (X 0) P)
    (independent : ∀ s t, s ≠ t → IndepFun (X s) (X t) P)
    (identical : ∀ n, IdentDistrib (X n) (X 0) P P)
    (weights : ℕ → Ω → ι → ι → ℝ) (W : ι → ι → ℝ)
    (weightLimit : TendstoInMeasure P weights atTop (fun _ => W))
    (target : Θ) (est : ℕ → Ω → Θ) :
    let population := (∫ ω, X 0 ω ∂P, W)
    let sample := fun (n : ℕ) ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω, weights n ω)
    (∀ n, AEStronglyMeasurable (sample n) P) →
    (∀ t, t ≠ target → gmmCriterion population target < gmmCriterion population t) →
    (∀ n, ∀ᵐ ω ∂P, gmmCriterion (sample n ω) (est n ω) ≤ gmmCriterion (sample n ω) target) →
    TendstoInMeasure P est atTop (fun _ => target) := by
  intro population sample measurable identified optimal
  apply consistentGmmMinimizer P sample population target est _ identified optimal
  have moments := strong_law_ae X integrable independent identical
  apply (exists_seq_tendstoInMeasure_atTop_iff measurable).2
  intro ns hn
  obtain ⟨js,hj,hw⟩ := (weightLimit.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js,hj,?_⟩
  filter_upwards [moments,hw] with ω hm hω
  exact ((hm.comp hn.tendsto_atTop).comp hj.tendsto_atTop).prodMk_nhds hω
end

end EconometricsGuide.Extremum
