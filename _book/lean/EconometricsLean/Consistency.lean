import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators Matrix

namespace EconometricsGuide.OLS
variable {k Ω : Type*} [Fintype k] [DecidableEq k] [MeasurableSpace Ω]
variable {μ : Measure Ω}

/-- Continuous mapping for the least-squares coefficient at a nonsingular population Gram. -/
theorem momentLimit {G : ℕ → Matrix k k ℝ} {q : ℕ → k → ℝ}
    {Q : Matrix k k ℝ} {r : k → ℝ} (hQ : Q.det ≠ 0)
    (hg : Tendsto G atTop (𝓝 Q)) (hq : Tendsto q atTop (𝓝 r)) :
    Tendsto (fun n => (G n)⁻¹ *ᵥ q n) atTop (𝓝 (Q⁻¹ *ᵥ r)) := by
  have hc := continuousAt_matrix_inv Q (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hQ)
  have hmul : Continuous (fun p : Matrix k k ℝ × (k → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hmul.continuousAt.tendsto.comp ((hc.tendsto.comp hg).prodMk_nhds hq)

/-- Strong consistency from pairwise-independent, identically distributed
integrable moment contributions. For OLS take A_t = x_t x_t' and v_t = x_t y_t. -/
theorem sampleMomentConsistency (A : ℕ → Ω → Matrix k k ℝ) (v : ℕ → Ω → k → ℝ)
    (hA : ∀ i j, Integrable (fun ω => A 0 ω i j) μ)
    (hv : ∀ i, Integrable (fun ω => v 0 ω i) μ)
    (ai : ∀ i j s t, s ≠ t → IndepFun (fun ω => A s ω i j) (fun ω => A t ω i j) μ)
    (vi : ∀ i s t, s ≠ t → IndepFun (fun ω => v s ω i) (fun ω => v t ω i) μ)
    (ad : ∀ i j t, IdentDistrib (fun ω => A t ω i j) (fun ω => A 0 ω i j) μ μ)
    (vd : ∀ i t, IdentDistrib (fun ω => v t ω i) (fun ω => v 0 ω i) μ μ)
    (hQ : (Matrix.of fun i j => ∫ ω, A 0 ω i j ∂μ).det ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (Matrix.of fun i j => (∑ t ∈ Finset.range n, A t ω i j) / n)⁻¹ *ᵥ
      (fun i => (∑ t ∈ Finset.range n, v t ω i) / n)) atTop
      (𝓝 ((Matrix.of fun i j => ∫ a, A 0 a i j ∂μ)⁻¹ *ᵥ (fun i => ∫ a, v 0 a i ∂μ))) := by
  have ga (i j : k) := strong_law_ae_real (fun t ω => A t ω i j) (hA i j)
    (fun s t h => ai i j s t h) (ad i j)
  have gv (i : k) := strong_law_ae_real (fun t ω => v t ω i) (hv i)
    (fun s t h => vi i s t h) (vd i)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (ga i)), ae_all_iff.mpr gv]
    with ω ha hb
  exact momentLimit hQ (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (ha i))
    (tendsto_pi_nhds.mpr hb)

/-- Chapter 1's probability-limit version. The design and outcome moments
may be dependent. Any sampling process supplying the two stated LLNs suffices. -/
theorem weakConsistency [IsProbabilityMeasure μ] (G : ℕ → Ω → Matrix k k ℝ)
    (q : ℕ → Ω → k → ℝ) (Q : Matrix k k ℝ) (β : k → ℝ) (hQ : Q.det ≠ 0)
    (hg : TendstoInMeasure μ (fun t ω (i j : k) => G t ω i j) atTop (fun _ i j => Q i j))
    (hq : TendstoInMeasure μ q atTop (fun _ => Q *ᵥ β))
    (hm : ∀ t, AEStronglyMeasurable (fun ω => (G t ω)⁻¹ *ᵥ q t ω) μ) :
    TendstoInMeasure μ (fun t ω => (G t ω)⁻¹ *ᵥ q t ω) atTop (fun _ => β) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro s hs
  obtain ⟨a,ha,hga⟩ := (hg.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,hqb⟩ := ((hq.comp hs.tendsto_atTop).comp ha.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨a ∘ b,ha.comp hb,?_⟩
  filter_upwards [hga,hqb] with ω h₁ h₂
  have ht := momentLimit hQ (h₁.comp hb.tendsto_atTop) h₂
  simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ), one_mulVec] using ht

end EconometricsGuide.OLS
