import EconometricsLean.Slutsky

open MeasureTheory Filter Matrix
open scoped Topology Matrix

namespace EconometricsGuide.Linearization
variable {k Ω : Type*} [Fintype k] [DecidableEq k] [MeasurableSpace Ω]

/-- Matrix action viewed as an operator with the finite-dimensional operator norm. -/
noncomputable def matrixAction : Matrix k k ℝ ≃ₗ[ℝ] ((k → ℝ) →L[ℝ] (k → ℝ)) :=
  Matrix.toLin'.trans LinearMap.toContinuousLinearMap

/-- Chapter 2. The normalized score-root estimator has the image of the score
limit under the negative inverse of the limiting Jacobian. Finite-sample
Jacobians may be singular; consistency makes such samples asymptotically negligible. -/
theorem scoreRootLimit (μ : ProbabilityMeasure Ω)
    (S est : ℕ → Ω → k → ℝ) (target : k → ℝ) (H : ℕ → Ω → Matrix k k ℝ)
    (J : Matrix k k ℝ) (rank : J.det ≠ 0)
    (Z : ℕ → Ω → k → ℝ) (normalized : ∀ n ω, Z n ω = Real.sqrt n • S n ω)
    (root : ∀ n, ∀ᵐ ω ∂(μ : Measure Ω), S n ω + H n ω *ᵥ (est n ω - target) = 0)
    (hg : TendstoInMeasure (μ : Measure Ω) (fun n ω (i j : k) => H n ω i j)
      atTop (fun _ i j => J i j))
    (hz : ∀ n, Measurable (Z n))
    (he : ∀ n : ℕ, Measurable (fun ω => Real.sqrt n • (est n ω - target)))
    (hA : ∀ n, Measurable (fun ω => matrixAction (-(H n ω)⁻¹)))
    (P : ProbabilityMeasure (k → ℝ))
    (clt : Tendsto (fun n => μ.map (hz n).aemeasurable) atTop (𝓝 P)) :
    Tendsto (fun n => μ.map (he n).aemeasurable) atTop
      (𝓝 (P.map (matrixAction (-J⁻¹)).continuous.measurable.aemeasurable)) := by
  let A := fun n ω => matrixAction (-(H n ω)⁻¹)
  let a := matrixAction (-J⁻¹)
  have hc := continuousAt_matrix_inv J (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ rank)
  have action : Continuous (matrixAction (k := k)) := matrixAction.toLinearMap.continuous_of_finiteDimensional
  have ha : TendstoInMeasure (μ : Measure Ω) A atTop (fun _ => a) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hA n).aestronglyMeasurable)).2
    intro s hs
    obtain ⟨b,hb,lim⟩ := (hg.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨b,hb,?_⟩
    filter_upwards [lim] with ω hω
    exact action.continuousAt.tendsto.comp (hc.tendsto.comp hω).neg
  have hm (n : ℕ) : Measurable (fun ω => A n ω (Z n ω)) := by
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp ((hA n).prodMk (hz n))
  apply sameLimitOfSmallError μ (fun n ω => A n ω (Z n ω)) _
    (fun n => (hm n).aemeasurable) (fun n => (he n).aemeasurable) _
  · exact randomMultiplierLimit μ Z hz A a (fun n => (hm n).aemeasurable) ha P clt
  · have err : TendstoInMeasure (μ : Measure Ω)
        (fun n ω => A n ω (Z n ω) - Real.sqrt n • (est n ω-target)) atTop (fun _ => 0) := by
      apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ((hm n).sub (he n)).aestronglyMeasurable)).2
      intro s hs
      obtain ⟨b,hb,lim⟩ := (hg.comp hs.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨b,hb,?_⟩
      filter_upwards [lim, ae_all_iff.mpr root] with ω hω eq
      have hd := continuous_id.matrix_det.continuousAt.tendsto.comp
        (show Tendsto (fun i => H (s (b i)) ω) atTop (𝓝 J) from hω)
      have nonzero := hd.eventually (isOpen_ne.mem_nhds rank)
      apply tendsto_const_nhds.congr'
      filter_upwards [nonzero] with i hi
      change 0 = (-(H (s (b i)) ω)⁻¹) *ᵥ Z (s (b i)) ω - _
      rw [normalized]
      exact (sub_eq_zero.mpr (scoreRepresentation (H (s (b i)) ω)
        (isUnit_iff_ne_zero.mpr hi) _ _ _ (eq _) (s (b i))).symm).symm
    intro r hr
    simpa only [dist_eq_norm, sub_zero] using tendstoInMeasure_iff_norm.mp err r hr

omit [DecidableEq k] in
/-- An interior score root satisfies the estimating equation in scoreRootLimit
with the path-averaged Hessian. All coordinates use the same path. -/
theorem rootFromHessian (score : (k → ℝ) → k → ℝ) (target est : k → ℝ)
    (H : ℝ → Matrix k k ℝ) (stationary : score est = 0)
    (deriv : ∀ i t, t ∈ Set.uIcc (0:ℝ) 1 →
      HasDerivAt (fun s : ℝ => score (target+s • (est-target)) i)
        ((H t *ᵥ (est-target)) i) t)
    (cont : ∀ i j, ContinuousOn (fun t => H t i j) (Set.uIcc (0:ℝ) 1)) :
    score target + (Matrix.of fun i j => ∫ t in (0:ℝ)..1, H t i j) *ᵥ (est-target) = 0 := by
  rw [← integratedScore score target est H deriv cont, stationary, zero_sub, add_neg_cancel]

end EconometricsGuide.Linearization
