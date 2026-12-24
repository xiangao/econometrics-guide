import EconometricsLean.Linearization
open MeasureTheory Filter Set
open scoped Topology

namespace EconometricsGuide.Linearization

/-- Chapter 2. Transferring a limiting law across an error vanishing in probability.
The variables may depend on each other, and the limiting law may have atoms. -/
theorem sameLimitOfSmallError {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : ProbabilityMeasure Ω) (X Y : ℕ → Ω → E)
    (hx : ∀ n, AEMeasurable (X n) μ) (hy : ∀ n, AEMeasurable (Y n) μ) (P : ProbabilityMeasure E)
    (limit : Tendsto (fun n => μ.map (hx n)) atTop (𝓝 P))
    (small : ∀ r > 0, Tendsto (fun n => (μ : Measure Ω) {ω | r ≤ dist (X n ω) (Y n ω)})
      atTop (𝓝 0)) : Tendsto (fun n => μ.map (hy n)) atTop (𝓝 P) := by
  apply tendsto_of_forall_isOpen_le_liminf
  have closedBounds : ∀ F, IsClosed F →
      (atTop.limsup fun n => ((μ.map (hy n)) : Measure E) F) ≤ (P : Measure E) F := by
    intro F hF
    have approx (r : ℝ) (hr : 0 < r) :
        (atTop.limsup fun n => ((μ.map (hy n)) : Measure E) F) ≤
        (P : Measure E) (Metric.cthickening r F) := by
      let C := Metric.cthickening r F
      have hc : IsClosed C := Metric.isClosed_cthickening
      have cl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto limit hc
      apply le_of_forall_gt_imp_ge_of_dense
      intro a ha
      obtain ⟨b,hb,ba⟩ := exists_between ha
      have one := eventually_lt_of_limsup_lt (cl.trans_lt hb)
      have two := (tendsto_const_nhds (x := b)).add (small r hr)
      have below := two.eventually_lt_const (by simpa using ba : b+0 < a)
      apply limsup_le_of_le (by isBoundedDefault)
      filter_upwards [one,below] with n h₁ h₂
      have sub : Y n ⁻¹' F ⊆ X n ⁻¹' C ∪ {ω | r ≤ dist (X n ω) (Y n ω)} := by
        intro ω h
        by_cases bad : r ≤ dist (X n ω) (Y n ω)
        · exact Or.inr bad
        · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ h (le_of_not_ge bad))
      have inc := (measure_mono (μ := (μ : Measure Ω)) sub).trans (measure_union_le _ _)
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply_of_aemeasurable (hy n) hF.measurableSet]
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply_of_aemeasurable (hx n) hc.measurableSet] at h₁
      exact inc.trans ((add_le_add_right h₁.le _).trans h₂.le)
    have shrink := tendsto_measure_cthickening_of_isClosed (μ := (P : Measure E))
      ⟨1,zero_lt_one,measure_ne_top _ _⟩ hF
    exact ge_of_tendsto (shrink.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
      (eventually_nhdsWithin_of_forall fun r hr => approx r hr)
  have opens := limsup_measure_closed_le_iff_liminf_measure_open_ge.mp closedBounds
  intro G hG
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.ofNNReal_liminf (isCoboundedUnder_ge_of_le atTop (fun n => (μ.map (hy n)).apply_le_one G))]
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using opens G hG

/-- Vector Slutsky step for the M-estimator. A weak score limit and
operator-norm consistency of its random multiplier suffice, including
when both are computed from the same data. -/
theorem randomMultiplierLimit {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : ProbabilityMeasure Ω) (Z : ℕ → Ω → E) (hz : ∀ n, Measurable (Z n))
    (A : ℕ → Ω → E →L[ℝ] F) (a : E →L[ℝ] F)
    (ha : ∀ n, AEMeasurable (fun ω => A n ω (Z n ω)) μ)
    (consistent : TendstoInMeasure (μ : Measure Ω) A atTop (fun _ => a))
    (P : ProbabilityMeasure E) (clt : Tendsto (fun n => μ.map (hz n).aemeasurable) atTop (𝓝 P)) :
    Tendsto (fun n => μ.map (ha n)) atTop (𝓝 (P.map a.continuous.measurable.aemeasurable)) := by
  have tight (δ : ENNReal) (hδ : 0 < δ) := scoreLawTail _ _ clt δ hδ
  have small := replaceRandomJacobian A a Z consistent (by
    intro δ hδ
    obtain ⟨M,hM,bound⟩ := tight δ hδ
    refine ⟨M,hM,?_⟩
    simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_apply (hz _)
      (isClosed_le continuous_const continuous_norm).measurableSet] using bound)
  apply sameLimitOfSmallError μ (fun n ω => a (Z n ω)) _ (fun n =>
    (a.continuous.measurable.comp (hz n)).aemeasurable) ha
  · have weak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ clt a.continuous
    convert weak using 1
    funext n
    apply Subtype.ext
    change Measure.map (fun ω => a (Z n ω)) (μ : Measure Ω) = Measure.map a (Measure.map (Z n) (μ : Measure Ω))
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map a.continuous.measurable (hz n)]
    rfl
  · intro r hr
    simpa only [dist_comm (a _) _, dist_eq_norm, sub_zero] using
      (tendstoInMeasure_iff_norm.mp small r hr)

end EconometricsGuide.Linearization
