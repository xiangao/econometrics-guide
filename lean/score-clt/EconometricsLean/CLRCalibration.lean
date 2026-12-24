import EconometricsLean.CLRCompat
open MeasureTheory
namespace EconometricsGuide.Instruments
/-- Conditional calibration step for weak-IV inference. In canonical
coordinates the null score has law P independent of the conditioning
statistic. Its law Q may depend arbitrarily on first-stage strength. -/
theorem conditionalRejectionSize {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (Q : Measure T) [IsProbabilityMeasure Q]
    (reject : Set (T × S)) (meas : MeasurableSet reject) (α : ENNReal)
    (calibrated : ∀ᵐ t ∂Q, P (Prod.mk t ⁻¹' reject) = α) :
    (Q.prod P) reject = α := by
  rw [Measure.prod_apply meas, lintegral_congr_ae calibrated]
  simp
end EconometricsGuide.Instruments
namespace EconometricsGuide.Instruments
/-- Canonical one-endogenous-regressor CLR rejection region. Here t is the
squared first-stage norm, a is the squared parallel score, and b is the
squared orthogonal score. At t=0 any unit direction can be used. -/
theorem clrRejectionRegion (a b t c : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : 0 < c) :
    c < (a+b-t + Real.sqrt ((a+b-t)^2+4*t*a))/2 ↔
      c < a + c/(c+t)*b := by
  let d := a+b-t
  let r := Real.sqrt (d^2+4*t*a)
  have hr : r^2 = d^2+4*t*a := Real.sq_sqrt (by positivity)
  have hroot : d ≤ r := by
    have h := Real.sqrt_le_sqrt (show d^2 ≤ d^2+4*t*a by nlinarith)
    exact (le_abs_self d).trans (by simpa [r,Real.sqrt_sq_eq_abs] using h)
  have factor : (2*c-d+r)*(r+d-2*c) = 4*(t*a+c*d-c^2) := by nlinarith [hr]
  have pos : 0 < 2*c-d+r := by linarith
  have den : 0 < c+t := by linarith
  change c < (d+r)/2 ↔ _
  rw [show c/(c+t)*b = c*b/(c+t) by ring, ← sub_lt_iff_lt_add', lt_div_iff₀ den]
  constructor
  · intro h
    have hprod := mul_pos pos (show 0 < r+d-2*c by rw [sub_pos,add_comm r d,mul_comm]; exact (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp h)
    rw [factor] at hprod
    dsimp [d] at hprod
    nlinarith
  · intro h
    have hprod : 0 < (2*c-d+r)*(r+d-2*c) := by rw [factor]; dsimp [d]; nlinarith
    have := pos_of_mul_pos_right hprod pos.le
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    simpa only [mul_comm c,add_comm d r] using sub_pos.mp this
end EconometricsGuide.Instruments
open MeasureTheory Set
namespace EconometricsGuide.Instruments
/-- At fixed first-stage norm the CLR tail is a one-dimensional integral.
P is the parallel score law and Q the independent orthogonal squared-norm law. -/
theorem clrConditionalTail (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t c : ℝ) (ht : 0 ≤ t) (hc : 0 < c) :
    (Q.prod P) {p : ℝ × ℝ | c < (p.2^2+p.1-t +
      Real.sqrt ((p.2^2+p.1-t)^2+4*t*p.2^2))/2} =
      ∫⁻ b, P {s : ℝ | c - c/(c+t)*b < s^2} ∂Q := by
  rw [Measure.prod_apply (measurableSet_lt measurable_const (by fun_prop))]
  apply lintegral_congr
  intro b
  congr 1
  ext s
  change (c < (s^2+b-t+Real.sqrt ((s^2+b-t)^2+4*t*s^2))/2) ↔ _
  rw [clrRejectionRegion _ _ _ _ (sq_nonneg _) ht hc]
  change c < s^2+c/(c+t)*b ↔ c-c/(c+t)*b < s^2
  exact sub_lt_iff_lt_add.symm
end EconometricsGuide.Instruments
open MeasureTheory Set
namespace EconometricsGuide.Instruments
/-- No ties at a positive CLR cutoff under an atomless parallel score.
Each section at a fixed orthogonal squared norm contains at most two scores. -/
theorem clrNoPositiveAtom (P Q : Measure ℝ) [IsProbabilityMeasure P] [CLRNullSingleton P]
    [IsProbabilityMeasure Q] (t c : ℝ) (ht : 0 ≤ t) (hc : 0 < c) :
    (Q.prod P) {p : ℝ × ℝ | (p.2^2+p.1-t +
      Real.sqrt ((p.2^2+p.1-t)^2+4*t*p.2^2))/2 = c} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
  apply le_antisymm _ bot_le
  apply le_trans (lintegral_mono fun b => ?_) (show (∫⁻ _ : ℝ, (0 : ENNReal) ∂Q) ≤ 0 by simp)
  let k := c-c*b/(c+t)
  apply le_trans (measure_mono (t := ({Real.sqrt k,-Real.sqrt k} : Set ℝ)) ?_) (le_of_eq (((Set.finite_singleton _).insert _).measure_zero P))
  intro s h
  change (s^2+b-t+Real.sqrt ((s^2+b-t)^2+4*t*s^2))/2 = c at h
  have root := Real.sq_sqrt (show 0 ≤ (s^2+b-t)^2+4*t*s^2 by positivity)
  have eqr : Real.sqrt ((s^2+b-t)^2+4*t*s^2) = 2*c-(s^2+b-t) := by linarith only [h]
  rw [eqr] at root
  have sq : s^2 = k := by
    dsimp [k]
    field_simp [show c+t ≠ 0 by linarith]
    nlinarith only [root]
  have eqabs : |s| = Real.sqrt k := by rw [← sq,Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with hs | hs
  · exact Or.inl (by simpa [abs_of_nonneg hs] using eqabs)
  · apply Or.inr
    change s = -Real.sqrt k
    rw [← eqabs,abs_of_nonpos hs,neg_neg]
end EconometricsGuide.Instruments
open MeasureTheory Set
namespace EconometricsGuide.Instruments
/-- In canonical coordinates the CLR statistic lies between the parallel
squared score and the total squared score at every first-stage strength. -/
theorem clrScoreBounds (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    let r := (a+b-t+Real.sqrt ((a+b-t)^2+4*t*a))/2
    a ≤ r ∧ r ≤ a+b := by
  intro r
  have rad : 0 ≤ (a+b-t)^2+4*t*a := by positivity
  have root := Real.sq_sqrt rad
  have nonneg := Real.sqrt_nonneg ((a+b-t)^2+4*t*a)
  have lower : a-b+t ≤ Real.sqrt ((a+b-t)^2+4*t*a) := by
    by_contra! h
    have hsq := mul_self_lt_mul_self nonneg h
    nlinarith [mul_nonneg ha hb]
  have upper : Real.sqrt ((a+b-t)^2+4*t*a) ≤ a+b+t := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (show 0 ≤ a+b+t by positivity) h
    nlinarith [mul_nonneg ht hb]
  dsimp [r]
  constructor <;> linarith only [lower,upper]
/-- In particular, the conditional null rejection probability at cutoff zero
is one for any nonnegative orthogonal squared norm and atomless parallel score. -/
theorem clrPositiveAlmostSurely (P Q : Measure ℝ) [IsProbabilityMeasure P] [CLRNullSingleton P]
    [IsProbabilityMeasure Q] (t : ℝ) (ht : 0 ≤ t) (hq : ∀ᵐ b ∂Q, 0 ≤ b) :
    ∀ᵐ p ∂Q.prod P, 0 < (p.2^2+p.1-t+Real.sqrt ((p.2^2+p.1-t)^2+4*t*p.2^2))/2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (by fun_prop))).2
  filter_upwards [hq] with b hb
  filter_upwards [show ∀ᵐ s ∂P, s ≠ (0:ℝ) by rw [ae_iff]; simpa using (measure_singleton (μ := P) (0:ℝ))] with s hs
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hs) (clrScoreBounds (s^2) b t (sq_nonneg _) hb ht).1
end EconometricsGuide.Instruments
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace EconometricsGuide.Instruments
/-- Exact upper-tail calibration for a positive statistic with an atomless
law. Its continuous distribution function attains every interior level. -/
theorem positiveCriticalValue (μ : Measure ℝ) [IsProbabilityMeasure μ] [CLRNullSingleton μ]
    (positive : μ (Iic 0) = 0) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c > 0, μ.real (Ioi c) = α := by
  have cont : Continuous (cdf μ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim,(cdf μ).rightLim_eq]
    have h := (cdf μ).measure_singleton x
    rw [measure_cdf,measure_singleton] at h
    have le := ENNReal.ofReal_eq_zero.mp h.symm
    exact le_antisymm ((cdf μ).mono.leftLim_le (le_refl x)) (by linarith)
  have start : cdf μ 0 = 0 := by simp [cdf_eq_real,Measure.real,positive]
  obtain ⟨b,bpos,high⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_cdf_atTop μ).eventually_const_lt (show 1-α < 1 by linarith))).exists
  obtain ⟨c,hc,hval⟩ := intermediate_value_Icc bpos.le cont.continuousOn
    (show 1-α ∈ Icc (cdf μ 0) (cdf μ b) from ⟨by rw [start]; linarith,high.le⟩)
  refine ⟨c,lt_of_le_of_ne hc.1 (fun eq => by subst c; rw [start] at hval; linarith),?_⟩
  have total := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := c))
  rw [compl_Iic,show μ.real univ = 1 by simp [Measure.real],← cdf_eq_real,hval] at total
  linarith
/-- Every fixed first-stage norm admits a positive exactly calibrated CLR
critical value, including when the observed norm is zero. -/
theorem clrConditionalCriticalValue (P Q : Measure ℝ) [IsProbabilityMeasure P] [CLRNullSingleton P]
    [IsProbabilityMeasure Q] (t : ℝ) (ht : 0 ≤ t) (hq : ∀ᵐ b ∂Q, 0 ≤ b)
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c > 0, (Q.prod P).real {p : ℝ × ℝ | c < (p.2^2+p.1-t+
      Real.sqrt ((p.2^2+p.1-t)^2+4*t*p.2^2))/2} = α := by
  let L := fun p : ℝ × ℝ => (p.2^2+p.1-t+Real.sqrt ((p.2^2+p.1-t)^2+4*t*p.2^2))/2
  have m : Measurable L := by dsimp [L]; fun_prop
  let μ := (Q.prod P).map L
  haveI : IsProbabilityMeasure μ := by first | exact isProbabilityMeasure_map m.aemeasurable | (dsimp [μ]; infer_instance)
  have pos : μ (Iic 0) = 0 := by
    rw [show μ = _ from rfl,Measure.map_apply m measurableSet_Iic]
    exact (ae_iff.mp (clrPositiveAlmostSurely P Q t ht hq)) |> fun h => by simpa only [L,Set.preimage,Set.Iic,Set.mem_setOf_eq,not_lt] using h
  haveI : CLRNullSingleton μ := ⟨fun c => by
    by_cases hc : 0 < c
    · rw [show μ = _ from rfl,Measure.map_apply m (measurableSet_singleton c)]
      exact clrNoPositiveAtom P Q t c ht hc
    · exact measure_mono_null (singleton_subset_iff.mpr (show c ∈ Iic (0:ℝ) from le_of_not_gt hc)) pos⟩
  obtain ⟨c,hc,h⟩ := positiveCriticalValue μ pos α ha hb
  exact ⟨c,hc,by unfold Measure.real at h ⊢; rw [show μ = _ from rfl,Measure.map_apply m measurableSet_Ioi] at h; exact h⟩
end EconometricsGuide.Instruments
open MeasureTheory Set
namespace EconometricsGuide.Instruments
/-- Conditional likelihood-ratio statistic in squared score coordinates. -/
noncomputable def clrStatistic (a b t : ℝ) : ℝ :=
  (a+b-t+Real.sqrt ((a+b-t)^2+4*t*a))/2
/-- Holding both score components fixed, increasing the squared first-stage
norm decreases the statistic weakly, including at the zero-strength endpoint. -/
theorem clrStatisticAntitone (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AntitoneOn (clrStatistic a b) (Ici 0) := by
  intro t ht u hu htu
  change 0 ≤ t at ht
  change 0 ≤ u at hu
  by_contra! h
  obtain ⟨c,hlo,hhi⟩ := exists_between h
  have hc : 0 < c := lt_of_le_of_lt (ha.trans (clrScoreBounds a b t ha hb ht).1) hlo
  have large := (clrRejectionRegion a b u c ha hu hc).1 hhi
  have order : c/(c+u) ≤ c/(c+t) :=
    div_le_div_of_nonneg_left hc.le (by linarith) (by linarith)
  have small := (clrRejectionRegion a b t c ha ht hc).2
    (large.trans_le (by linarith only [mul_le_mul_of_nonneg_right order hb]))
  exact (not_lt_of_ge hlo.le) small
/-- Conditional rejection probabilities at a common cutoff inherit the
pointwise ordering after integrating out the independent null scores. -/
theorem clrTailAntitone (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hq : ∀ᵐ b ∂Q, 0 ≤ b) (c : ℝ) :
    AntitoneOn (fun t => (Q.prod P) {p : ℝ × ℝ | c < clrStatistic (p.2^2) p.1 t}) (Ici 0) := by
  intro t ht u hu htu
  apply measure_mono_ae
  have nonneg : ∀ᵐ p : ℝ × ℝ ∂Q.prod P, 0 ≤ p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).2
    exact hq.mono fun b hb => ae_of_all _ fun _ => hb
  filter_upwards [nonneg] with p hp
  exact fun h => lt_of_lt_of_le h (clrStatisticAntitone _ _ (sq_nonneg _) hp ht hu htu)
/-- Select the smallest nonnegative cutoff attaining the target tail. This
resolves flat portions without assuming uniqueness of the quantile. -/
theorem measurableCriticalCurve (tail : ℝ → ℝ → ℝ) (α : ℝ)
    (cont : ∀ t, Continuous (tail t)) (down : ∀ t, Antitone (tail t))
    (strength : ∀ c, Antitone (fun t => tail t c))
    (attain : ∀ t, ∃ c ≥ 0, tail t c = α) :
    ∃ k : ℝ → ℝ, Measurable k ∧ Antitone k ∧ ∀ t, 0 ≤ k t ∧ tail t (k t) = α := by
  let S := fun t => Ici (0:ℝ) ∩ {c | tail t c ≤ α}
  have nonempty (t) : (S t).Nonempty := by
    obtain ⟨c,hc,e⟩ := attain t
    exact ⟨c,hc,e.le⟩
  have bounded (t) : BddBelow (S t) := ⟨0,fun _ h => h.1⟩
  have closed (t) : IsClosed (S t) := isClosed_Ici.inter (isClosed_le (cont t) continuous_const)
  let k := fun t => sInf (S t)
  have order : Antitone k := by
    intro t u htu
    apply le_csInf (nonempty t)
    intro c hc
    exact csInf_le (bounded u) ⟨hc.1,(strength c htu).trans hc.2⟩
  refine ⟨k,order.measurable,order,?_⟩
  intro t
  have hk := (closed t).csInf_mem (nonempty t) (bounded t)
  obtain ⟨c,hc,e⟩ := attain t
  exact ⟨hk.1,le_antisymm hk.2 (e ▸ down t (csInf_le (bounded t) (show c ∈ S t from ⟨hc,e.le⟩)))⟩
end EconometricsGuide.Instruments
open MeasureTheory Set ProbabilityTheory Filter Topology
namespace EconometricsGuide.Instruments
private theorem continuousClrTail (P Q : Measure ℝ) [IsProbabilityMeasure P] [CLRNullSingleton P]
    [IsProbabilityMeasure Q] (t : ℝ) (ht : 0 ≤ t) (hq : ∀ᵐ b ∂Q, 0 ≤ b) :
    Continuous (fun c => (Q.prod P).real {p : ℝ × ℝ | c < clrStatistic (p.2^2) p.1 t}) := by
  let L := fun p : ℝ × ℝ => (p.2^2+p.1-t+Real.sqrt ((p.2^2+p.1-t)^2+4*t*p.2^2))/2
  have m : Measurable L := by dsimp [L]; fun_prop
  let μ := (Q.prod P).map L
  haveI : IsProbabilityMeasure μ := by first | exact isProbabilityMeasure_map m.aemeasurable | (dsimp [μ]; infer_instance)
  have pos : μ (Iic 0) = 0 := by
    rw [show μ = _ from rfl,Measure.map_apply m measurableSet_Iic]
    exact (ae_iff.mp (clrPositiveAlmostSurely P Q t ht hq)) |> fun h => by simpa only [L,Set.preimage,Set.Iic,Set.mem_setOf_eq,not_lt] using h
  haveI : CLRNullSingleton μ := ⟨fun c => by
    by_cases hc : 0 < c
    · rw [show μ = _ from rfl,Measure.map_apply m (measurableSet_singleton c)]
      exact clrNoPositiveAtom P Q t c ht hc
    · exact measure_mono_null (singleton_subset_iff.mpr (show c ∈ Iic (0:ℝ) from le_of_not_gt hc)) pos⟩
  have cont : Continuous (cdf μ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim,(cdf μ).rightLim_eq]
    have h := (cdf μ).measure_singleton x
    rw [measure_cdf,measure_singleton] at h
    have le := ENNReal.ofReal_eq_zero.mp h.symm
    exact le_antisymm ((cdf μ).mono.leftLim_le (le_refl x)) (by linarith)
  have eqn (c : ℝ) : (Q.prod P).real {p : ℝ × ℝ | c < clrStatistic (p.2^2) p.1 t} = 1-cdf μ c := by
    have total := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := c))
    rw [compl_Iic,show μ.real univ = 1 by simp [Measure.real],← cdf_eq_real] at total
    have h : μ.real (Ioi c) = 1-cdf μ c := by linarith
    unfold Measure.real at h ⊢
    rw [show μ = _ from rfl,Measure.map_apply m measurableSet_Ioi] at h
    exact h
  simp_rw [eqn]
  exact continuous_const.sub cont

/-- One measurable critical curve has exact size for every distribution of
the independent nonnegative first-stage squared norm in canonical coordinates. -/
theorem clrCalibratedCurve (P Q : Measure ℝ) [IsProbabilityMeasure P] [CLRNullSingleton P]
    [IsProbabilityMeasure Q] (hq : ∀ᵐ b ∂Q, 0 ≤ b) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ k : ℝ → ℝ, Measurable k ∧ Antitone k ∧
      ∀ t ≥ 0, (Q.prod P).real {p : ℝ × ℝ | k t < clrStatistic (p.2^2) p.1 t} = α := by
  let tail := fun t c => (Q.prod P).real {p : ℝ × ℝ | c < clrStatistic (p.2^2) p.1 (max 0 t)}
  have down (t) : Antitone (tail t) := fun _ _ h => measureReal_mono (fun _ h' => lt_of_le_of_lt h h')
  have strength (c) : Antitone (fun t => tail t c) := by
    intro t u h
    have ht : max 0 t ∈ Ici (0:ℝ) := le_max_left 0 t
    have hu : max 0 u ∈ Ici (0:ℝ) := le_max_left 0 u
    exact ENNReal.toReal_mono (measure_ne_top _ _) (clrTailAntitone P Q hq c ht hu (max_le_max_left 0 h))
  have attainable (t) : ∃ c ≥ 0, tail t c = α := by
    obtain ⟨c,hc,e⟩ := clrConditionalCriticalValue P Q (max 0 t) (le_max_left ..) hq α ha hb
    exact ⟨c,hc.le,e⟩
  obtain ⟨k,mk,order,cal⟩ := measurableCriticalCurve tail α
    (fun t => continuousClrTail P Q _ (le_max_left ..) hq) down strength attainable
  exact ⟨k,mk,order,fun t ht => by simpa [tail,max_eq_right ht] using (cal t).2⟩

/-- One measurable critical curve has exact size for every distribution of
the independent nonnegative first-stage squared norm in canonical coordinates. -/
theorem clrExactRandomStrength (P Q : Measure ℝ) [IsProbabilityMeasure P] [CLRNullSingleton P]
    [IsProbabilityMeasure Q] (hq : ∀ᵐ b ∂Q, 0 ≤ b) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ k : ℝ → ℝ, Measurable k ∧ Antitone k ∧
      ∀ (H : Measure ℝ) [IsProbabilityMeasure H], (∀ᵐ t ∂H, 0 ≤ t) →
      (H.prod (Q.prod P)).real {p : ℝ × ℝ × ℝ | k p.1 < clrStatistic (p.2.2^2) p.2.1 p.1} = α := by
  obtain ⟨k,mk,order,cal⟩ := clrCalibratedCurve P Q hq α ha hb
  refine ⟨k,mk,order,?_⟩
  intro H inst hH
  let reject := {p : ℝ × ℝ × ℝ | k p.1 < clrStatistic (p.2.2^2) p.2.1 p.1}
  have meas : MeasurableSet reject := measurableSet_lt (mk.comp measurable_fst) (by dsimp [clrStatistic]; fun_prop)
  have size := conditionalRejectionSize (Q.prod P) H reject meas (ENNReal.ofReal α) (by
    filter_upwards [hH] with t ht
    have e := congrArg ENNReal.ofReal (cal t ht)
    simpa [Measure.real,ENNReal.ofReal_toReal,measure_ne_top,reject] using e)
  exact (congrArg ENNReal.toReal size).trans (ENNReal.toReal_ofReal ha.le)
end EconometricsGuide.Instruments
