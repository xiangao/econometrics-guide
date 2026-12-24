import Mathlib.Probability.StrongLaw
open MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped Topology Classical
namespace EconometricsGuide.Survival

/-- Error propagation from the three unnormalized risk sums to the Cox
information. A positive lower bound on the fitted denominator avoids any
division by a vanishing risk fraction. The bound applies pointwise with
the same constants at every failure time. -/
theorem coxRiskRatioError (a b A B e M c : ℝ) (hc : 0 < c) (floor : c ≤ b)
    (pop : B ≠ 0) (num : |a-A| ≤ e) (den : |b-B| ≤ e) (size : |A/B| ≤ M) :
    |a/b-A/B| ≤ (1+M)*e/c := by
  have hb := hc.trans_le floor
  have he := (abs_nonneg (a-A)).trans num
  have hm := (abs_nonneg (A/B)).trans size
  have iden : a/b-A/B = ((a-A)-(A/B)*(b-B))/b := by field_simp [hb.ne',pop]; ring
  rw [iden,abs_div,abs_of_pos hb]
  have tri : |(a-A)-(A/B)*(b-B)| ≤ |a-A|+|(A/B)*(b-B)| := norm_sub_le (a-A) ((A/B)*(b-B))
  rw [abs_mul] at tri
  calc
    _ ≤ ((1+M)*e)/b := by
      apply div_le_div_of_nonneg_right _ hb.le
      exact tri.trans ((add_le_add num (mul_le_mul size den (abs_nonneg _) hm)).trans_eq (by ring))
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hc floor

theorem coxVarianceApproximation (a A m M e₁ e₂ K : ℝ)
    (second : |a-A| ≤ e₂) (first : |m-M| ≤ e₁) (fm : |m| ≤ K) (pm : |M| ≤ K) :
    |(a-m^2)-(A-M^2)| ≤ e₂+2*K*e₁ := by
  have iden : (a-m^2)-(A-M^2) = (a-A)-(m+M)*(m-M) := by ring
  rw [iden]
  have tri : |(a-A)-(m+M)*(m-M)| ≤ |a-A|+|(m+M)*(m-M)| := norm_sub_le (a-A) ((m+M)*(m-M))
  rw [abs_mul] at tri
  apply tri.trans (add_le_add second _)
  exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add fm pm).trans_eq (two_mul K).symm))
    first (abs_nonneg _) (by nlinarith [(abs_nonneg m).trans fm])

/-- Monotone empirical risk tails need only converge on rational endpoints.
Continuity of the population tail gives uniform convergence on compact
time horizons, even though the sample tails are step functions. -/
theorem riskTailUniform {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (mono : ∀ n, Antitone (F n))
    (cont : Continuous f) (point : ∀ q : ℚ, Tendsto (fun n => F n q) atTop (𝓝 (f q)))
    (K : Set ℝ) (compact : IsCompact K) : TendstoUniformlyOn F f atTop K := by
  apply (tendstoLocallyUniformly_iff_forall_isCompact.mp ?_) K compact
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he x
  have third : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := x)) (ε/3) third
  obtain ⟨a,ha,ax⟩ := exists_rat_btwn (show x-δ < x by linarith)
  obtain ⟨b,xb,hb⟩ := exists_rat_btwn (show x < x+δ by linarith)
  refine ⟨Ioo (a:ℝ) b,Ioo_mem_nhds ax xb,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (point a) _ third,
    Metric.tendsto_nhds.mp (point b) _ third] with n na nb
  intro y hy
  have close (u : ℝ) (hu : x-δ < u ∧ u < x+δ) : |f u-f x| < ε/3 := by
    apply near
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2]
  have ca := abs_lt.mp (close a ⟨ha,by linarith⟩)
  have cb := abs_lt.mp (close b ⟨by linarith,hb⟩)
  have cy := abs_lt.mp (close y ⟨ha.trans hy.1,hy.2.trans hb⟩)
  rw [Real.dist_eq,abs_lt] at na nb ⊢
  constructor <;> linarith [(mono n) hy.1.le,(mono n) hy.2.le,ca.1,cb.2,cy.1,cy.2,na.2,nb.1,ca.2,cb.1]

/-- Subject-level uniform strong law for nonnegative weighted risk sums.
Integrability and continuity of the weighted population survival function
suffice; the threshold varies over the whole compact time horizon. -/
theorem empiricalWeightedRisk {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i l, i ≠ l → IndepFun (X i) (X l) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w : T → ℝ) (mt : Measurable time) (mw : Measurable w) (hw : ∀ z, 0 ≤ w z)
    (integ : Integrable (fun ω => w (X 0 ω)) P) :
    let term := fun t z => if t ≤ time z then w z else 0
    let pop := fun t => ∫ ω, term t (X 0 ω) ∂P
    Continuous pop → ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n t => (∑ i ∈ range n, term t (X i ω))/(n:ℝ)) pop atTop K := by
  classical
  intro term pop cont
  have meas (t : ℝ) : Measurable (term t) := mw.piecewise (measurableSet_le measurable_const mt) measurable_const
  have measX := (ident 0).aemeasurable_fst
  have hint (t : ℝ) : Integrable (fun ω => term t (X 0 ω)) P := by
    apply integ.mono' ((meas t).comp_aemeasurable measX).aestronglyMeasurable
    filter_upwards with ω
    dsimp [term]; split <;> simp [Real.norm_eq_abs,abs_of_nonneg,hw]
  have ll (q : ℚ) := strong_law_ae_real (fun i ω => term (q:ℝ) (X i ω)) (hint q)
    (fun i l h => (ind i l h).comp (meas _) (meas _)) (fun i => (ident i).comp (meas _))
  filter_upwards [ae_all_iff.mpr ll] with ω h
  apply riskTailUniform _ cont h
  intro n a b hab
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  dsimp [term]
  split_ifs <;> first | rfl | exact hw _ | rename_i h₁ h₂; exact False.elim (h₂ (hab.trans h₁))

/-- An integrable subject weight gives a continuous population risk tail
when exit times have no atoms. The weight may depend on exit time. -/
theorem riskTailContinuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (time w : Ω → ℝ) (mt : AEMeasurable time P) (iw : Integrable w P)
    (atom : ∀ t, ∀ᵐ ω ∂P, time ω ≠ t) :
    Continuous (fun t : ℝ => ∫ ω, if t ≤ time ω then w ω else 0 ∂P) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖w ω‖) ?_ ?_ iw.norm ?_
  · apply Eventually.of_forall
    intro r
    exact (iw.aemeasurable.indicator₀ (s := {ω | r ≤ time ω}) (nullMeasurableSet_le aemeasurable_const mt)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro r
    filter_upwards with ω
    split_ifs <;> simp
  · filter_upwards [atom t] with ω hw
    rcases lt_or_gt_of_ne hw with h | h
    · apply tendsto_const_nhds.congr'
      filter_upwards [lt_mem_nhds h] with r hr
      simp [not_le.mpr h,not_le.mpr hr]
    · apply tendsto_const_nhds.congr'
      filter_upwards [gt_mem_nhds h] with r hr
      simp [h.le,hr.le]

/-- Uniform strong law for signed Cox risk sums on compact time horizons.
Splitting the weight restores monotonicity separately for its two parts. -/
theorem empiricalSignedRisk {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (iw : Integrable (fun ω => w (X 0 ω)) P) (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let term := fun t z => if t ≤ time z then w z else 0
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n t => (∑ i ∈ range n, term t (X i ω))/(n:ℝ))
        (fun t => ∫ ω, term t (X 0 ω) ∂P) atTop K := by
  intro term
  let p := fun z => max (w z) 0
  let m := fun z => max (-w z) 0
  have ip : Integrable (fun ω => p (X 0 ω)) P := iw.pos_part
  have im : Integrable (fun ω => m (X 0 ω)) P := iw.neg.pos_part
  have tx := mt.comp_aemeasurable (ident 0).aemeasurable_fst
  have pos := empiricalWeightedRisk P X ind ident time p mt (mw.max measurable_const)
    (fun z => le_max_right _ _) ip (riskTailContinuous P _ _ tx ip atom)
  have neg := empiricalWeightedRisk P X ind ident time m mt (mw.neg.max measurable_const)
    (fun z => le_max_right _ _) im (riskTailContinuous P _ _ tx im atom)
  let tail := fun (f : T → ℝ) t z => if t ≤ time z then f z else 0
  have split (t z) : term t z = tail p t z-tail m t z := by
    dsimp [term,tail,p,m]
    split_ifs <;> simp <;> rcases le_total (w z) 0 with h|h <;> simp [max_def,h] <;> split_ifs <;> linarith
  have it (f : T → ℝ) (hi : Integrable (fun ω => f (X 0 ω)) P) (t : ℝ) :
      Integrable (fun ω => tail f t (X 0 ω)) P := by
    apply hi.norm.mono' (hi.aemeasurable.indicator₀ (s := {ω | t ≤ time (X 0 ω)})
      (nullMeasurableSet_le aemeasurable_const tx)).aestronglyMeasurable
    filter_upwards with ω
    by_cases h : t ≤ time (X 0 ω) <;> simp [h]
  filter_upwards [pos,neg] with ω hp hm
  intro K hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hp K hk)) (ε/2) (by positivity),
    (Metric.tendstoUniformlyOn_iff.mp (hm K hk)) (ε/2) (by positivity)] with n h₁ h₂
  intro t ht
  simp_rw [split]
  rw [sum_sub_distrib,sub_div,integral_sub (it p ip t) (it m im t)]
  have h := h₁ t ht
  have g := h₂ t ht
  dsimp only [tail] at *
  rw [Real.dist_eq,abs_lt] at h g ⊢
  constructor <;> linarith [h.1,h.2,g.1,g.2]

/-- Uniform convergence of the three raw risk sums gives uniform convergence
of the empirical risk-weighted variance on the follow-up horizon. -/
theorem coxRiskVarianceUniform (S : Set ℝ) (s : ℕ → ℕ → ℝ → ℝ) (p : ℕ → ℝ → ℝ)
    (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (raw : ∀ k ≤ 2, TendstoUniformlyOn (s k) (p k) atTop S)
    (floor : ∀ t ∈ S, 2*c ≤ p 0 t)
    (bound : ∀ t ∈ S, |p 1 t/p 0 t| ≤ K ∧ |p 2 t/p 0 t| ≤ K^2) :
    TendstoUniformlyOn (fun n t => s 2 n t/s 0 n t-(s 1 n t/s 0 n t)^2)
      (fun t => p 2 t/p 0 t-(p 1 t/p 0 t)^2) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  let B := 1+K+K^2
  let C := (1+2*(K+1))*B/c
  have bp : 0 < B := by dsimp [B]; positivity
  have cp : 0 < C := by dsimp [C]; positivity
  let δ := min c (min (c/B) (ε/(2*C)))
  have dp : 0 < δ := lt_min hc (lt_min (div_pos hc bp) (by positivity))
  have close k (h : k ≤ 2) := (Metric.tendstoUniformlyOn_iff.1 (raw k h)) δ dp
  filter_upwards [close 0 (by decide),close 1 (by decide),close 2 (by decide)] with n h0 h1 h2
  intro t ht
  have cv k (h : dist (p k t) (s k n t) < δ) : |s k n t-p k t| ≤ δ := by
    rw [dist_comm,Real.dist_eq] at h
    exact h.le
  have d0 := cv 0 (h0 t ht)
  have low : c ≤ s 0 n t := by
    have := (abs_le.mp d0).1
    linarith [floor t ht,show δ ≤ c from min_le_left _ _]
  have nz : p 0 t ≠ 0 := by linarith [floor t ht]
  have ratio k M (num : |s k n t-p k t| ≤ δ) (size : |p k t/p 0 t| ≤ M) (hM : 1+M ≤ B) :
      |s k n t/s 0 n t-p k t/p 0 t| ≤ B*δ/c :=
    (coxRiskRatioError _ _ _ _ δ M c hc low nz num d0 size).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM dp.le) hc.le)
  have f := ratio 1 K (cv 1 (h1 t ht)) (bound t ht).1 (by dsimp [B]; nlinarith [sq_nonneg K])
  have g := ratio 2 (K^2) (cv 2 (h2 t ht)) (bound t ht).2 (by dsimp [B]; linarith)
  have one : B*δ/c ≤ 1 := by
    apply (div_le_iff₀ hc).2
    have h := (le_div_iff₀ bp).1 (show δ ≤ c/B from (min_le_right _ _).trans (min_le_left _ _))
    linarith
  have emp : |s 1 n t/s 0 n t| ≤ K+1 := by
    linarith [abs_sub_abs_le_abs_sub (s 1 n t/s 0 n t) (p 1 t/p 0 t), (bound t ht).1]
  have err := coxVarianceApproximation _ _ _ _ _ _ (K+1) g f emp ((bound t ht).1.trans (by linarith))
  rw [dist_comm,Real.dist_eq]
  apply err.trans_lt
  have dε := (le_div_iff₀ (by positivity : 0 < 2*C)).1
    (show δ ≤ ε/(2*C) from (min_le_right _ _).trans (min_le_right _ _))
  change δ*(2*((1+2*(K+1))*B/c)) ≤ ε at dε
  ring_nf at dε ⊢
  linarith only [he,dε]

/-- Uniform strong consistency of the empirical Cox risk variance for
atomless exit times on a compact horizon with positive population risk. -/
theorem sampledCoxVarianceUniform {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w v : T → ℝ) (mt : Measurable time) (mw : Measurable w) (mv : Measurable v)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let W := fun (k : ℕ) z => w z*(v z)^k
    let Y := fun k t z => if t ≤ time z then W k z else 0
    let p := fun k t => ∫ ω, Y k t (X 0 ω) ∂P
    let s := fun k (n : ℕ) ω t => (∑ i ∈ range n, Y k t (X i ω))/(n:ℝ)
    (∀ k ≤ 2, Integrable (fun ω => W k (X 0 ω)) P) →
    (∀ t ∈ S, 2*c ≤ p 0 t) → (∀ t ∈ S, |p 1 t/p 0 t| ≤ K ∧ |p 2 t/p 0 t| ≤ K^2) →
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t => s 2 n ω t/s 0 n ω t-(s 1 n ω t/s 0 n ω t)^2)
      (fun t => p 2 t/p 0 t-(p 1 t/p 0 t)^2) atTop S := by
  intro W Y p s iw floor bound
  have raw k (h : k ≤ 2) := empiricalSignedRisk P X ind ident time (W k) mt
    (mw.mul (mv.pow_const k)) (iw k h) atom
  filter_upwards [raw 0 (by decide),raw 1 (by decide),raw 2 (by decide)] with ω h0 h1 h2
  apply coxRiskVarianceUniform S (fun k n => s k n ω) p c K hc hk _ floor bound
  intro k h
  interval_cases k
  · exact h0 S compact
  · exact h1 S compact
  · exact h2 S compact

/-- Strong law for sample Cox information summed over observed failures. -/
theorem sampledCoxInformationLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w v : T → ℝ) (mt : Measurable time) (mw : Measurable w) (mv : Measurable v)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let W := fun (k : ℕ) z => w z*(v z)^k
    let Y := fun k t z => if t ≤ time z then W k z else 0
    let p := fun k t => ∫ ω, Y k t (X 0 ω) ∂P
    let s := fun k (n : ℕ) ω t => (∑ i ∈ range n, Y k t (X i ω))/(n:ℝ)
    let V := fun t => p 2 t/p 0 t-(p 1 t/p 0 t)^2
    let U := fun n ω t => s 2 n ω t/s 0 n ω t-(s 1 n ω t/s 0 n ω t)^2
    (∀ k ≤ 2, Integrable (fun ω => W k (X 0 ω)) P) →
    (∀ t ∈ S, 2*c ≤ p 0 t) → (∀ t ∈ S, |p 1 t/p 0 t| ≤ K ∧ |p 2 t/p 0 t| ≤ K^2) →
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => (∑ i ∈ range n,
      A.indicator (fun z => U n ω (time z)) (X i ω))/(n:ℝ)) atTop
      (𝓝 (∫ ω, A.indicator (fun z => V (time z)) (X 0 ω) ∂P)) := by
  intro W Y p s V U iw floor bound
  let f := A.indicator (fun z => V (time z))
  have mp k (h : k ≤ 2) : Measurable (p k) :=
    (riskTailContinuous P (fun ω => time (X 0 ω)) _ (mt.comp_aemeasurable (ident 0).aemeasurable_fst)
      (iw k h) atom).measurable
  have mV : Measurable V := ((mp 2 le_rfl).div (mp 0 (by decide))).sub
    (((mp 1 (by decide)).div (mp 0 (by decide))).pow_const 2)
  have mf : Measurable f := (mV.comp mt).indicator ma
  have fi : Integrable (fun ω => f (X 0 ω)) P := by
    apply (integrable_const (μ := P) (K^2+K^2)).mono'
      (mf.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    change ‖f (X 0 ω)‖ ≤ _
    by_cases h : X 0 ω ∈ A
    · rw [show f (X 0 ω) = V (time (X 0 ω)) from indicator_of_mem h _]
      obtain ⟨b₁,b₂⟩ := bound _ (horizon _ h)
      apply (norm_sub_le _ _).trans (add_le_add b₂ ?_)
      change |(_ : ℝ)^2| ≤ K^2
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) b₁ 2
    · simp [f,h,add_nonneg (sq_nonneg K) (sq_nonneg K)]
  have ll := strong_law_ae_real (fun i ω => f (X i ω)) fi
    (fun i j h => (ind i j h).comp mf mf) (fun i => (ident i).comp mf)
  have raw := sampledCoxVarianceUniform P X ind ident time w v mt mw mv S compact c K hc hk atom iw floor bound
  filter_upwards [ll,raw] with ω oracle uniform
  let D := fun n i => A.indicator (fun z => U n ω (time z)) (X i ω)-f (X i ω)
  have err : Tendsto (fun (n : ℕ) => (∑ i ∈ range n, D n i)/(n:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 uniform) (ε/2) (by positivity),
      eventually_gt_atTop (0:ℕ)] with n hu hn
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos np,div_lt_iff₀ np]
    apply (abs_sum_le_sum_abs _ _).trans_lt
    calc
      _ ≤ ∑ _i ∈ range n, ε/2 := sum_le_sum fun i _ => by
        by_cases hi : X i ω ∈ A
        · have hit := hu _ (horizon _ hi)
          change dist (V _) (U n ω _) < ε/2 at hit
          rw [dist_comm,Real.dist_eq] at hit
          simpa [D,f,hi] using hit.le
        · simp [D,f,hi]; positivity
      _ < _ := by simp; nlinarith
  simpa only [D,sum_sub_distrib,sub_div,sub_add_cancel,zero_add] using err.add oracle

/-- Strong law for the observed Cox score at a fixed candidate weight. -/
theorem sampledCoxScoreLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w v : T → ℝ) (mt : Measurable time) (mw : Measurable w) (mv : Measurable v)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (vb : ∀ z ∈ A, |v z| ≤ K)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let W := fun (k : ℕ) z => w z*(v z)^k
    let Y := fun k t z => if t ≤ time z then W k z else 0
    let p := fun k t => ∫ ω, Y k t (X 0 ω) ∂P
    let s := fun k (n : ℕ) ω t => (∑ i ∈ range n, Y k t (X i ω))/(n:ℝ)
    let V := fun t => p 1 t/p 0 t
    let U := fun n ω t => s 1 n ω t/s 0 n ω t
    (∀ k ≤ 1, Integrable (fun ω => W k (X 0 ω)) P) →
    (∀ t ∈ S, 2*c ≤ p 0 t) → (∀ t ∈ S, |p 1 t/p 0 t| ≤ K) →
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => (∑ i ∈ range n,
      A.indicator (fun z => v z-U n ω (time z)) (X i ω))/(n:ℝ)) atTop
      (𝓝 (∫ ω, A.indicator (fun z => v z-V (time z)) (X 0 ω) ∂P)) := by
  intro W Y p s V U iw floor bound
  let f := A.indicator (fun z => v z-V (time z))
  have mp k (h : k ≤ 1) : Measurable (p k) :=
    (riskTailContinuous P (fun ω => time (X 0 ω)) _ (mt.comp_aemeasurable (ident 0).aemeasurable_fst)
      (iw k h) atom).measurable
  have mV : Measurable V := (mp 1 le_rfl).div (mp 0 (by decide))
  have mf : Measurable f := (mv.sub (mV.comp mt)).indicator ma
  have fi : Integrable (fun ω => f (X 0 ω)) P := by
    apply (integrable_const (μ := P) (K+K)).mono'
      (mf.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    change ‖f (X 0 ω)‖ ≤ _
    by_cases h : X 0 ω ∈ A
    · rw [show f (X 0 ω) = v (X 0 ω)-V (time (X 0 ω)) from indicator_of_mem h _]
      exact (norm_sub_le _ _).trans (add_le_add (vb _ h) (bound _ (horizon _ h)))
    · simp [f,h,hk]
  have ll := strong_law_ae_real (fun i ω => f (X i ω)) fi
    (fun i j h => (ind i j h).comp mf mf) (fun i => (ident i).comp mf)
  have raw k (h : k ≤ 1) := empiricalSignedRisk P X ind ident time (W k) mt
    (mw.mul (mv.pow_const k)) (iw k h) atom
  filter_upwards [ll,raw 0 (by decide),raw 1 le_rfl] with ω oracle h0 h1
  have uniform : TendstoUniformlyOn (fun n => U n ω) V atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    let δ := min c (ε*c/(2*(1+K)))
    have dp : 0 < δ := lt_min hc (by positivity)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (h0 S compact)) δ dp,
      (Metric.tendstoUniformlyOn_iff.1 (h1 S compact)) δ dp] with n g0 g1
    intro t ht
    have close k (h : dist (p k t) (s k n ω t) < δ) : |s k n ω t-p k t| ≤ δ := by
      rw [dist_comm,Real.dist_eq] at h
      exact h.le
    have d0 := close 0 (g0 t ht)
    have low : c ≤ s 0 n ω t := by linarith [(abs_le.mp d0).1, floor t ht, show δ ≤ c from min_le_left _ _]
    have h := coxRiskRatioError _ _ _ _ δ K c hc low (by linarith [floor t ht] : p 0 t ≠ 0)
      (close 1 (g1 t ht)) d0 (bound t ht)
    rw [dist_comm,Real.dist_eq]
    apply h.trans_lt
    apply (div_lt_iff₀ hc).2
    have hδ := (le_div_iff₀ (by positivity : 0 < 2*(1+K))).1
      (show δ ≤ ε*c/(2*(1+K)) from min_le_right _ _)
    nlinarith [mul_pos he hc]
  let D := fun n i => A.indicator (fun z => v z-U n ω (time z)) (X i ω)-f (X i ω)
  have err : Tendsto (fun (n : ℕ) => (∑ i ∈ range n, D n i)/(n:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 uniform) (ε/2) (by positivity),
      eventually_gt_atTop (0:ℕ)] with n hu hn
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos np,div_lt_iff₀ np]
    apply (abs_sum_le_sum_abs _ _).trans_lt
    calc
      _ ≤ ∑ _i ∈ range n, ε/2 := sum_le_sum fun i _ => by
        by_cases hi : X i ω ∈ A
        · have hit := hu _ (horizon _ hi)
          change dist (V _) (U n ω _) < ε/2 at hit
          rw [dist_comm,Real.dist_eq] at hit
          simpa [D,f,hi,abs_sub_comm] using hit.le
        · simp [D,f,hi]; positivity
      _ < _ := by simp; nlinarith
  simpa only [D,sum_sub_distrib,sub_div,sub_add_cancel,zero_add] using err.add oracle
end EconometricsGuide.Survival
