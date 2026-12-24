import EconometricsLean.ScoreEstimator
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace EconometricsGuide.Linearization

/-- Chapter 2. An entry of the sample Hessian averaged over observations
and over the coefficient segment. -/
noncomputable def pathHessian {Ω : Type*} (h : ℕ → Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ t in (0:ℝ)..1, (∑ i ∈ range n, h i ω t) / n

/-- Deterministic bound: moving along a segment of length d changes its
averaged curvature by at most d times the average Lipschitz envelope. -/
theorem pathHessianBound {Ω : Type*} (h : ℕ → Ω → ℝ → ℝ) (L : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (d : ℝ)
    (hc : ∀ i ∈ range n, ContinuousOn (h i ω) (Set.uIcc 0 1))
    (bound : ∀ i ∈ range n, ∀ t ∈ Set.uIcc 0 1, |h i ω t - h i ω 0| ≤ L i ω*d) :
    |pathHessian h n ω - (∑ i ∈ range n, h i ω 0)/n| ≤ ((∑ i ∈ range n, L i ω)/n)*d := by
  let f := fun t => (∑ i ∈ range n, h i ω t)/(n:ℝ)
  have hf : IntervalIntegrable f volume 0 1 :=
    ((continuousOn_finset_sum _ hc).div_const _).intervalIntegrable
  have sub : pathHessian h n ω - f 0 = ∫ t in (0:ℝ)..1, f t - f 0 := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const]
    simp [pathHessian,f]
  change |pathHessian h n ω - f 0| ≤ _
  rw [sub]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun t => f t - f 0) (C := ((∑ i ∈ range n,L i ω)/n)*d) ?_) ?_
  swap
  · simp
  intro t ht
  change |(∑ i ∈ range n,h i ω t)/n - (∑ i ∈ range n,h i ω 0)/n| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← sum_sub_distrib]
  calc
    _ ≤ (∑ i ∈ range n, L i ω*d)/(n:ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi =>
        bound i hi t (Set.uIoc_subset_uIcc ht))
    _ = _ := by rw [← sum_mul]; ring

/-- Chapter 2. An integrable Hessian at the target and an integrable local
Lipschitz envelope give the path Hessian LLN for a consistent estimator.
Pairwise independence and identical marginal laws are needed across dates
for each of these two quantities; the estimator may use the same data. -/
theorem pathHessianLLN {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → Ω → E → ℝ) (L : ℕ → Ω → ℝ) (est : ℕ → Ω → E) (θ : E)
    (radius : ℝ) (positive : 0 < radius)
    (consistent : TendstoInMeasure μ est atTop (fun _ => θ))
    (LL : ∀ᵐ ω ∂μ, ∀ i x, ‖x-θ‖ ≤ radius →
      |h i ω x - h i ω θ| ≤ L i ω * ‖x-θ‖)
    (nonneg : ∀ i ω, 0 ≤ L i ω)
    (cont : ∀ i ω, Continuous (h i ω))
    (hi : Integrable (fun ω => h 0 ω θ) μ) (li : Integrable (L 0) μ)
    (hind : ∀ s t, s ≠ t → IndepFun (fun ω => h s ω θ) (fun ω => h t ω θ) μ)
    (lind : ∀ s t, s ≠ t → IndepFun (L s) (L t) μ)
    (hd : ∀ t, IdentDistrib (fun ω => h t ω θ) (fun ω => h 0 ω θ) μ μ)
    (ld : ∀ t, IdentDistrib (L t) (L 0) μ μ)
    (meas : ∀ n, AEStronglyMeasurable (fun ω => pathHessian
      (fun i w t => h i w (θ+t • (est n w-θ))) n ω) μ) :
    TendstoInMeasure μ (fun n ω => pathHessian (fun i w t => h i w (θ+t • (est n w-θ))) n ω)
      atTop (fun _ => ∫ w, h 0 w θ ∂μ) := by
  have lawH := strong_law_ae_real (fun i ω => h i ω θ) hi (fun s t h => hind s t h) hd
  have lawL := strong_law_ae_real L li (fun s t h => lind s t h) ld
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro s hs
  obtain ⟨b,hb,subseq⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨b,hb,?_⟩
  let m := s ∘ b
  have hm := (hs.comp hb).tendsto_atTop
  filter_upwards [subseq,lawH,lawL,LL] with ω e hl ll lip
  have gap : Tendsto (fun j => ‖est (m j) ω-θ‖) atTop (𝓝 0) := by
    simpa [m] using (e.sub_const θ).norm
  have bound := (ll.comp hm).mul gap
  rw [mul_zero] at bound
  have small := gap.eventually_lt_const positive
  have diff : Tendsto (fun j => pathHessian (fun i w t => h i w (θ+t • (est (m j) w-θ))) (m j) ω -
      (∑ i ∈ range (m j), h i ω θ)/(m j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ bound
    filter_upwards [small] with j near
    apply le_trans _ (le_refl _)
    simpa only [zero_smul,add_zero,Real.norm_eq_abs, Function.comp_apply] using
      pathHessianBound (fun i w t => h i w (θ+t • (est (m j) w-θ))) L (m j) ω ‖est (m j) ω-θ‖
        (fun i _ => ((cont i ω).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
        (by
          intro i _ t ht
          have t01 : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
          have shrink : ‖(θ+t • (est (m j) ω-θ))-θ‖ ≤ ‖est (m j) ω-θ‖ := by
            rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t01.1]
            exact mul_le_of_le_one_left (norm_nonneg _) t01.2
          simpa using (lip i _ (shrink.trans near.le)).trans
            (mul_le_mul_of_nonneg_left shrink (nonneg i ω)))
  simpa [m] using diff.add (hl.comp hm)

/-- Along a likelihood segment parameterized from zero to one, a uniform
directional curvature error controls both the score and likelihood expansions.
The derivatives include the displacement along the segment. -/
theorem likelihoodSegmentExpansion (ell score curvature : ℝ → ℝ) (H ε : ℝ)
    (dell : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt ell (score t) t)
    (dscore : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt score (curvature t) t)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, |curvature t - H| ≤ ε) :
    |score 1 - score 0 - H| ≤ ε ∧
    |ell 1 - ell 0 - score 0 - H / 2| ≤ ε := by
  let S := Set.Icc (0:ℝ) 1
  have zero : (0:ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have one : (1:ℝ) ∈ S := ⟨zero_le_one, le_rfl⟩
  have pos := (abs_nonneg _).trans (bound 0 zero)
  have grad (t : ℝ) (ht : t ∈ S) : |score t - H*t - score 0| ≤ ε := by
    have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => ((dscore x hx).sub ((hasDerivAt_id x).const_mul H)).hasDerivWithinAt)
      (C := ε) (by intro x hx; simpa using bound x hx) zero ht
    simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using
      h.trans (mul_le_of_le_one_right pos (by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2))
  constructor
  · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using grad 1 one
  let r := fun t => ell t - score 0*t - H/2*t^2
  have dr (t : ℝ) (ht : t ∈ S) : HasDerivAt r (score t - H*t - score 0) t := by
    dsimp [r]
    convert ((dell t ht).sub ((hasDerivAt_id t).const_mul (score 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (H/2)) using 1 <;> simp <;> ring
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (dr t ht).hasDerivWithinAt) (by intro t ht; exact grad t ht) zero one
  simpa [r, Real.norm_eq_abs, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

/-- The score and quadratic likelihood remainders vanish together along a
shrinking segment. The directional curvature at the origin is a sample
average. Its variation along the path is bounded by the segment length
times a sample average of integrable Lipschitz envelopes. -/
theorem likelihoodSegmentLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ell score curvature : ℕ → Ω → ℝ → ℝ)
    (base envelope length : ℕ → Ω → ℝ)
    (law : ∀ f ∈ ({base, envelope} : Set (ℕ → Ω → ℝ)),
      Integrable (f 0) μ ∧ (∀ i j, i ≠ j → IndepFun (f i) (f j) μ) ∧
        ∀ i, IdentDistrib (f i) (f 0) μ μ)
    (shrinks : TendstoInMeasure μ length atTop (fun _ => 0))
    (derivs : ∀ᵐ ω ∂μ, ∀ n t, t ∈ Set.Icc (0:ℝ) 1 →
      HasDerivAt (ell n ω) (score n ω t) t ∧ HasDerivAt (score n ω) (curvature n ω t) t)
    (variation : ∀ᵐ ω ∂μ, ∀ n t, t ∈ Set.Icc (0:ℝ) 1 →
      |curvature n ω t - (∑ i ∈ range n, base i ω)/n| ≤
        ((∑ i ∈ range n, envelope i ω)/n) * length n ω) :
    let H := ∫ ω, base 0 ω ∂μ
    let error := fun n ω => max |score n ω 1 - score n ω 0 - H|
      |ell n ω 1 - ell n ω 0 - score n ω 0 - H/2|
    (∀ n, AEStronglyMeasurable (error n) μ) → TendstoInMeasure μ error atTop (fun _ => 0) := by
  intro H error meas
  have ll (f) (hf : f ∈ ({base, envelope} : Set (ℕ → Ω → ℝ))) := 
    strong_law_ae_real f (law f hf).1 (law f hf).2.1 (law f hf).2.2
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro s hs
  obtain ⟨b,hb,subseq⟩ := (shrinks.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨b,hb,?_⟩
  let m := s ∘ b
  have hm := (hs.comp hb).tendsto_atTop
  filter_upwards [subseq, ll base (by simp), ll envelope (by simp), derivs, variation]
    with ω small hbase henv der var
  have lim := ((henv.comp hm).mul small).add (((hbase.comp hm).sub_const H).abs)
  simp only [mul_zero, sub_self, abs_zero, add_zero, zero_add, H] at lim
  apply squeeze_zero_norm' _ lim
  apply Eventually.of_forall
  intro j
  let n := m j
  let a := (∑ i ∈ range n, base i ω)/(n:ℝ)
  have both := likelihoodSegmentExpansion (ell n ω) (score n ω) (curvature n ω) H
    (((∑ i ∈ range n, envelope i ω)/n)*length n ω + |a-H|)
    (fun t ht => (der n t ht).1) (fun t ht => (der n t ht).2)
    (fun t ht => (abs_sub_le (curvature n ω t) a H).trans
      (add_le_add_right (var n t ht) _))
  change |max _ _| ≤ _
  rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  exact max_le both.1 both.2

/-- At a restricted optimum each two-sided feasible curve has zero score.
Transporting that directional score back along the estimation segment gives
the restricted linear score equation with a common curvature error bound.
The segment displacement and the feasible test direction can differ. -/
theorem restrictedScoreExpansion {D : Type*}
    (testScore mixedCurvature feasibleLogLik : D → ℝ → ℝ) (H : D → ℝ) (ε : ℝ)
    (der : ∀ d t, t ∈ Set.Icc (0:ℝ) 1 →
      HasDerivAt (testScore d) (mixedCurvature d t) t)
    (bound : ∀ d t, t ∈ Set.Icc (0:ℝ) 1 → |mixedCurvature d t - H d| ≤ ε)
    (opt : ∀ d, IsLocalMax (feasibleLogLik d) 0)
    (tangent : ∀ d, HasDerivAt (feasibleLogLik d) (testScore d 1) 0) :
    ∀ d, |testScore d 0 + H d| ≤ ε := by
  intro d
  have stationary := (opt d).hasDerivAt_eq_zero (tangent d)
  have diff := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => ((der d t ht).sub ((hasDerivAt_id t).const_mul (H d))).hasDerivWithinAt)
    (C := ε) (by intro t ht; simpa using bound d t ht)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have residual : |-H d - testScore d 0| ≤ ε := by
    simpa [stationary, Real.norm_eq_abs] using diff
  rw [show -H d - testScore d 0 = -(testScore d 0 + H d) by ring, abs_neg] at residual
  exact residual

/-- At the target, sample Hessians converge almost surely uniformly in both
directions of their bilinear form on the coordinate unit ball. Only entries
at different observations need pairwise independence for each fixed index. -/
theorem uniformMixedCurvatureLLN {Ω k : Type*} [MeasurableSpace Ω] [Fintype k]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : k → k → ℕ → Ω → ℝ)
    (hi : ∀ j l, Integrable (h j l 0) μ)
    (ind : ∀ j l i m, i ≠ m → IndepFun (h j l i) (h j l m) μ)
    (ident : ∀ j l i, IdentDistrib (h j l i) (h j l 0) μ μ) :
    let Δ := fun n ω j l => (∑ i ∈ range n, h j l i ω)/(n:ℝ) - ∫ w, h j l 0 w ∂μ
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u v : k → ℝ,
      (∀ j, |u j| ≤ 1) → (∀ l, |v l| ≤ 1) →
      |∑ j, ∑ l, u j * Δ n ω j l * v l| < ε := by
  intro Δ
  have laws (j l : k) := strong_law_ae_real (h j l) (hi j l) (ind j l) (ident j l)
  filter_upwards [ae_all_iff.2 (fun j => ae_all_iff.2 (laws j))] with ω hw
  have entry (j l : k) : Tendsto (fun n => |Δ n ω j l|) atTop (𝓝 0) := by
    simpa [Δ] using ((hw j l).sub_const (∫ w, h j l 0 w ∂μ)).abs
  have total : Tendsto (fun n => ∑ j, ∑ l, |Δ n ω j l|) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum univ (fun j _ => tendsto_finset_sum univ (fun l _ => entry j l))
  intro ε positive
  filter_upwards [total.eventually_lt_const positive] with n small
  intro u v hu hv
  apply lt_of_le_of_lt _ small
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro l _
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hv l)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hu j))

/-- A uniform law at the target extends to all parameters in an almost
surely shrinking ball. The observation-level Lipschitz envelope is common
to the directions (for mixed curvature, D indexes pairs of directions). -/
theorem shrinkingBallUniformLaw {Ω E D : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : E) (R : ℝ) (pos : 0 < R)
    (h : ℕ → Ω → E → D → ℝ) (H : D → ℝ) (L radius : ℕ → Ω → ℝ)
    (lip : ∀ᵐ ω ∂P, ∀ i x d, dist x θ ≤ R →
      |h i ω x d - h i ω θ d| ≤ L i ω * dist x θ)
    (nonneg : ∀ i ω, 0 ≤ L i ω)
    (integ : Integrable (L 0) P) (ind : ∀ i j, i ≠ j → IndepFun (L i) (L j) P)
    (ident : ∀ i, IdentDistrib (L i) (L 0) P P)
    (small : ∀ᵐ ω ∂P, Tendsto (fun n => radius n ω) atTop (𝓝 0))
    (target : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d,
      |(∑ i ∈ range n, h i ω θ d)/n - H d| < ε) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x d, dist x θ ≤ radius n ω →
      |(∑ i ∈ range n, h i ω x d)/n - H d| < ε := by
  filter_upwards [lip, small, target, strong_law_ae_real L integ ind ident] with ω hl hr ht he
  intro ε hε
  have half := half_pos hε
  have prod := he.mul hr
  rw [mul_zero] at prod
  filter_upwards [hr.eventually_lt_const pos, ht _ half, prod.eventually_lt_const half]
    with n inside center rate
  intro x d hx
  let avg := fun y => (∑ i ∈ range n, h i ω y d)/(n:ℝ)
  have shift : |avg x - avg θ| ≤ ((∑ i ∈ range n, L i ω)/n)*radius n ω := by
    dsimp [avg]
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      ← sum_sub_distrib]
    calc
      _ ≤ (∑ i ∈ range n, L i ω * radius n ω)/(n:ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply (abs_sum_le_sum_abs ..).trans
        exact sum_le_sum fun i _ => (hl i x d (hx.trans inside.le)).trans
          (mul_le_mul_of_nonneg_left hx (nonneg i ω))
      _ = _ := by rw [← sum_mul]; ring
  have triangle := abs_sub_le (avg x) (avg θ) (H d)
  have clos : |avg θ - H d| < ε/2 := center d
  change |avg x - H d| < ε
  change ((∑ i ∈ range n, L i ω)/(n:ℝ))*radius n ω < ε/2 at rate
  linarith

/-- A sample-selected feasible score direction has a vanishing linearization
error. The segment length need only shrink in probability. The mixed
curvature at the origin converges uniformly across directions; the bound
on its change uses a sample average of integrable envelopes. -/
theorem restrictedScoreLimit {Ω D : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (score curv feasible : ℕ → Ω → D → ℝ → ℝ)
    (H : D → ℝ) (choose : ℕ → Ω → D) (L length : ℕ → Ω → ℝ)
    (R : ℝ) (pos : 0 < R)
    (hi : Integrable (L 0) P) (ind : ∀ i j, i ≠ j → IndepFun (L i) (L j) P)
    (ident : ∀ i, IdentDistrib (L i) (L 0) P P)
    (consistent : TendstoInMeasure P length atTop (fun _ => 0))
    (origin : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d,
      |curv n ω d 0 - H d| < ε)
    (variation : ∀ᵐ ω ∂P, ∀ n, length n ω < R → ∀ d t, t ∈ Set.Icc (0:ℝ) 1 →
      |curv n ω d t - curv n ω d 0| ≤ ((∑ i ∈ range n, L i ω)/n)*length n ω)
    (der : ∀ᵐ ω ∂P, ∀ n d t, t ∈ Set.Icc (0:ℝ) 1 →
      HasDerivAt (score n ω d) (curv n ω d t) t)
    (optimal : ∀ᵐ ω ∂P, ∀ n d, IsLocalMax (feasible n ω d) 0 ∧
      HasDerivAt (feasible n ω d) (score n ω d 1) 0)
    (meas : ∀ n, AEStronglyMeasurable (fun ω => score n ω (choose n ω) 0 + H (choose n ω)) P) :
    TendstoInMeasure P (fun n ω => score n ω (choose n ω) 0 + H (choose n ω))
      atTop (fun _ => 0) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro s hs
  obtain ⟨b,hb,subseq⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨b,hb,?_⟩
  let m := s ∘ b
  have hm := (hs.comp hb).tendsto_atTop
  filter_upwards [subseq, origin, variation, der, optimal, strong_law_ae_real L hi ind ident]
    with ω small center lip diff opt law
  have prod := (law.comp hm).mul small
  rw [mul_zero] at prod
  apply Metric.tendsto_nhds.2
  intro ε positive
  have third : 0 < ε/3 := by linarith
  filter_upwards [small.eventually_lt_const pos, hm.eventually (center _ third),
    prod.eventually_lt_const third] with j near base rate
  let n := m j
  have rem := restrictedScoreExpansion (score n ω) (curv n ω) (feasible n ω) H (ε/3+ε/3)
    (diff n) (fun d t ht => (abs_sub_le _ (curv n ω d 0) _).trans
      (add_le_add ((lip n near d t ht).trans rate.le) (base d).le))
    (fun d => (opt n d).1) (fun d => (opt n d).2) (choose n ω)
  change dist (score n ω (choose n ω) 0 + H (choose n ω)) 0 < ε
  rw [Real.dist_eq, sub_zero]
  linarith

/-- Uniform over displacements in a ball: operator-norm control of the
likelihood Hessian bounds the directional score and quadratic remainders. -/
theorem likelihoodBallExpansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E → ℝ) (score : E → E →L[ℝ] ℝ) (hess : E → E →L[ℝ] E →L[ℝ] ℝ)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) (R δ : ℝ)
    (der : ∀ x, ‖x-θ‖ ≤ R → HasFDerivAt ell (score x) x)
    (der2 : ∀ x, ‖x-θ‖ ≤ R → HasFDerivAt score (hess x) x)
    (close : ∀ x, ‖x-θ‖ ≤ R → ‖hess x-H‖ ≤ δ)
    (u : E) (hu : ‖u‖ ≤ R) :
    |score (θ+u) u - score θ u - H u u| ≤ δ*‖u‖^2 ∧
    |ell (θ+u) - ell θ - score θ u - H u u/2| ≤ δ*‖u‖^2 := by
  let path := fun t : ℝ => θ+t • u
  have dp (t : ℝ) : HasDerivAt path u t := by
    simpa [path] using ((hasDerivAt_id t).smul_const u).const_add θ
  have inside (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖path t - θ‖ ≤ R := by
    simpa [path, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
      (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans hu
  let eval := ContinuousLinearMap.apply ℝ ℝ u
  have bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |hess (path t) u u - H u u| ≤ δ*‖u‖^2 := by
    let D := hess (path t)-H
    calc
      _ = ‖D u u‖ := rfl
      _ ≤ ‖D u‖*‖u‖ := (D u).le_opNorm _
      _ ≤ (δ*‖u‖)*‖u‖ := by
        gcongr
        exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right (close _ (inside t ht)) (norm_nonneg _))
      _ = _ := by ring
  have h := likelihoodSegmentExpansion (ell ∘ path) (fun t => score (path t) u)
    (fun t => hess (path t) u u) (H u u) _ (fun t ht => (der _ (inside t ht)).comp_hasDerivAt t (dp t))
    (fun t ht => eval.hasFDerivAt.comp_hasDerivAt t ((der2 _ (inside t ht)).comp_hasDerivAt t (dp t))) bound
  simpa [path] using h
/-- Uniform strong law on shrinking random balls for Banach-valued
contributions, including Hessians in operator norm. Only the contribution
at the center and the local Lipschitz envelope require strong laws. -/
theorem shrinkingBallStrongLaw {Ω E B : Type*} [MeasurableSpace Ω] [MetricSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [MeasurableSpace B] [BorelSpace B] (P : Measure Ω)
    (h : ℕ → Ω → E → B) (L radius : ℕ → Ω → ℝ) (θ : E) (R : ℝ) (pos : 0 < R)
    (hi : Integrable (fun ω => h 0 ω θ) P)
    (ind : ∀ i j, i ≠ j → IndepFun (fun ω => h i ω θ) (fun ω => h j ω θ) P)
    (ident : ∀ i, IdentDistrib (fun ω => h i ω θ) (fun ω => h 0 ω θ) P P)
    (li : Integrable (L 0) P) (lind : ∀ i j, i ≠ j → IndepFun (L i) (L j) P)
    (ld : ∀ i, IdentDistrib (L i) (L 0) P P) (nonneg : ∀ i ω, 0 ≤ L i ω)
    (lip : ∀ᵐ ω ∂P, ∀ i x, dist x θ ≤ R → ‖h i ω x - h i ω θ‖ ≤ L i ω * dist x θ)
    (small : ∀ᵐ ω ∂P, Tendsto (fun n => radius n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, dist x θ ≤ radius n ω →
      ‖(n:ℝ)⁻¹ • (∑ i ∈ range n, h i ω x) - (∫ ω, h 0 ω θ ∂P)‖ < ε := by
  have center := strong_law_ae (fun i ω => h i ω θ) hi (fun _ _ ij => ind _ _ ij) ident
  have envelope := strong_law_ae_real L li lind ld
  filter_upwards [center, envelope, lip, small] with ω hc hl smooth shrinks
  intro ε positive
  have prod := hl.mul shrinks
  rw [mul_zero] at prod
  filter_upwards [Metric.tendsto_nhds.mp hc (ε/2) (half_pos positive),
    prod.eventually_lt_const (half_pos positive), shrinks.eventually_lt_const pos]
    with n near rate inside
  intro x hx
  let avg := fun x => (n:ℝ)⁻¹ • (∑ i ∈ range n, h i ω x)
  have shift : ‖avg x - avg θ‖ ≤ ((∑ i ∈ range n, L i ω)/n)*radius n ω := by
    dsimp [avg]
    rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    calc
      _ ≤ (n:ℝ)⁻¹ * (∑ i ∈ range n, L i ω * radius n ω) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sum_le ..).trans (sum_le_sum fun i _ =>
          (smooth i x (hx.trans inside.le)).trans (mul_le_mul_of_nonneg_left hx (nonneg i ω)))
      _ = _ := by rw [← sum_mul]; ring
  rw [dist_eq_norm] at near
  have tri := dist_triangle (avg x) (avg θ) (∫ ω, h 0 ω θ ∂P)
  simp only [dist_eq_norm] at tri
  exact tri.trans_lt ((add_lt_add_of_le_of_lt shift near).trans_le (by linarith))
/-- At a constrained local maximum θ+u, every differentiable two-sided
feasible curve with tangent v supplies a score equation. The mixed
linearization error is bounded uniformly using the Hessian operator norm. -/
theorem constrainedLikelihoodScore {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E → ℝ) (score : E → E →L[ℝ] ℝ) (hess : E → E →L[ℝ] E →L[ℝ] ℝ)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (θ u v : E) (δ : ℝ) (S : Set E)
    (opt : IsLocalMaxOn ell S (θ+u)) (curve : ℝ → E) (base : curve 0 = θ+u)
    (tangent : HasDerivAt curve v 0) (feas : ∀ᶠ t in 𝓝 0, curve t ∈ S)
    (der : HasFDerivAt ell (score (θ+u)) (θ+u))
    (der2 : ∀ x, ‖x-θ‖ ≤ ‖u‖ → HasFDerivAt score (hess x) x)
    (close : ∀ x, ‖x-θ‖ ≤ ‖u‖ → ‖hess x-H‖ ≤ δ) :
    |score θ v + H u v| ≤ δ*‖u‖*‖v‖ := by
  let path := fun t : ℝ => θ+t • u
  have dp (t : ℝ) : HasDerivAt path u t := by
    simpa [path] using ((hasDerivAt_id t).smul_const u).const_add θ
  have inside t (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖path t - θ‖ ≤ ‖u‖ := by
    simpa [path, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
      (mul_le_of_le_one_left (norm_nonneg u) ht.2)
  rw [← base] at opt der
  have maxcurve : IsLocalMax (ell ∘ curve) 0 :=
    opt.comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨tangent.continuousAt, feas⟩)
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  have mixed t (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |hess (path t) u v - H u v| ≤ δ*‖u‖*‖v‖ := by
    let D := hess (path t)-H
    change ‖D u v‖ ≤ _
    exact ((D u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right (close _ (inside t ht)) (norm_nonneg _)))
      (norm_nonneg _))
  have res := restrictedScoreExpansion (D := Unit) (fun _ t => score (path t) v)
    (fun _ t => hess (path t) u v) (fun _ => ell ∘ curve) (fun _ => H u v) _
    (fun _ t ht => ev.hasFDerivAt.comp_hasDerivAt t ((der2 _ (inside t ht)).comp_hasDerivAt t (dp t)))
    (fun _ => mixed) (fun _ => maxcurve)
    (fun _ => by simpa [base,path] using der.comp_hasDerivAt 0 tangent) ()
  simpa [path] using res
end EconometricsGuide.Linearization
