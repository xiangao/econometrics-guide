import EconometricsLean.PWWeights
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.Units

open MeasureTheory Filter
open scoped Topology

namespace EconometricsGuide.FeasibleGLS

/-- Feasible weighted least squares for a fixed finite set of variance
groups. Each group's normalized score may be dependent on the estimated
weights. Consistency of the weights and convergence of the group Grams
give the oracle limit under a joint group score CLT. -/
theorem groupedLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (k g : ℕ)
    (score : ℕ → Ω → Fin g → EuclideanSpace ℝ (Fin k))
    (Z : Ω' → Fin g → EuclideanSpace ℝ (Fin k))
    (clt : TendstoInDistribution score atTop Z (fun _ => P) Q)
    (w : Fin g → ℝ) (G : Fin g → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (fit : ℕ → Ω → (Fin g → ℝ) × (Fin g → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)))
    (consistent : TendstoInMeasure P fit atTop (fun _ => (w,G)))
    (meas : ∀ n, AEMeasurable (fit n) P)
    (J : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))ˣ)
    (rank : ∑ j, w j • G j = J.val)
    (im : ∀ n, AEMeasurable (fun ω => Ring.inverse (∑ j, (fit n ω).1 j • (fit n ω).2 j)) P) :
    TendstoInDistribution (fun n ω => (Ring.inverse (∑ j, (fit n ω).1 j • (fit n ω).2 j))
        (∑ j, (fit n ω).1 j • score n ω j))
      atTop (fun z => (Ring.inverse J.val) (∑ j, w j • Z z j)) (fun _ => P) Q := by
  let H := fun p : (Fin g → ℝ) × (Fin g → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) =>
    ∑ j, p.1 j • p.2 j
  have ch : Continuous H := by unfold H; fun_prop
  have hJ : H (w,G) = J.val := rank
  have invLimit : TendstoInMeasure P (fun n ω => Ring.inverse (H (fit n ω))) atTop
      (fun _ => Ring.inverse J.val) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (im n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ms, hms, ha⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms,hms,ha.mono fun ω hω => ?_⟩
    have h := (ch.tendsto (w,G)).comp hω
    rw [hJ] at h
    exact (NormedRing.inverse_continuousAt J).tendsto.comp h
  have numerator := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (Fin g → EuclideanSpace ℝ (Fin k)) ×
      ((Fin g → ℝ) × (Fin g → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))) =>
        ∑ j, p.2.1 j • p.1 j) (by fun_prop) consistent meas
  exact numerator.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin k) ×
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) => p.2 p.1)
    (by fun_prop) invLimit im

open ProbabilityTheory Finset RealInnerProductSpace

/-- Within a variance group, estimated residuals are the true disturbances
minus the fitted change in the linear predictor. -/
noncomputable def residualMoment {Ω : Type*} {k : ℕ} (u : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (δ : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, (u i ω - ⟪x i ω,δ n ω⟫)^2)/n

/-- For bounded regressors and a consistent first-stage coefficient, the
within-group average of squared residuals estimates the disturbance second
moment. Its reciprocal estimates the GLS weight when this moment is positive.
The two moment laws below follow from iid sampling within the group. -/
theorem residualWeight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ) (u : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (δ : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (K : ℝ) (hK : 0 ≤ K)
    (bounded : ∀ᵐ ω ∂P, ∀ i, ‖x i ω‖ ≤ K)
    (consistent : TendstoInMeasure P δ atTop (fun _ => 0))
    (v m : ℝ) (positive : 0 < v)
    (squares : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, (u i ω)^2)/n) atTop (𝓝 v))
    (absolute : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, |u i ω|)/n) atTop (𝓝 m))
    (meas : ∀ n, AEMeasurable (residualMoment u x δ n) P) :
    TendstoInMeasure P (residualMoment u x δ) atTop (fun _ => v) ∧
    TendstoInMeasure P (fun n ω => (residualMoment u x δ n ω)⁻¹) atTop (fun _ => v⁻¹) := by
  have varlim : TendstoInMeasure P (residualMoment u x δ) atTop (fun _ => v) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (meas n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ms, hms, ha⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms,hms,?_⟩
    filter_upwards [ha, squares, absolute, bounded] with ω hd hv hm hx
    let N := ns ∘ ms
    let d := fun n => K * ‖δ n ω‖
    have dn : Tendsto (fun i => d (N i)) atTop (𝓝 0) := by simpa [d,N] using hd.norm.const_mul K
    have hn := (hs.comp hms).tendsto_atTop
    have bound (n : ℕ) : |residualMoment u x δ n ω - (∑ i ∈ range n, (u i ω)^2)/n| ≤
        2*((∑ i ∈ range n, |u i ω|)/n)*d n + d n^2 := by
      unfold residualMoment
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← sum_sub_distrib]
      have h (i : ℕ) : |⟪x i ω,δ n ω⟫| ≤ d n :=
        (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))
      calc
        _ ≤ (∑ i ∈ range n, (2*|u i ω| *d n + d n^2))/(n:ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          apply (abs_sum_le_sum_abs ..).trans
          apply sum_le_sum
          intro i _
          have eqn : (u i ω-⟪x i ω,δ n ω⟫)^2-(u i ω)^2 =
              -(2*u i ω*⟪x i ω,δ n ω⟫)+⟪x i ω,δ n ω⟫^2 := by ring
          rw [eqn]
          apply (abs_add_le ..).trans
          simp only [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_pow]
          gcongr <;> exact h i
        _ ≤ _ := by
          simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
          by_cases nz : n = 0
          · simpa [nz] using sq_nonneg (d 0)
          · apply le_of_eq
            field_simp
    have error : Tendsto (fun i => residualMoment u x δ (N i) ω -
        (∑ j ∈ range (N i), (u j ω)^2)/(N i)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (Filter.Eventually.of_forall fun i => bound (N i))
      simpa [N,Function.comp_def] using (((hm.comp hn).const_mul 2).mul dn).add (dn.pow 2)
    simpa [N,Function.comp_def] using error.add (hv.comp hn)
  refine ⟨varlim, (exists_seq_tendstoInMeasure_atTop_iff (fun n => (meas n).inv.aestronglyMeasurable)).2 ?_⟩
  intro ns hs
  obtain ⟨ms,hms,h⟩ := (varlim.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hms,h.mono fun ω hw => hw.inv₀ positive.ne'⟩

/-- Coefficients for current, mixed, lagged and initial cross products.
The last coefficient equals the square of the Prais–Winsten first-row
factor, including when a finite-sample estimate falls outside [-1,1]. -/
noncomputable def arWeights (r : ℝ) : Fin 4 → ℝ := ![1,-r,r^2,max (1-r^2) 0]

/-- Entries of the transformed Gram and score both have this expansion.
Taking x and y as two regressor coordinates gives a Gram entry; taking y
as the disturbance gives a score entry. -/
theorem arCrossProducts (n : ℕ) (r : ℝ) (x y : ℕ → ℝ) :
    (Real.sqrt (1-r^2)*x 0)*(Real.sqrt (1-r^2)*y 0) +
      ∑ t ∈ range n, (x (t+1)-r*x t)*(y (t+1)-r*y t) =
    ∑ i, arWeights r i * (![∑ t ∈ range n, x (t+1)*y (t+1),
      ∑ t ∈ range n, (x t*y (t+1)+x (t+1)*y t),
      ∑ t ∈ range n, x t*y t, x 0*y 0] : Fin 4 → ℝ) i := by
  have term (t : ℕ) : (x (t+1)-r*x t)*(y (t+1)-r*y t) =
      x (t+1)*y (t+1) - r*(x t*y (t+1)+x (t+1)*y t) + r^2*(x t*y t) := by ring
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp [arWeights, Fin.sum_univ_succ]
  have hs : Real.sqrt (1-r^2)^2 = max (1-r^2) 0 := by
    rcases le_total 0 (1-r^2) with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]; norm_num
  linear_combination (x 0*y 0)*hs


/-- A consistent slope can be estimated from the same data as the four
normalized score components. Boundedness in probability of those components
suffices for the fitted and oracle scores to differ by oₚ(1). -/
theorem arScoreReplacement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (r : ℕ → Ω → ℝ) (ρ : ℝ)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ))
    (s : ℕ → Ω → Fin 4 → ℝ)
    (tight : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      P.real {ω | B ≤ ∑ j, |s n ω j|} < η) :
    TendstoInMeasure P (fun n ω =>
      ∑ j, (arWeights (r n ω) j - arWeights ρ j)*s n ω j) atTop (fun _ => 0) := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε he
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨B,hB,tail⟩ := tight (η/2) (by positivity)
  have cw (j : Fin 4) : Continuous (fun a => arWeights a j) := by
    fin_cases j <;> simp [arWeights] <;> fun_prop
  let g := fun a => ∑ j, |arWeights a j - arWeights ρ j|
  have cg : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨δ,hd,hclose⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x := ρ))
    (ε/B) (div_pos he hB)
  have small := (tendstoInMeasure_iff_measureReal_dist.mp consistent δ hd).eventually_lt_const
    (show (0:ℝ) < η/2 by positivity)
  filter_upwards [tail,small] with n ht hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have sub : {ω | ε ≤ dist (∑ j, (arWeights (r n ω) j - arWeights ρ j)*s n ω j) 0} ⊆
      {ω | δ ≤ dist (r n ω) ρ} ∪ {ω | B ≤ ∑ j, |s n ω j|} := by
    intro ω h
    by_contra bad
    have hb : ∑ j, |s n ω j| < B := lt_of_not_ge (fun hh => bad (Or.inr hh))
    have hd' := hclose (lt_of_not_ge (fun hh => bad (Or.inl hh)))
    have gz : g ρ = 0 := by simp [g]
    rw [gz,Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at hd'
    have bound : |∑ j, (arWeights (r n ω) j - arWeights ρ j)*s n ω j| ≤ g (r n ω)*B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (Finset.single_le_sum (fun i _ => abs_nonneg (s n ω i)) (Finset.mem_univ j)).trans hb.le
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at h
    exact (not_lt_of_ge h) (bound.trans_lt ((lt_div_iff₀ hB).mp hd'))
  exact ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans_lt (by linarith)


/-- A uniform bound on the total second moment of the four normalized
score components supplies the tightness needed for same-sample substitution. -/
theorem arScoreReplacementOfSecondMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℕ → Ω → ℝ) (ρ : ℝ)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ))
    (s : ℕ → Ω → Fin 4 → ℝ) (m : ∀ n j, MemLp (fun ω => s n ω j) 2 P)
    (C : ℝ) (bound : ∀ᶠ n in atTop, ∑ j, (∫ ω, (s n ω j)^2 ∂P) ≤ C) :
    TendstoInMeasure P (fun n ω =>
      ∑ j, (arWeights (r n ω) j - arWeights ρ j)*s n ω j) atTop (fun _ => 0) := by
  apply arScoreReplacement P r ρ consistent s
  intro η hη
  let B := (5 + |C|)/η
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [bound] with n hn
  let f := fun ω => ∑ j, (1+(s n ω j)^2)
  have int (j) : Integrable (fun ω => 1+(s n ω j)^2) P :=
    (integrable_const _).add (m n j).integrable_sq
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := f)
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => by positivity)
    (integrable_finsetSum _ fun j _ => int j) B
  have incl : {ω | B ≤ ∑ j, |s n ω j|} ⊆ {ω | B ≤ f ω} := by
    intro ω h
    change B ≤ ∑ j, |s n ω j| at h
    change B ≤ ∑ j, (1+(s n ω j)^2)
    apply le_trans h (Finset.sum_le_sum fun j _ => ?_)
    nlinarith [sq_nonneg (|s n ω j| - 1), sq_abs (s n ω j)]
  have ef : ∫ ω, f ω ∂P = 4 + ∑ j, (∫ ω, (s n ω j)^2 ∂P) := by
    dsimp [f]
    rw [integral_finsetSum _ fun j _ => int j]
    simp_rw [integral_add (integrable_const _) (m n _).integrable_sq]
    simp [Finset.sum_add_distrib]
  rw [ef] at mark
  apply lt_of_le_of_lt (measureReal_mono incl)
  have large : B*η = 5 + |C| := div_mul_cancel₀ _ hη.ne'
  exact (mul_lt_mul_iff_right₀ hB).mp (by linarith [le_abs_self C])


/-- For orthogonal square-integrable innovations, the second moment of a
weighted sum is the sum of its individual weighted second moments. -/
theorem innovationSumSecondMoment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (e : I → Ω → ℝ) (m : ∀ i, MemLp (e i) 2 P)
    (orth : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂P = 0) (w : I → ℝ) :
    (∫ ω, (∑ i, w i * e i ω)^2 ∂P) = ∑ i, w i ^ 2 * ∫ ω, (e i ω)^2 ∂P := by
  classical
  have term (i j : I) : Integrable (fun ω => (w i*w j)*(e i ω*e j ω)) P :=
    ((m i).integrable_mul (m j)).const_mul _
  have expand (ω) : (∑ i, w i * e i ω)^2 = ∑ i, ∑ j, (w i*w j)*(e i ω*e j ω) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => term i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => term i j, Finset.sum_eq_single i]
  · simp [integral_const_mul,sq]
  · intro j _ hji
    simp [integral_const_mul, orth i j hji.symm]
  · simp

/-- Bounded total squared normalized design weights and uniformly bounded
innovation second moments suffice for same-sample AR score replacement. -/
theorem arScoreReplacementOfInnovations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℕ → Ω → ℝ) (ρ : ℝ)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ))
    {d : ℕ → ℕ} (e : (n : ℕ) → Fin (d n) → Ω → ℝ) (m : ∀ n i, MemLp (e n i) 2 P)
    (orth : ∀ n i j, i ≠ j → ∫ ω, e n i ω * e n j ω ∂P = 0)
    (V : ℝ) (hv : 0 ≤ V) (moment : ∀ n i, (∫ ω, (e n i ω)^2 ∂P) ≤ V)
    (w : (n : ℕ) → Fin 4 → Fin (d n) → ℝ) (D : ℝ)
    (design : ∀ᶠ n in atTop, ∑ j, ∑ i, (w n j i)^2 ≤ D) :
    TendstoInMeasure P (fun n ω => ∑ j,
      (arWeights (r n ω) j - arWeights ρ j)*(∑ i, w n j i * e n i ω)) atTop (fun _ => 0) := by
  apply arScoreReplacementOfSecondMoments P r ρ consistent
    (fun n ω j => ∑ i, w n j i * e n i ω)
    (fun n j => memLp_finsetSum _ fun i _ => (m n i).const_mul _) (D*V)
  filter_upwards [design] with n hn
  simp_rw [innovationSumSecondMoment P (e n) (m n) (orth n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hv)
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (moment n i) (sq_nonneg _)

open EconometricsGuide.SerialGLS


/-- The normalized Prais–Winsten score at a consistent fitted slope differs
from the oracle score by oₚ(1) for a bounded deterministic design. Shock
zero is the initial disturbance; subsequent shocks drive the AR recursion. -/
theorem fittedPraisWinstenScore {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℕ → Ω → ℝ) (ρ B : ℝ) (stable : |ρ| < 1)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ))
    (x : ℕ → ℝ) (bounded : ∀ t, |x t| ≤ B)
    (u e : ℕ → Ω → ℝ) (init : ∀ ω, u 0 ω = e 0 ω)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (m : ∀ t, MemLp (e t) 2 P)
    (orth : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂P = 0)
    (V : ℝ) (hv : 0 ≤ V) (moment : ∀ i, (∫ ω, (e i ω)^2 ∂P) ≤ V) :
    TendstoInMeasure P (fun n ω => ∑ j,
      (arWeights (r n ω) j - arWeights ρ j) *
      (pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)))
      atTop (fun _ => 0) := by
  let f := fun n j t => filteredLoading ρ (fun i => pwComponentLoad x n i j) (n+1-t) t
  let w := fun n j (i : Fin (n+1)) => f n j i / Real.sqrt (n+1 : ℕ)
  have energy (n : ℕ) : ∑ j, ∑ i, (w n j i)^2 ≤ 4*(2*B/(1-|ρ|))^2 := by
    have eq (j : Fin 4) := Fin.sum_univ_eq_sum_range (fun t => (f n j t / Real.sqrt (n+1 : ℕ))^2) (n+1)
    simp only [w,eq]
    exact pwComponentEnergy ρ B stable x bounded n
  have rep (n : ℕ) (ω : Ω) (j : Fin 4) :
      pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ) =
      ∑ i, w n j i * e i ω := by
    simp only [w,div_mul_eq_mul_div,← Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun t => f n j t * e t ω) (n+1), Finset.sum_range_succ']
    rw [pwScoreComponentInnovations n ρ x _ (fun t => e (t+1) ω) (fun t => ar t ω), init]
    simp [f, add_comm]
  simp_rw [rep]
  exact arScoreReplacementOfInnovations P r ρ consistent (fun n (i : Fin (n+1)) => e i)
    (fun _ i => m i) (fun _ i j h => orth i j (fun eq => h (Fin.ext eq)))
    V hv (fun _ i => moment i) w _ (Eventually.of_forall energy)


/-- Scalar Prais–Winsten coefficient limit in normalized error form.
A limit law for the oracle score and deterministic limits for the four design
cross-products suffice. The first observation is included in both sums. -/
theorem scalarPraisWinstenLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (r : ℕ → Ω → ℝ) (ρ B : ℝ) (stable : |ρ| < 1)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ)) (mr : ∀ n, Measurable (r n))
    (x : ℕ → ℝ) (bounded : ∀ t, |x t| ≤ B)
    (u e : ℕ → Ω → ℝ) (mu : ∀ t, Measurable (u t)) (init : ∀ ω, u 0 ω = e 0 ω)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (m : ∀ t, MemLp (e t) 2 P) (orth : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂P = 0)
    (V : ℝ) (hv : 0 ≤ V) (moment : ∀ i, (∫ ω, (e i ω)^2 ∂P) ≤ V)
    (G : Fin 4 → ℝ) (design : ∀ j, Tendsto (fun n => pwScoreComponents n x x j / (n+1 : ℕ))
      atTop (𝓝 (G j))) (rank : ∑ j, arWeights ρ j * G j ≠ 0)
    (Z : Ω' → ℝ) (oracle : TendstoInDistribution (fun n ω => ∑ j, arWeights ρ j *
      (pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ))) atTop Z (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (∑ j, arWeights (r n ω) j *
      (pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ))) /
      (∑ j, arWeights (r n ω) j * (pwScoreComponents n x x j / (n+1 : ℕ))))
      atTop (fun z => Z z / ∑ j, arWeights ρ j * G j) (fun _ => P) Q := by
  let s := fun n ω j => pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)
  let d := fun n ω => ∑ j, (arWeights (r n ω) j - arWeights ρ j) * s n ω j
  have cw (j : Fin 4) : Continuous (fun a => arWeights a j) := by
    fin_cases j <;> simp [arWeights] <;> fun_prop
  have ms (n j) : Measurable (fun ω => s n ω j) := by
    fin_cases j <;> simp [s,pwScoreComponents] <;> fun_prop
  have mw (n j) := (cw j).measurable.comp (mr n)
  have md (n) : AEMeasurable (d n) P := by dsimp [d]; fun_prop
  have diff := fittedPraisWinstenScore P r ρ B stable consistent x bounded u e init ar m orth V hv moment
  have num := oracle.add_of_tendstoInMeasure_const diff md
  let inv := fun n ω => (∑ j, arWeights (r n ω) j * (pwScoreComponents n x x j / (n+1 : ℕ)))⁻¹
  have mi (n) : AEMeasurable (inv n) P := by dsimp [inv]; fun_prop
  have den : TendstoInMeasure P inv atTop (fun _ => (∑ j, arWeights ρ j * G j)⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mi n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ks,hk,ha⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ks,hk,ha.mono fun ω hω => ?_⟩
    apply Filter.Tendsto.inv₀ _ rank
    exact tendsto_finsetSum _ fun j _ => ((cw j).continuousAt.tendsto.comp hω).mul
      (((design j).comp hs.tendsto_atTop).comp hk.tendsto_atTop)
  have result := num.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop) den mi
  apply result.congr
  · intro n
    apply ae_of_all
    intro ω
    simp [inv, Pi.add_apply,sub_mul,Finset.sum_sub_distrib,div_eq_mul_inv]
  · exact ae_of_all _ fun z => by simp [div_eq_mul_inv]

/-- Feasible Prais–Winsten normal-equation limit. A consistent AR estimate
enters four polynomial or continuous weights. A joint CLT for the four
normalized score components and convergence of the Gram components imply
the same limit as evaluating the transformation at the population AR slope. -/
theorem praisWinstenLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (k : ℕ) (score : ℕ → Ω → Fin 4 → EuclideanSpace ℝ (Fin k))
    (Z : Ω' → Fin 4 → EuclideanSpace ℝ (Fin k))
    (clt : TendstoInDistribution score atTop Z (fun _ => P) Q)
    (ρ : ℝ) (G : Fin 4 → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (fit : ℕ → Ω → ℝ × (Fin 4 → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)))
    (consistent : TendstoInMeasure P fit atTop (fun _ => (ρ,G)))
    (meas : ∀ n, AEMeasurable (fit n) P)
    (J : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))ˣ)
    (rank : ∑ j, arWeights ρ j • G j = J.val)
    (im : ∀ n, AEMeasurable (fun ω => Ring.inverse (∑ j, arWeights (fit n ω).1 j • (fit n ω).2 j)) P) :
    TendstoInDistribution (fun n ω => (Ring.inverse (∑ j, arWeights (fit n ω).1 j • (fit n ω).2 j))
        (∑ j, arWeights (fit n ω).1 j • score n ω j))
      atTop (fun z => (Ring.inverse J.val) (∑ j, arWeights ρ j • Z z j)) (fun _ => P) Q := by
  have cw : Continuous arWeights := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [arWeights] <;> fun_prop
  let F := fun p : ℝ × (Fin 4 → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) =>
    (arWeights p.1,p.2)
  have cf : Continuous F := (cw.comp continuous_fst).prodMk continuous_snd
  have mf (n : ℕ) := cf.measurable.comp_aemeasurable (meas n)
  apply groupedLimit P Q k 4 score Z clt (arWeights ρ) G (fun n ω => F (fit n ω)) _ mf J rank im
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mf n).aestronglyMeasurable)).2
  intro ns hs
  obtain ⟨ms,hms,h⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hms,h.mono fun ω hw => (cf.tendsto (ρ,G)).comp hw⟩

/-- With a scalar slope and iid observations, each uncentered covariance
entry of the IV moments estimated from first-step residuals is consistent.
The multiplier z is the product of the two instrument coordinates. -/
theorem gmmResidualCovariance {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (z u x : T → ℝ) (mz : Measurable z) (mu : Measurable u) (mx : Measurable x)
    (ia : Integrable (fun ω => z (X 0 ω)*u (X 0 ω)^2) P)
    (ib : Integrable (fun ω => z (X 0 ω)*u (X 0 ω)*x (X 0 ω)) P)
    (ic : Integrable (fun ω => z (X 0 ω)*x (X 0 ω)^2) P)
    (δ : ℕ → Ω → ℝ) (consistent : TendstoInMeasure P δ atTop (fun _ => 0))
    (md : ∀ n, AEMeasurable (δ n) P) :
    TendstoInMeasure P (fun n ω => (∑ i ∈ range n, z (X i ω) *
      (u (X i ω) - δ n ω * x (X i ω))^2) / n) atTop
      (fun _ => ∫ ω, z (X 0 ω)*u (X 0 ω)^2 ∂P) := by
  let avg := fun (f : T → ℝ) (n : ℕ) (ω : Ω) => (∑ i ∈ range n, f (X i ω))/n
  have ll (f : T → ℝ) (mf : Measurable f) (hi : Integrable (f ∘ X 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => avg f n ω) atTop (𝓝 (∫ ω, f (X 0 ω) ∂P)) :=
    strong_law_ae_real (fun i => f ∘ X i) hi
      (fun i j hij => (ind i j hij).comp mf mf) (fun i => (ident i).comp mf)
  have mX (i : ℕ) := (ident i).aemeasurable_fst
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by fun_prop)).2
  intro ns hs
  obtain ⟨ms,hms,hδ⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hδ, ll _ (mz.mul (mu.pow_const 2)) ia,
    ll _ ((mz.mul mu).mul mx) ib, ll _ (mz.mul (mx.pow_const 2)) ic] with ω hd ha hb hc
  have hn := (hs.comp hms).tendsto_atTop
  have lim := ((ha.comp hn).sub (((hd.const_mul 2).mul (hb.comp hn)))).add ((hd.pow 2).mul (hc.comp hn))
  simp only [mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at lim
  apply lim.congr
  intro j
  dsimp [avg, Function.comp_def]
  simp only [← mul_div_assoc, Finset.mul_sum, ← sub_div, ← add_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem finiteCoordinateConsistency {Ω E I : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [Fintype I] (P : Measure Ω) (A : ℕ → Ω → I → E) (S : I → E)
    (entries : ∀ i, TendstoInMeasure P (fun n ω => A n ω i) atTop (fun _ => S i)) :
    TendstoInMeasure P A atTop (fun _ => S) := by
  classical
  apply tendstoInMeasure_iff_dist.mpr
  intro ε he
  let bad := fun n i => {ω | ε ≤ dist (A n ω i) (S i)}
  have bound (n : ℕ) : P {ω | ε ≤ dist (A n ω) S} ≤ ∑ i, P (bad n i) := by
    apply (measure_mono (t := ⋃ i, bad n i) ?_).trans
    · simpa using measure_iUnion_le (μ := P) (bad n)
    intro ω hw
    by_contra h
    simp only [Set.mem_iUnion, not_exists, bad, Set.mem_setOf_eq, not_le] at h
    exact (not_lt_of_ge hw) ((dist_pi_lt_iff he).mpr h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => zero_le) bound
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (tendstoInMeasure_iff_dist.mp (entries i)) ε he)

/-- For a finite vector of regressors, substitution of a consistent common
AR slope preserves the joint oracle score law. Applying the convergent
inverse fitted Gram gives the joint coefficient-error law. -/
theorem vectorPraisWinstenLimit {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (r : ℕ → Ω → ℝ) (ρ : ℝ) (stable : |ρ| < 1)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ)) (mr : ∀ n, Measurable (r n))
    (x : I → ℕ → ℝ) (B : I → ℝ) (bounded : ∀ i t, |x i t| ≤ B i)
    (u e : ℕ → Ω → ℝ) (mu : ∀ t, Measurable (u t)) (init : ∀ ω, u 0 ω = e 0 ω)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (m : ∀ t, MemLp (e t) 2 P) (orth : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂P = 0)
    (V : ℝ) (hv : 0 ≤ V) (moment : ∀ i, (∫ ω, (e i ω)^2 ∂P) ≤ V)
    (Z : Ω' → I → ℝ) (oracle : TendstoInDistribution (fun n ω i => ∑ j, arWeights ρ j *
      (pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)))
      atTop Z (fun _ => P) Q)
    (H : ℕ → Ω → (I → ℝ) →L[ℝ] (I → ℝ)) (J : ((I → ℝ) →L[ℝ] (I → ℝ))ˣ)
    (gram : TendstoInMeasure P H atTop (fun _ => J.val))
    (im : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P) :
    TendstoInDistribution (fun n ω => (Ring.inverse (H n ω)) (fun i => ∑ j, arWeights (r n ω) j *
      (pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ))))
      atTop (fun z => (Ring.inverse J.val) (Z z)) (fun _ => P) Q := by
  let s := fun n ω i j => pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)
  let d := fun n ω i => ∑ j, (arWeights (r n ω) j - arWeights ρ j) * s n ω i j
  have hd : TendstoInMeasure P d atTop (fun _ => 0) :=
    finiteCoordinateConsistency P d 0 fun i =>
      fittedPraisWinstenScore P r ρ (B i) stable consistent (x i) (bounded i)
        u e init ar m orth V hv moment
  have cw (j : Fin 4) : Continuous (fun a => arWeights a j) := by
    fin_cases j <;> simp [arWeights] <;> fun_prop
  have mw (n j) := (cw j).measurable.comp (mr n)
  have ms (n i j) : Measurable (fun ω => s n ω i j) := by
    fin_cases j <;> simp [s,pwScoreComponents] <;> fun_prop
  have md (n) : AEMeasurable (d n) P := by dsimp [d]; fun_prop
  have invlim : TendstoInMeasure P (fun n ω => Ring.inverse (H n ω)) atTop
      (fun _ => Ring.inverse J.val) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (im n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ks,hk,ha⟩ := (gram.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ks,hk,ha.mono fun ω hω => (NormedRing.inverse_continuousAt J).tendsto.comp hω⟩
  have num := oracle.add_of_tendstoInMeasure_const hd md
  have result := num.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (I → ℝ) × ((I → ℝ) →L[ℝ] (I → ℝ)) => p.2 p.1) (by fun_prop) invlim im
  apply result.congr
  · intro n
    apply ae_of_all
    intro ω
    apply congrArg (fun v : I → ℝ => (Ring.inverse (H n ω)) v)
    funext i
    simp [d,s,Pi.add_apply,sub_mul,Finset.sum_sub_distrib]
  · exact ae_of_all _ fun z => by simp

open scoped Matrix.Norms.Elementwise


/-- Normalized transformed design Gram as an operator on coefficient vectors. -/
noncomputable def pwGramOperator {I : Type*} [Fintype I] [DecidableEq I]
    (a : Matrix I I ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) := a.toLin'.toContinuousLinearMap

/-- Design cross-product limits and a consistent fitted AR slope imply
operator convergence of the actual normalized Prais–Winsten Gram. -/
theorem fittedPraisWinstenGram {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ → Ω → ℝ) (ρ : ℝ)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ)) (mr : ∀ n, Measurable (r n))
    (x : I → ℕ → ℝ) (G : Fin 4 → Matrix I I ℝ)
    (design : ∀ j i k, Tendsto (fun n => pwScoreComponents n (x i) (x k) j / (n+1 : ℕ))
      atTop (𝓝 (G j i k))) :
    TendstoInMeasure P (fun n ω => pwGramOperator (fun i k => ∑ j, arWeights (r n ω) j *
      (pwScoreComponents n (x i) (x k) j / (n+1 : ℕ)))) atTop
      (fun _ => pwGramOperator (fun i k => ∑ j, arWeights ρ j * G j i k)) := by
  have op : Continuous (pwGramOperator (I := I)) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toLin' : Matrix I I ℝ ≃ₗ[ℝ] _).toLinearMap).continuous_of_finiteDimensional
  have cw (j : Fin 4) : Continuous (fun a => arWeights a j) := by
    fin_cases j <;> simp [arWeights] <;> fun_prop
  have mw (n j) := (cw j).measurable.comp (mr n)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ?_)).2
  · intro ns hs
    obtain ⟨ks,hk,ha⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ks,hk,ha.mono fun ω hω => (op.tendsto _).comp ?_⟩
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    exact tendsto_finsetSum _ fun j _ => ((cw j).continuousAt.tendsto.comp hω).mul
      (((design j i k).comp hs.tendsto_atTop).comp hk.tendsto_atTop)
  · apply Measurable.aestronglyMeasurable
    apply op.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro k
    fun_prop

/-- Each Gram entry includes the scaled first observation and all later
quasi-differenced rows, at any fitted slope. -/
theorem pwGramEntry (n : ℕ) (r : ℝ) (x y : ℕ → ℝ) :
    ∑ j, arWeights r j * (pwScoreComponents n x y j / (n+1 : ℕ)) =
      ((Real.sqrt (1-r^2)*x 0)*(Real.sqrt (1-r^2)*y 0) +
        ∑ t ∈ range n, (x (t+1)-r*x t)*(y (t+1)-r*y t)) / (n+1 : ℕ) := by
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [arCrossProducts]
  rfl

/-- Entrywise consistency suffices for consistency of the full inverse
weight when the population covariance is nonsingular. No finite-sample
rank condition or independence between entries is needed. -/
theorem gmmInverseWeight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (A : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (rank : S.det ≠ 0)
    (entries : ∀ i j, TendstoInMeasure P (fun n ω => A n ω i j) atTop (fun _ => S i j))
    (meas : ∀ n, AEStronglyMeasurable (fun ω => (A n ω)⁻¹) P) :
    TendstoInMeasure P (fun n ω => (A n ω)⁻¹) atTop (fun _ => S⁻¹) := by
  have joint := finiteCoordinateConsistency P A S (fun i =>
    finiteCoordinateConsistency P (fun n ω => A n ω i) (S i) (entries i))
  have cont : ContinuousAt Inv.inv S := continuousAt_matrix_inv S (by
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ rank))
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro ns hn
  obtain ⟨ms,hm,h⟩ := (joint.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hm,h.mono fun ω hw => cont.tendsto.comp hw⟩

/-- Residual covariance consistency for any finite regressor dimension,
under integrable envelopes for the two residual replacement terms. -/
theorem gmmVectorResidualCovariance {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (k : ℕ) (z u : T → ℝ) (x : T → EuclideanSpace ℝ (Fin k)) (mz : Measurable z) (mu : Measurable u) (mx : Measurable x)
    (ia : Integrable (fun ω => z (X 0 ω)*u (X 0 ω)^2) P)
    (ib : Integrable (fun ω => |z (X 0 ω)| * |u (X 0 ω)| * ‖x (X 0 ω)‖) P)
    (ic : Integrable (fun ω => |z (X 0 ω)| * ‖x (X 0 ω)‖^2) P)
    (δ : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (consistent : TendstoInMeasure P δ atTop (fun _ => 0))
    (md : ∀ n, AEMeasurable (δ n) P) :
    TendstoInMeasure P (fun n ω => (∑ i ∈ range n, z (X i ω) *
      (u (X i ω) - ⟪x (X i ω),δ n ω⟫)^2) / n) atTop
      (fun _ => ∫ ω, z (X 0 ω)*u (X 0 ω)^2 ∂P) := by
  let avg := fun (f : T → ℝ) (n : ℕ) (ω : Ω) => (∑ i ∈ range n, f (X i ω))/n
  have ll (f : T → ℝ) (mf : Measurable f) (hi : Integrable (f ∘ X 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => avg f n ω) atTop (𝓝 (∫ ω, f (X 0 ω) ∂P)) :=
    strong_law_ae_real (fun i => f ∘ X i) hi
      (fun i j hij => (ind i j hij).comp mf mf) (fun i => (ident i).comp mf)
  have mX (i : ℕ) := (ident i).aemeasurable_fst
  have zx (i : ℕ) := mz.comp_aemeasurable (mX i)
  have ux (i : ℕ) := mu.comp_aemeasurable (mX i)
  have xx (i : ℕ) := mx.comp_aemeasurable (mX i)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (show AEMeasurable _ P from by fun_prop).aestronglyMeasurable)).2
  intro ns hs
  obtain ⟨ms,hms,hδ⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hδ, ll (fun t => z t*u t^2) (mz.mul (mu.pow_const 2)) ia,
    ll (fun t => |z t| * |u t| * ‖x t‖) (((continuous_abs.measurable.comp mz).mul (continuous_abs.measurable.comp mu)).mul mx.norm) ib, ll (fun t => |z t| * ‖x t‖^2) ((continuous_abs.measurable.comp mz).mul (mx.norm.pow_const 2)) ic]
    with ω hd ha hb hc
  let N := ns ∘ ms
  have hn := (hs.comp hms).tendsto_atTop
  have bound (n : ℕ) :
      |(∑ i ∈ range n, z (X i ω)*(u (X i ω)-⟪x (X i ω),δ n ω⟫)^2)/n -
        avg (fun t => z t*u t^2) n ω| ≤
      avg (fun t => |z t| * |u t| * ‖x t‖) n ω * (2*‖δ n ω‖) +
      avg (fun t => |z t| * ‖x t‖^2) n ω * ‖δ n ω‖^2 := by
    unfold avg
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← sum_sub_distrib]
    simp only [div_mul_eq_mul_div, ← add_div, sum_mul, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    let a := z (X i ω)
    let b := u (X i ω)
    let v := x (X i ω)
    let d := δ n ω
    change |a*(b-⟪v,d⟫)^2-a*b^2| ≤ _
    rw [show a*(b-⟪v,d⟫)^2-a*b^2 = -(2*a*b*⟪v,d⟫)+a*⟪v,d⟫^2 by ring]
    apply (abs_add_le ..).trans
    simp only [abs_neg, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2* |a| * |b| * (‖v‖*‖d‖) + |a| * (‖v‖*‖d‖)^2 := by gcongr <;> exact abs_real_inner_le_norm ..
      _ = _ := by dsimp [a,b,v,d]; ring
  have dn := hd.norm
  have small : Tendsto (fun j => (∑ i ∈ range (N j), z (X i ω)*(u (X i ω)-⟪x (X i ω),δ (N j) ω⟫)^2)/(N j) - avg (fun t => z t*u t^2) (N j) ω) atTop (𝓝 0) := squeeze_zero_norm' (Filter.Eventually.of_forall (fun i => bound (N i)))
    (by simpa [N,Function.comp_def] using
      ((hb.comp hn).mul (dn.const_mul 2)).add ((hc.comp hn).mul (dn.pow 2)))
  simpa [N,Function.comp_def] using small.add (ha.comp hn)

open Matrix
open scoped Matrix

/-- The map taking scaled sample moments to the scaled linear GMM
coefficient error, with Jacobian D and quadratic weight W. -/
noncomputable def gmmMap {q k : ℕ} (D : Matrix (Fin q) (Fin k) ℝ)
    (W : Matrix (Fin q) (Fin q) ℝ) := (Dᵀ * W * D)⁻¹ * (Dᵀ * W)

private theorem continuousAt_gmmMap {q k : ℕ} (D : Matrix (Fin q) (Fin k) ℝ)
    (W : Matrix (Fin q) (Fin q) ℝ) (rank : (Dᵀ * W * D).det ≠ 0) :
    ContinuousAt (fun p => gmmMap p.1 p.2) (D,W) := by
  let H := fun p : Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ => p.1ᵀ * p.2 * p.1
  have ch : Continuous H := by unfold H; fun_prop
  have inv : ContinuousAt Inv.inv (H (D,W)) := continuousAt_matrix_inv _ (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ rank)
  have cg : ContinuousAt (fun p => gmmMap p.1 p.2) (D,W) := by
    have ci : ContinuousAt (fun p => (H p)⁻¹) (D,W) := inv.comp ch.continuousAt
    change ContinuousAt (fun p => (H p)⁻¹ * (p.1ᵀ * p.2)) (D,W)
    fun_prop
  exact cg

/-- The feasible linear GMM coefficient error has the same limit as the
population linear map applied to the limiting moment vector. -/
theorem linearGmmLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (q k : ℕ) (score : ℕ → Ω → Fin q → ℝ) (Z : Ω' → Fin q → ℝ)
    (clt : TendstoInDistribution score atTop Z (fun _ => P) Q)
    (D : Matrix (Fin q) (Fin k) ℝ) (W : Matrix (Fin q) (Fin q) ℝ)
    (rank : (Dᵀ * W * D).det ≠ 0)
    (fit : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ)
    (cons : TendstoInMeasure P fit atTop (fun _ => (D,W)))
    (meas : ∀ n, AEMeasurable (fun ω => gmmMap (fit n ω).1 (fit n ω).2) P)
    (ms : ∀ n, AEStronglyMeasurable (fun ω => gmmMap (fit n ω).1 (fit n ω).2) P) :
    TendstoInDistribution (fun n ω => gmmMap (fit n ω).1 (fit n ω).2 *ᵥ score n ω)
      atTop (fun z => gmmMap D W *ᵥ Z z) (fun _ => P) Q := by
  have cg := continuousAt_gmmMap D W rank
  have limit : TendstoInMeasure P (fun n ω => gmmMap (fit n ω).1 (fit n ω).2) atTop
      (fun _ => gmmMap D W) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff ms).2
    intro ns hn
    obtain ⟨js,hj,ha⟩ := (cons.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨js,hj,ha.mono fun ω hω => cg.tendsto.comp hω⟩
  exact clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (Fin q → ℝ) × (Fin k → Fin q → ℝ) => (p.2 : Matrix (Fin k) (Fin q) ℝ) *ᵥ p.1)
    (by fun_prop) limit meas

/-- For iid rows the empirical linear moment Jacobian converges jointly
with the inverse residual covariance, even on the same observations.
The covariance-entry hypothesis is supplied by gmmVectorResidualCovariance. -/
theorem gmmJointFit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) (q k : ℕ)
    (g : Fin q → Fin k → T → ℝ) (mg : ∀ i j, Measurable (g i j))
    (integ : ∀ i j, Integrable (g i j ∘ X 0) P)
    (A : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ) (S : Matrix (Fin q) (Fin q) ℝ)
    (rank : S.det ≠ 0)
    (entries : ∀ i j, TendstoInMeasure P (fun n ω => A n ω i j) atTop (fun _ => S i j))
    (mi : ∀ n, AEStronglyMeasurable (fun ω => (A n ω)⁻¹) P) :
    let D := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, g i j (X t ω))/n
    let G := Matrix.of fun i j => ∫ ω, g i j (X 0 ω) ∂P
    TendstoInMeasure P (fun n ω => (D n ω, (A n ω)⁻¹)) atTop (fun _ => (G,S⁻¹)) := by
  intro D G
  have ll (i j) := strong_law_ae_real (fun n => g i j ∘ X n) (integ i j)
    (fun a b hab => (ind a b hab).comp (mg i j) (mg i j)) (fun n => (ident n).comp (mg i j))
  have allRows : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 G) := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (ll i))] with ω hw
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hw i j
  have mX (n : ℕ) := (ident n).aemeasurable_fst
  have mD (n : ℕ) : AEStronglyMeasurable (D n) P := by
    change AEStronglyMeasurable (fun ω (i : Fin q) (j : Fin k) =>
      (∑ t ∈ range n, g i j (X t ω))/n) P
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_lambda _
    intro i
    apply aemeasurable_pi_lambda _
    intro j
    fun_prop
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mD n).prodMk (mi n))).2
  intro ns hn
  have inverse := gmmInverseWeight P q A S rank entries mi
  obtain ⟨js,hj,hinv⟩ := (inverse.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js,hj,?_⟩
  filter_upwards [hinv,allRows] with ω hw hd
  exact (hd.comp (hn.comp hj).tendsto_atTop).prodMk_nhds hw

/-- The minimized linear GMM criterion has a quadratic form in the
original score coordinates. Its matrix converges from joint Jacobian
and weight consistency, without assuming a fitted projection limit. -/
noncomputable def jMatrix {q k : ℕ} (D : Matrix (Fin q) (Fin k) ℝ)
    (W : Matrix (Fin q) (Fin q) ℝ) :=
  let R := 1 - D * gmmMap D W
  Rᵀ * W * R

theorem feasibleJQuadraticLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (q k : ℕ) (score : ℕ → Ω → Fin q → ℝ) (Z : Ω' → Fin q → ℝ)
    (clt : TendstoInDistribution score atTop Z (fun _ => P) Q)
    (D : Matrix (Fin q) (Fin k) ℝ) (W : Matrix (Fin q) (Fin q) ℝ)
    (rank : (Dᵀ * W * D).det ≠ 0)
    (fit : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ)
    (cons : TendstoInMeasure P fit atTop (fun _ => (D,W)))
    (meas : ∀ n, AEStronglyMeasurable (fun ω => jMatrix (fit n ω).1 (fit n ω).2) P) :
    TendstoInDistribution (fun n ω => score n ω ⬝ᵥ (jMatrix (fit n ω).1 (fit n ω).2 *ᵥ score n ω))
      atTop (fun z => Z z ⬝ᵥ (jMatrix D W *ᵥ Z z)) (fun _ => P) Q := by
  have cg := continuousAt_gmmMap D W rank
  have cj : ContinuousAt (fun p => jMatrix p.1 p.2) (D,W) := by unfold jMatrix; fun_prop
  have limit : TendstoInMeasure P (fun n ω => jMatrix (fit n ω).1 (fit n ω).2) atTop
      (fun _ => jMatrix D W) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
    intro ns hn
    obtain ⟨js,hj,ha⟩ := (cons.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨js,hj,ha.mono fun ω hω => cj.tendsto.comp hω⟩
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin q) (Fin q) ℝ) := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin q → Fin q → ℝ))
  letI : BorelSpace (Matrix (Fin q) (Fin q) ℝ) := inferInstanceAs (BorelSpace (Fin q → Fin q → ℝ))
  have m (n : ℕ) : AEStronglyMeasurable (fun ω => (jMatrix (fit n ω).1 (fit n ω).2 : Fin q → Fin q → ℝ)) P := meas n
  exact clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (Fin q → ℝ) × (Fin q → Fin q → ℝ) =>
      p.1 ⬝ᵥ ((p.2 : Matrix (Fin q) (Fin q) ℝ) *ᵥ p.1))
    (by fun_prop) limit (fun n => (m n).aemeasurable)

/-- A square-root factor of the weight converts the J quadratic form
exactly to the squared length of the least-squares residual for the
transformed Jacobian. -/
theorem jWhitenedResidual {q k : ℕ} (D : Matrix (Fin q) (Fin k) ℝ)
    (H : Matrix (Fin q) (Fin q) ℝ) (s : Fin q → ℝ) :
    let B := H * D
    let r := (1 - B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (H *ᵥ s)
    s ⬝ᵥ (jMatrix D (Hᵀ * H) *ᵥ s) = r ⬝ᵥ r := by
  intro B r
  let R := 1 - D * gmmMap D (Hᵀ * H)
  have factor : (1 - B * (Bᵀ * B)⁻¹ * Bᵀ) * H = H * R := by
    simp only [R, B, gmmMap, sub_mul, mul_sub, one_mul, mul_one, transpose_mul, Matrix.mul_assoc]
  have hr : r = (H * R) *ᵥ s := by dsimp only [r]; rw [mulVec_mulVec, factor]
  have form : jMatrix D (Hᵀ * H) = (H * R)ᵀ * (H * R) := by
    simp only [jMatrix, R, transpose_mul, Matrix.mul_assoc]
  rw [hr, form, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- For full column rank, the whitened least-squares fitted vector is
the orthogonal projection onto the whitened Jacobian range. -/
theorem whitenedJacobianProjection {q k : ℕ} (B : Matrix (Fin q) (Fin k) ℝ)
    (rank : IsUnit (Bᵀ * B).det) (z : EuclideanSpace ℝ (Fin q)) :
    (Matrix.toLpLin 2 2 B).range.starProjection z =
      WithLp.toLp 2 ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ z.ofLp) := by
  let b := (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ z.ofLp)
  have fit : (B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ z.ofLp = B *ᵥ b := by
    simp only [b, ← mulVec_mulVec]
  have normeq : Bᵀ *ᵥ (z.ofLp - B *ᵥ b) = 0 := by
    rw [mulVec_sub, mulVec_mulVec]
    simp only [b, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ rank,
      Matrix.one_mul, sub_self]
  rw [fit]
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨WithLp.toLp 2 b,rfl⟩
  · apply (Submodule.mem_orthogonal _ _).2
    rintro _ ⟨v,rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (z.ofLp - B *ᵥ b) ⬝ᵥ (B *ᵥ v.ofLp) = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, normeq, zero_dotProduct]

/-- Nonlinear GMM has two sample Jacobians, one at the estimate and one
integrated along the parameter segment. A common probability limit for
both and consistent weights give the coefficient limit in Equation 17. -/
theorem nonlinearGmmLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (q k : ℕ) (score : ℕ → Ω → Fin q → ℝ) (Z : Ω' → Fin q → ℝ)
    (clt : TendstoInDistribution score atTop Z (fun _ => P) Q)
    (D : Matrix (Fin q) (Fin k) ℝ) (W : Matrix (Fin q) (Fin q) ℝ)
    (rank : (Dᵀ * W * D).det ≠ 0)
    (fit : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ)
    (cons : TendstoInMeasure P fit atTop (fun _ => (D,D,W)))
    (err : ℕ → Ω → Fin k → ℝ) :
    let gain := fun (p : Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ) =>
      (p.1ᵀ * p.2.2 * p.2.1)⁻¹ * (p.1ᵀ * p.2.2)
    (∀ n, AEStronglyMeasurable (fun ω => (gain (fit n ω) : Fin k → Fin q → ℝ)) P) →
    (∀ n, ∀ᵐ ω ∂P, err n ω = -(gain (fit n ω) *ᵥ score n ω)) →
    TendstoInDistribution err atTop (fun ω => -(gmmMap D W *ᵥ Z ω)) (fun _ => P) Q := by
  intro gain meas rep
  let gram := fun (p : Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ) =>
    p.1ᵀ * p.2.2 * p.2.1
  have cg : Continuous gram := by dsimp [gram]; fun_prop
  have ci : ContinuousAt Inv.inv (gram (D,D,W)) := continuousAt_matrix_inv _ (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ rank)
  have cinv : ContinuousAt (fun p => (gram p)⁻¹) (D,D,W) := ci.comp cg.continuousAt
  have ca : ContinuousAt gain (D,D,W) := by
    change ContinuousAt (fun p => (gram p)⁻¹ * (p.1ᵀ * p.2.2)) (D,D,W)
    fun_prop
  have limit : TendstoInMeasure P (fun n ω => (gain (fit n ω) : Fin k → Fin q → ℝ)) atTop
      (fun _ => (gmmMap D W : Fin k → Fin q → ℝ)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
    intro ns hn
    obtain ⟨js,hj,ha⟩ := (cons.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨js,hj,ha.mono fun ω hω => ca.tendsto.comp hω⟩
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin k) (Fin q) ℝ) := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin q → ℝ))
  letI : BorelSpace (Matrix (Fin k) (Fin q) ℝ) := inferInstanceAs (BorelSpace (Fin k → Fin q → ℝ))
  have law := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (Fin q → ℝ) × (Fin k → Fin q → ℝ) => -((p.2 : Matrix (Fin k) (Fin q) ℝ) *ᵥ p.1))
    (by fun_prop) limit (fun n => (meas n).aemeasurable)
  exact law.congr (fun n => (rep n).mono fun _ h => h.symm) (Filter.Eventually.of_forall fun _ => rfl)

end EconometricsGuide.FeasibleGLS
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace EconometricsGuide.FeasibleGLS
/-- Residual sandwich variance for the scalar IV-minus-OLS contrast.
The three multipliers are z², zx and x². Both denominator estimates and
the residual slope may use the observations entering the covariance estimate. -/
theorem scalarHausmanVariance {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (R i) (R j) P)
    (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z u : T → ℝ) (mx : Measurable x) (mz : Measurable z) (mu : Measurable u)
    (δ : ℕ → Ω → ℝ) (hδ : TendstoInMeasure P δ atTop (fun _ => 0))
    (md : ∀ n, AEMeasurable (δ n) P) :
    let w : Fin 3 → T → ℝ := ![z*z,z*x,x*x]
    let mean := fun f : T → ℝ => ∫ ω, f (R 0 ω) ∂P
    let avg := fun (f : T → ℝ) (n : ℕ) ω => (∑ i ∈ range n, f (R i ω))/n
    let M := fun j (n : ℕ) ω => (∑ i ∈ range n, w j (R i ω) *
      (u (R i ω) - δ n ω * x (R i ω))^2)/n
    let V := fun j => mean (fun r => w j r * u r ^ 2)
    let contrast := fun (a b c d g : ℝ) => a/d^2 - 2*b/(d*g) + c/g^2
    (∀ j, Integrable (fun ω => w j (R 0 ω)*u (R 0 ω)^2) P) →
    (∀ j, Integrable (fun ω => w j (R 0 ω)*u (R 0 ω)*x (R 0 ω)) P) →
    (∀ j, Integrable (fun ω => w j (R 0 ω)*x (R 0 ω)^2) P) →
    Integrable ((z*x) ∘ R 0) P → Integrable ((x*x) ∘ R 0) P →
    mean (z*x) ≠ 0 → mean (x*x) ≠ 0 →
    TendstoInMeasure P (fun n ω => contrast (M 0 n ω) (M 1 n ω) (M 2 n ω)
      (avg (z*x) n ω) (avg (x*x) n ω)) atTop
      (fun _ => contrast (V 0) (V 1) (V 2) (mean (z*x)) (mean (x*x))) := by
  intro w mean avg M V contrast ia ib ic iz ix dz dx
  have mw (j) : Measurable (w j) := by fin_cases j <;> dsimp [w] <;> fun_prop
  have mr (i : ℕ) := (ident i).aemeasurable_fst
  have entry (j) : TendstoInMeasure P (M j) atTop (fun _ => V j) :=
    gmmResidualCovariance P R ind ident (w j) u x (mw j) mu mx (ia j) (ib j) (ic j) δ hδ md
  have ll (f : T → ℝ) (mf : Measurable f) (hi : Integrable (f ∘ R 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => avg f n ω) atTop (𝓝 (mean f)) :=
    strong_law_ae_real (fun i => f ∘ R i) hi (fun i j h => (ind i j h).comp mf mf)
      (fun i => (ident i).comp mf)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by dsimp [contrast,M,avg]; fun_prop)).2
  intro ns hs
  obtain ⟨a,ha,h0⟩ := ((entry 0).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,h1⟩ := ((entry 1).comp (hs.comp ha).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨c,hc,h2⟩ := ((entry 2).comp ((hs.comp ha).comp hb).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨a ∘ b ∘ c,ha.comp (hb.comp hc),?_⟩
  filter_upwards [h0,h1,h2,ll _ (mz.mul mx) iz,ll _ (mx.mul mx) ix] with ω l0 l1 l2 ld lg
  have hn := (hs.comp (ha.comp (hb.comp hc))).tendsto_atTop
  have d := ld.comp hn
  have g := lg.comp hn
  exact (((l0.comp (hb.comp hc).tendsto_atTop).div (d.pow 2) (pow_ne_zero _ dz)).sub
    (((l1.comp hc.tendsto_atTop).const_mul 2).div (d.mul g) (mul_ne_zero dz dx))).add
    (l2.div (g.pow 2) (pow_ne_zero _ dx))
end EconometricsGuide.FeasibleGLS
open MeasureTheory ProbabilityTheory Filter Matrix Finset RealInnerProductSpace
open scoped Topology
namespace EconometricsGuide.FeasibleGLS
private theorem continuousPairLimit {Ω E F G : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [PseudoMetricSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (P : Measure Ω) [IsFiniteMeasure P] (f : E × F → G) (cf : Continuous f)
    (a : ℕ → Ω → E) (b : ℕ → Ω → F) (x : E) (y : F)
    (ha : TendstoInMeasure P a atTop (fun _ => x))
    (hb : TendstoInMeasure P b atTop (fun _ => y))
    (ma : ∀ n, AEMeasurable (a n) P) (mb : ∀ n, AEMeasurable (b n) P) :
    TendstoInMeasure P (fun n ω => f (a n ω,b n ω)) atTop (fun _ => f (x,y)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (cf.measurable.comp_aemeasurable ((ma n).prodMk (mb n))).aestronglyMeasurable)).2
  intro ns hn
  obtain ⟨js,hj,h₁⟩ := (ha.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨rs,hr,h₂⟩ := (hb.comp (hn.comp hj).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js ∘ rs,hj.comp hr,?_⟩
  filter_upwards [h₁,h₂] with ω h k
  exact (cf.tendsto _).comp ((h.comp hr.tendsto_atTop).prodMk_nhds k)

set_option maxHeartbeats 1600000 in
/-- The full residual sandwich for the IV-minus-OLS difference. Stack the
instrument and regressor coordinates in w and use the signed inverse-moment
blocks as the loading L. This keeps both cross-covariance blocks and allows
all estimated quantities to depend on the same observations. -/
theorem vectorHausmanSandwich {Ω T I : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (R i) (R j) P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (k : ℕ) (w : I → T → ℝ) (u : T → ℝ) (x : T → EuclideanSpace ℝ (Fin k))
    (mw : ∀ i, Measurable (w i)) (mu : Measurable u) (mx : Measurable x)
    (δ : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (hd : TendstoInMeasure P δ atTop (fun _ => 0))
    (md : ∀ n, AEMeasurable (δ n) P)
    (L : ℕ → Ω → Fin k → I → ℝ) (A : Fin k → I → ℝ)
    (hl : TendstoInMeasure P L atTop (fun _ => A)) (ml : ∀ n, AEMeasurable (L n) P) :
    let z := fun i j r => w i r*w j r
    let C := fun (n : ℕ) ω i j => (∑ t ∈ range n, z i j (R t ω) *
      (u (R t ω)-⟪x (R t ω),δ n ω⟫)^2)/n
    let S := fun i j => ∫ ω, z i j (R 0 ω)*u (R 0 ω)^2 ∂P
    let sandwich := fun (a : Fin k → I → ℝ) (c : I → I → ℝ) =>
      fun i j => ∑ h, ∑ l, a i h * c h l * a j l
    (∀ i j, Integrable (fun ω => z i j (R 0 ω)*u (R 0 ω)^2) P) →
    (∀ i j, Integrable (fun ω => |z i j (R 0 ω)| * |u (R 0 ω)| * ‖x (R 0 ω)‖) P) →
    (∀ i j, Integrable (fun ω => |z i j (R 0 ω)| * ‖x (R 0 ω)‖^2) P) →
    TendstoInMeasure P (fun n ω => sandwich (L n ω) (C n ω)) atTop (fun _ => sandwich A S) := by
  intro z C S sandwich ia ib ic
  have entries (i j) := gmmVectorResidualCovariance P R ind ident k (z i j) u x
    ((mw i).mul (mw j)) mu mx (ia i j) (ib i j) (ic i j) δ hd md
  have hc : TendstoInMeasure P C atTop (fun _ => S) :=
    finiteCoordinateConsistency P C S fun i =>
      finiteCoordinateConsistency P _ _ (entries i)
  have cs : Continuous (fun p : (Fin k → I → ℝ) × (I → I → ℝ) => sandwich p.1 p.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro h _
    apply continuous_finsetSum
    intro l _
    change Continuous (fun p : (Fin k → I → ℝ) × (I → I → ℝ) =>
      p.1 i h * p.2 h l * p.1 j l)
    fun_prop
  have mr (t : ℕ) := (ident t).aemeasurable_fst
  have mc (n : ℕ) : AEMeasurable (C n) P := by
    apply AEMeasurable.of_eval
    intro i
    apply AEMeasurable.of_eval
    intro j
    have zw (t : ℕ) := ((mw i).mul (mw j)).comp_aemeasurable (mr t)
    have uw (t : ℕ) := mu.comp_aemeasurable (mr t)
    have xw (t : ℕ) := mx.comp_aemeasurable (mr t)
    change AEMeasurable (fun ω => (∑ t ∈ range n, (w i (R t ω)*w j (R t ω)) *
      (u (R t ω)-⟪x (R t ω),δ n ω⟫)^2)/n) P
    apply AEMeasurable.div _ aemeasurable_const
    exact Finset.aemeasurable_fun_sum (range n) fun t _ =>
      (zw t).mul (((uw t).sub (continuous_inner.measurable.comp_aemeasurable ((xw t).prodMk (md n)))).pow_const 2)
  exact continuousPairLimit P _ cs L C A S hl hc ml mc

/-- For exactly identified IV and OLS the loading of their difference stacks
the inverse instrument cross moment and the negative inverse regressor Gram.
Entrywise consistency suffices even when the two estimates share observations. -/
theorem hausmanInverseLoadings {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ)
    (D G : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ) (d g : Matrix (Fin k) (Fin k) ℝ)
    (rd : d.det ≠ 0) (rg : g.det ≠ 0)
    (hd : ∀ i j, TendstoInMeasure P (fun n ω => D n ω i j) atTop (fun _ => d i j))
    (hg : ∀ i j, TendstoInMeasure P (fun n ω => G n ω i j) atTop (fun _ => g i j))
    (md : ∀ n, AEStronglyMeasurable (fun ω => (D n ω)⁻¹) P)
    (mg : ∀ n, AEStronglyMeasurable (fun ω => (G n ω)⁻¹) P) :
    let block := fun (a b : Matrix (Fin k) (Fin k) ℝ) i =>
      Sum.elim (a i) (fun j => -b i j)
    TendstoInMeasure P (fun n ω => block (D n ω)⁻¹ (G n ω)⁻¹) atTop
      (fun _ => block d⁻¹ g⁻¹) := by
  intro block
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin k) (Fin k) ℝ) := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin k → ℝ))
  letI : BorelSpace (Matrix (Fin k) (Fin k) ℝ) := inferInstanceAs (BorelSpace (Fin k → Fin k → ℝ))
  have ld : TendstoInMeasure P (fun n ω => (fun i j => ((D n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ) i j)) atTop (fun _ => (fun i j => (d⁻¹ : Matrix (Fin k) (Fin k) ℝ) i j)) := gmmInverseWeight P k D d rd hd md
  have lg : TendstoInMeasure P (fun n ω => (fun i j => ((G n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ) i j)) atTop (fun _ => (fun i j => (g⁻¹ : Matrix (Fin k) (Fin k) ℝ) i j)) := gmmInverseWeight P k G g rg hg mg
  apply finiteCoordinateConsistency
  intro i
  apply finiteCoordinateConsistency
  intro j
  cases j with
  | inl j =>
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      (((md n).aemeasurable.eval i).eval j).aestronglyMeasurable)).2
    intro ns hn
    obtain ⟨js,hj,h⟩ := (ld.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨js,hj,h.mono fun ω hw => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw i) j⟩
  | inr j =>
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      ((((mg n).aemeasurable.eval i).eval j).neg).aestronglyMeasurable)).2
    intro ns hn
    obtain ⟨js,hj,h⟩ := (lg.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨js,hj,h.mono fun ω hw => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw i) j).neg⟩
end EconometricsGuide.FeasibleGLS
open Matrix MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology Matrix
open scoped Matrix.Norms.Elementwise
namespace EconometricsGuide.FeasibleGLS
/-- For pairwise independent, identically distributed records the empirical
instrument-regressor moment and inverse instrument Gram converge jointly.
Only the population instrument Gram must be nonsingular. -/
theorem instrumentMomentLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (R i) (R j) P)
    (ident : ∀ i, IdentDistrib (R i) (R 0) P P) (q k : ℕ)
    (z : Fin q → T → ℝ) (x : Fin k → T → ℝ)
    (mz : ∀ i, Measurable (z i)) (mx : ∀ i, Measurable (x i))
    (zx : ∀ i j, Integrable ((z i*x j) ∘ R 0) P)
    (zz : ∀ i j, Integrable ((z i*z j) ∘ R 0) P) :
    let D := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*x j (R t ω))/n
    let A := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*z j (R t ω))/n
    let G := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*x j (R 0 ω) ∂P
    let Q := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*z j (R 0 ω) ∂P
    Q.det ≠ 0 → (∀ n, AEStronglyMeasurable (fun ω => (A n ω)⁻¹) P) →
    TendstoInMeasure P (fun n ω => (D n ω, (A n ω)⁻¹)) atTop (fun _ => (G,Q⁻¹)) := by
  intro D A G Q rank mi
  apply gmmJointFit P R ind ident q k (fun i j => z i*x j) (fun i j => (mz i).mul (mx j)) zx A Q rank _ mi
  intro i j
  have m (t : ℕ) := (ident t).aemeasurable_fst
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    change AEStronglyMeasurable (fun ω => (∑ t ∈ range n, z i (R t ω)*z j (R t ω))/(n:ℝ)) P
    fun_prop
  · exact strong_law_ae_real (fun n => (z i*z j) ∘ R n) (zz i j)
      (fun a b hab => (ind a b hab).comp ((mz i).mul (mz j)) ((mz i).mul (mz j)))
      (fun n => (ident n).comp ((mz i).mul (mz j)))
/-- The normalized 2SLS score representation has the population loading
limit under an instrument-score CLT and integrable empirical design moments. -/
theorem twoStageSampleScoreLimit {Ω Ω' T : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (R i) (R j) P)
    (ident : ∀ i, IdentDistrib (R i) (R 0) P P) (q k : ℕ) (L : Measure Ω') [IsProbabilityMeasure L]
    (u : T → ℝ) (V : Ω' → Fin q → ℝ)
    (z : Fin q → T → ℝ) (x : Fin k → T → ℝ)
    (mz : ∀ i, Measurable (z i)) (mx : ∀ i, Measurable (x i))
    (zx : ∀ i j, Integrable ((z i*x j) ∘ R 0) P)
    (zz : ∀ i j, Integrable ((z i*z j) ∘ R 0) P) :
    let D := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*x j (R t ω))/n
    let A := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*z j (R t ω))/n
    let G := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*x j (R 0 ω) ∂P
    let Q := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*z j (R 0 ω) ∂P
    let score := fun (n : ℕ) ω (i : Fin q) =>
      (∑ t ∈ range n, z i (R t ω)*u (R t ω))/Real.sqrt n
    TendstoInDistribution score atTop V (fun _ => P) L →
    Q.det ≠ 0 → (Gᵀ*Q⁻¹*G).det ≠ 0 →
    (∀ n, AEStronglyMeasurable (fun ω => (A n ω)⁻¹) P) →
    (∀ n, AEStronglyMeasurable (fun ω => gmmMap (D n ω) (A n ω)⁻¹) P) →
    TendstoInDistribution (fun n ω => gmmMap (D n ω) (A n ω)⁻¹ *ᵥ score n ω)
      atTop (fun ω => gmmMap G Q⁻¹ *ᵥ V ω) (fun _ => P) L := by
  intro D A G Q score clt rankQ rankG mi mg
  have fit := instrumentMomentLimit P R ind ident q k z x mz mx zx zz rankQ mi
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin k) (Fin q) ℝ) := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin q → ℝ))
  letI : BorelSpace (Matrix (Fin k) (Fin q) ℝ) := inferInstanceAs (BorelSpace (Fin k → Fin q → ℝ))
  exact linearGmmLimit P L q k score V clt G Q⁻¹ rankG
    (fun n ω => (D n ω,(A n ω)⁻¹)) fit (fun n => (mg n).aemeasurable) mg
end EconometricsGuide.FeasibleGLS
open Matrix MeasureTheory ProbabilityTheory Filter Finset EconometricsGuide.FeasibleGLS
open scoped Matrix Topology Matrix.Norms.Elementwise
namespace EconometricsGuide.FeasibleGLS
/-- A two-coordinate normalized score equation transfers a joint score
limit to the fitted root under entrywise information consistency. Finite
sample information may be singular. -/
theorem coxMatrixRootLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (U err : ℕ → Ω → Fin 2 → ℝ) (Z : Ω' → Fin 2 → ℝ)
    (law : TendstoInDistribution U atTop Z (fun _ => P) Q)
    (H : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (rank : J.det ≠ 0)
    (entries : ∀ i j, TendstoInMeasure P (fun n ω => H n ω i j) atTop (fun _ => J i j))
    (mi : ∀ n, AEStronglyMeasurable (fun ω => (H n ω)⁻¹) P)
    (me : ∀ n, AEMeasurable (err n) P)
    (eqn : ∀ n, ∀ᵐ ω ∂P, (H n ω) *ᵥ err n ω = U n ω) :
    TendstoInDistribution err atTop (fun z => J⁻¹ *ᵥ Z z) (fun _ => P) Q := by
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
  letI : BorelSpace (Matrix (Fin 2) (Fin 2) ℝ) := inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℝ))
  have inv := gmmInverseWeight P 2 H J rank entries mi
  have proxy := law.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => (p.2 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ p.1)
    (by fun_prop) inv (fun n => (mi n).aemeasurable)
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ proxy _ me
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((me n).sub (proxy.forall_aemeasurable n)).aestronglyMeasurable)).2
  intro ns hn
  have joint := finiteCoordinateConsistency P H J (fun i =>
    finiteCoordinateConsistency P (fun n ω => H n ω i) (J i) (entries i))
  obtain ⟨js,hj,ha⟩ := (joint.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js,hj,?_⟩
  filter_upwards [ha,ae_all_iff.mpr eqn] with ω hω he
  have det := (continuous_id.matrix_det.continuousAt.tendsto.comp hω).eventually
    (isOpen_ne.mem_nhds rank)
  apply tendsto_const_nhds.congr'
  filter_upwards [det] with r hr
  let n := ns (js r)
  change (H n ω).det ≠ 0 at hr
  change 0 = err n ω - (H n ω)⁻¹ *ᵥ U n ω
  rw [← he n,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),one_mulVec,sub_self]
end EconometricsGuide.FeasibleGLS
