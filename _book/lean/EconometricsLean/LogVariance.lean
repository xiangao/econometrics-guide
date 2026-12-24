import Mathlib
import EconometricsLean.LinearEstimators
import EconometricsLean.Covariance

open MeasureTheory Filter

namespace EconometricsGuide.LogVariance

/-- For the population disturbance, a common conditional log moment of the
standardized shock shifts the log variance regression by a constant. -/
theorem logVarianceRegression {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (scale shock v : Ω → ℝ) (c : ℝ)
    (hs : ∀ᵐ w ∂μ, scale w ≠ 0) (he : ∀ᵐ w ∂μ, shock w ≠ 0)
    (hv : ∀ᵐ w ∂μ, Real.log ((scale w)^2) = v w)
    (hvm : StronglyMeasurable[m] v) (hvi : Integrable v μ)
    (hi : Integrable (fun w => Real.log ((shock w)^2)) μ)
    (hc : μ[fun w => Real.log ((shock w)^2)|m] =ᵐ[μ] fun _ => c) :
    μ[fun w => Real.log ((scale w * shock w)^2)|m] =ᵐ[μ] fun w => v w + c := by
  have split : (fun w => Real.log ((scale w * shock w)^2)) =ᵐ[μ]
      v + (fun w => Real.log ((shock w)^2)) := by
    filter_upwards [hs, he, hv] with w h₁ h₂ h₃
    simp only [mul_pow, Real.log_mul (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂), h₃, Pi.add_apply]
  have h := (condExp_congr_ae (m := m) split).trans (condExp_add hvi hi m)
  rw [condExp_of_stronglyMeasurable hm hvm hvi] at h
  filter_upwards [h, hc] with w hw cw
  simpa only [Pi.add_apply, cw] using hw

private theorem logIncrement {a b t : ℝ} (ht : 0 < t) (ha : t ≤ a) (hb : t ≤ b) :
    Real.log a - Real.log b ≤ |a-b| / t := by
  have ap := ht.trans_le ha
  have bp := ht.trans_le hb
  rw [← Real.log_div ap.ne' bp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos ap bp)).trans
  calc
    a / b - 1 = (a-b)/b := by field_simp
    _ ≤ |a-b|/b := div_le_div_of_nonneg_right (le_abs_self _) bp.le
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) ht hb

/-- A finite-sample bound for replacing squared errors by squared fitted
residuals in one auxiliary-regression score. The denominator is local to
each observation, so small residuals receive their actual penalty. -/
theorem logScoreReplacement {n : ℕ} (z u r : Fin n → ℝ)
    (hu : ∀ i, u i ≠ 0) (hr : ∀ i, r i ≠ 0) :
    |∑ i, z i * (Real.log ((r i)^2) - Real.log ((u i)^2))| ≤
    ∑ i, |z i| * (|(r i)^2 - (u i)^2| / min ((r i)^2) ((u i)^2)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := lt_min (sq_pos_of_ne_zero (hr i)) (sq_pos_of_ne_zero (hu i))
  apply abs_le.mpr
  constructor
  · have rev := logIncrement h (min_le_right _ _) (min_le_left _ _)
    rw [abs_sub_comm] at rev
    linarith
  · exact logIncrement h (min_le_left _ _) (min_le_right _ _)

/-- Pathwise sufficient conditions for log-score replacement. Squared
residual errors vanish uniformly and the average regressor magnitude
weighted by the reciprocal smaller square stays bounded. -/
theorem averageLogScoreReplacement (z u r : (n : ℕ) → Fin n → ℝ)
    (rate : ℕ → ℝ) (C : ℝ) (hrate : Tendsto rate atTop (nhds 0))
    (hu : ∀ n i, u n i ≠ 0) (hr : ∀ n i, r n i ≠ 0)
    (hd : ∀ n i, |(r n i)^2 - (u n i)^2| ≤ rate n)
    (hb : ∀ n, (∑ i, |z n i| / min ((r n i)^2) ((u n i)^2)) / n ≤ C) :
    Tendsto (fun n => (∑ i, z n i * (Real.log ((r n i)^2) -
      Real.log ((u n i)^2))) / (n : ℝ)) atTop (nhds 0) := by
  apply squeeze_zero_norm' _ (by simpa using hrate.mul_const C)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < n := by omega
  have hpos := (abs_nonneg _).trans (hd n ⟨0,hp⟩)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  calc
    _ ≤ (∑ i, |z n i| * (|(r n i)^2 - (u n i)^2| /
        min ((r n i)^2) ((u n i)^2))) / n :=
      div_le_div_of_nonneg_right (logScoreReplacement _ _ _ (hu n) (hr n)) (Nat.cast_nonneg _)
    _ ≤ (∑ i, rate n * (|z n i| / min ((r n i)^2) ((u n i)^2))) / n := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      rw [mul_div_assoc', mul_comm |z n i|, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hd n i) (abs_nonneg _))
        (le_min (sq_nonneg _) (sq_nonneg _))
    _ ≤ rate n * C := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hb n) hpos

open Matrix EconometricsGuide.OLS
open scoped Matrix

/-- A design forces a zero OLS residual at row i for every response exactly
when its column space contains that row's coordinate vector. -/
theorem alwaysZeroResidual_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (X : Matrix n k ℝ) (i : n) :
    (∀ (y : n → ℝ) b, (∀ c, ssr X y b ≤ ssr X y c) → (y - X *ᵥ b) i = 0) ↔
      ∃ d, X *ᵥ d = Pi.single i 1 := by
  have orth (y b) (h : ∀ c, ssr X y b ≤ ssr X y c) (d : k → ℝ) :
      (y - X *ᵥ b) ⬝ᵥ (X *ᵥ d) = 0 := by
    have hn := (minimizesSSR_iff_normal X y b).1 h
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, hn, sub_self, zero_dotProduct]
  constructor
  · intro hz
    let e : n → ℝ := Pi.single i 1
    obtain ⟨b,hb⟩ := exists_minimizer X e
    have h₁ : (e - X *ᵥ b) ⬝ᵥ e = 0 := by simpa [e, dotProduct_single] using hz e b hb
    have h₂ : (e - X *ᵥ b) ⬝ᵥ (e - X *ᵥ b) = 0 := by
      rw [dotProduct_sub, h₁, orth e b hb b, sub_self]
    exact ⟨b, (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h₂)).symm⟩
  · rintro ⟨d,hd⟩ y b hb
    simpa [hd, dotProduct_single] using orth y b hb d

/-- With errors bounded away from zero, uniformly small fitted-value errors
preserve the normalized log-variance score for bounded auxiliary regressors.
No upper bound on the disturbances is needed. -/
theorem logScoreAwayFromZero (z u delta : (n : ℕ) → Fin n → ℝ)
    (c M : ℝ) (hc : 0 < c) (rate : ℕ → ℝ) (small : Tendsto rate atTop (nhds 0))
    (lower : ∀ n i, c ≤ |u n i|) (design : ∀ n i, |z n i| ≤ M)
    (fit : ∀ n i, |delta n i| ≤ rate n) :
    Tendsto (fun n => (∑ i, z n i * (Real.log ((u n i - delta n i)^2) -
      Real.log ((u n i)^2)))/(n:ℝ)) atTop (nhds 0) := by
  have half : 0 < c/2 := half_pos hc
  apply squeeze_zero_norm' _ (by simpa using small.const_mul (M*(2/(c/2))))
  filter_upwards [small.eventually_lt_const half, eventually_ge_atTop 1] with n hn hn1
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have term (i : Fin n) :
      |z n i * (Real.log ((u n i-delta n i)^2) - Real.log ((u n i)^2))| ≤
      M*(2/(c/2))*rate n := by
    let a := |u n i-delta n i|
    let b := |u n i|
    have diff : |a-b| ≤ rate n := by
      simpa [a,b] using (abs_abs_sub_abs_le_abs_sub (u n i-delta n i) (u n i)).trans
        (by simpa using fit n i)
    have hb : c ≤ b := lower n i
    have ha : c/2 ≤ a := by linarith [(abs_le.mp diff).1]
    have hb' : c/2 ≤ b := by linarith
    have logbound : |Real.log a - Real.log b| ≤ rate n/(c/2) := by
      have h := div_le_div_of_nonneg_right diff half.le
      have ab := logIncrement half ha hb'
      have ba := logIncrement half hb' ha
      rw [abs_sub_comm b a] at ba
      exact abs_le.mpr ⟨by linarith, ab.trans h⟩
    rw [abs_mul, Real.log_pow, Real.log_pow]
    have hlog : |Real.log (u n i-delta n i) - Real.log (u n i)| ≤ rate n/(c/2) := by
      simpa [a,b,Real.log_abs] using logbound
    norm_num only [Nat.cast_ofNat] 
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ M*(2*(rate n/(c/2))) := mul_le_mul (design n i)
        (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity) ((abs_nonneg _).trans (design n i))
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos np]
  apply (div_le_iff₀ np).2
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => term i).trans
    (by simp [mul_comm]))

/-- If r = u(1+e) and |e| ≤ 1/2, the change in the log-square score is
controlled by the weighted average absolute relative error. The nonzero
disturbances u may approach zero arbitrarily closely. -/
theorem relativeLogScoreBound {n : ℕ} (z u e : Fin n → ℝ)
    (hu : ∀ i, u i ≠ 0) (he : ∀ i, |e i| ≤ 1/2) :
    |(∑ i, z i * (Real.log ((u i*(1+e i))^2) - Real.log ((u i)^2)))/(n:ℝ)| ≤
      4*((∑ i, |z i| * |e i|)/(n:ℝ)) := by
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← mul_div_assoc,
    Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  have half : (1/2:ℝ) ≤ 1+e i := by linarith [(abs_le.mp (he i)).1]
  have pos : 0 < 1+e i := by linarith
  have f := logIncrement (by norm_num : (0:ℝ)<1/2) half (by norm_num : (1/2:ℝ) ≤ 1)
  have b := logIncrement (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ) ≤ 1) half
  rw [abs_sub_comm] at b
  simp only [Real.log_one, sub_zero, zero_sub, add_sub_cancel_left] at f b
  have h : |Real.log (1+e i)| ≤ |e i|/(1/2) := abs_le.mpr ⟨by linarith, f⟩
  rw [mul_pow, Real.log_mul (pow_ne_zero _ (hu i)) (pow_ne_zero _ pos.ne'),
    add_sub_cancel_left, Real.log_pow, abs_mul, abs_mul]
  norm_num
  calc
    _ ≤ |z i| * (2*(|e i|/(1/2))) := by gcongr
    _ = _ := by ring

/-- A consistent finite-dimensional first-stage coefficient suffices when each
design coordinate divided by the true error is uniformly bounded. The
disturbances can be arbitrarily small in absolute value. -/
theorem regressionRelativeLogLimit {k : Type*} [Fintype k]
    (X : (n : ℕ) → Matrix (Fin n) k ℝ) (z u : (n : ℕ) → Fin n → ℝ)
    (d : ℕ → k → ℝ) (C M : ℝ) (hu : ∀ n i, u n i ≠ 0)
    (design : ∀ n i j, |X n i j / u n i| ≤ C)
    (aux : ∀ n i, |z n i| ≤ M) (consistent : ∀ j, Tendsto (fun n => d n j) atTop (nhds 0)) :
    Tendsto (fun n => (∑ i, z n i * (Real.log ((u n i - (X n *ᵥ d n) i)^2) -
      Real.log ((u n i)^2)))/(n:ℝ)) atTop (nhds 0) := by
  let e := fun n (i : Fin n) => -((X n *ᵥ d n) i / u n i)
  let rate := fun n => ∑ j, C * |d n j|
  have small : Tendsto rate atTop (nhds 0) := by
    simpa [rate] using tendsto_finset_sum Finset.univ (fun j _ => ((consistent j).abs).const_mul C)
  have bound (n) (i : Fin n) : |e n i| ≤ rate n := by
    simp only [e, abs_neg, Matrix.mulVec, dotProduct, Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro j _
    rw [show X n i j * d n j / u n i = (X n i j / u n i) * d n j by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (design n i j) (abs_nonneg _)
  apply squeeze_zero_norm' _ (by simpa using small.const_mul (4*M))
  filter_upwards [small.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop 1] with n half positive
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have residual (i : Fin n) : u n i * (1+e n i) = u n i - (X n *ᵥ d n) i := by
    dsimp [e]; field_simp [hu n i]; ring
  have h := relativeLogScoreBound (z n) (u n) (e n) (hu n) (fun i => (bound n i).trans half.le)
  simp_rw [residual] at h
  rw [Real.norm_eq_abs]
  apply h.trans
  have avg : (∑ i, |z n i| * |e n i|)/(n:ℝ) ≤ M*rate n := by
    apply (div_le_iff₀ hn).2
    calc
      _ ≤ ∑ _i : Fin n, M*rate n := Finset.sum_le_sum fun i _ =>
        mul_le_mul (aux n i) (bound n i) (abs_nonneg _) ((abs_nonneg _).trans (aux n i))
      _ = _ := by simp [mul_comm]
  linarith only [avg, show 4*M*rate n = 4*(M*rate n) by ring]

/-- Logarithmic shortfall below a positive cutoff, for a nonzero residual. -/
noncomputable def logShortfall (c x : ℝ) := Real.log (max c |x|) - Real.log |x|

/-- Truncation in the proof only. The response in the variance regression
remains the original log square. Small errors enter through their average
logarithmic shortfalls rather than inverse powers of each error. -/
theorem logScoreShortfallBound {n : ℕ} (z u r : Fin n → ℝ) (c : ℝ) (hc : 0 < c)
    (hu : ∀ i, u i ≠ 0) (hr : ∀ i, r i ≠ 0) :
    |(∑ i, z i * (Real.log ((r i)^2) - Real.log ((u i)^2)))/(n:ℝ)| ≤
    (∑ i, 2*|z i| * (|r i-u i|/c + logShortfall c (r i) + logShortfall c (u i)))/(n:ℝ) := by
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  let a := max c |r i|
  let b := max c |u i|
  have diff : |a-b| ≤ |r i-u i| := by
    dsimp [a,b]
    simpa only [max_comm c] using (abs_max_sub_max_le_abs |r i| |u i| c).trans
      (abs_abs_sub_abs_le_abs_sub _ _)
  have f := logIncrement hc (le_max_left c |r i|) (le_max_left c |u i|)
  have g := logIncrement hc (le_max_left c |u i|) (le_max_left c |r i|)
  rw [abs_sub_comm] at g
  have dr := Real.log_le_log (abs_pos.mpr (hr i)) (le_max_right c |r i|)
  have du := Real.log_le_log (abs_pos.mpr (hu i)) (le_max_right c |u i|)
  have rhs := div_le_div_of_nonneg_right diff hc.le
  dsimp [a,b] at rhs
  have h : abs (Real.log |r i| - Real.log |u i|) ≤
      |r i-u i|/c + logShortfall c (r i) + logShortfall c (u i) := by
    unfold logShortfall
    apply abs_le.mpr
    constructor <;> linarith
  simp only [Real.log_abs] at h
  rw [Real.log_pow, Real.log_pow, ← mul_sub, abs_mul, abs_mul]
  norm_num
  calc
    _ ≤ |z i| * (2*(|r i-u i|/c + logShortfall c (r i) + logShortfall c (u i))) := by gcongr
    _ = _ := by ring

/-- A finite negative moment controls the expected log shortfall. The
exponent may lie strictly below one, as for errors with bounded density
near zero. This applies separately to the true and fitted disturbances. -/
theorem expectedLogShortfall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (meas : Measurable X) (nonzero : ∀ᵐ ω ∂P, X ω ≠ 0)
    (c p : ℝ) (hc : 0 < c) (hp : 0 < p)
    (moment : Integrable (fun ω => (|X ω| ^ p)⁻¹) P) :
    Integrable (fun ω => logShortfall c (X ω)) P ∧
    (∫ ω, logShortfall c (X ω) ∂P) ≤ (c^p/p)*(∫ ω, (|X ω| ^ p)⁻¹ ∂P) := by
  have dom : ∀ᵐ ω ∂P, ‖logShortfall c (X ω)‖ ≤ (c^p/p)*(|X ω| ^ p)⁻¹ := by
    filter_upwards [nonzero] with ω hω
    have hx := abs_pos.mpr hω
    have pos := Real.log_le_log hx (le_max_right c |X ω|)
    rw [Real.norm_eq_abs, logShortfall, abs_of_nonneg (sub_nonneg.mpr pos)]
    by_cases h : c ≤ |X ω|
    · rw [max_eq_right h, sub_self]
      positivity
    rw [max_eq_left (le_of_not_ge h), ← Real.log_div hc.ne' hx.ne']
    have bound := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos hc hx) p)
    rw [Real.log_rpow (div_pos hc hx), Real.div_rpow hc.le hx.le] at bound
    have upper : Real.log (c/|X ω|) ≤ (c^p / |X ω|^p)/p := by
      apply (le_div_iff₀ hp).2
      linarith
    convert upper using 1 <;> ring
  have hint := moment.const_mul (c^p/p)
  have sm : AEStronglyMeasurable (fun ω => logShortfall c (X ω)) P := by
    unfold logShortfall
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hs := hint.mono' sm dom
  refine ⟨hs, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hs hint (dom.mono fun ω h => (le_abs_self _).trans h)

/-- A residual's second moment in a fixed full-rank design with centered
spherical disturbances is the disturbance variance times one minus leverage. -/
theorem residualLeverageMoment {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype k] [DecidableEq n] [DecidableEq k] (P : Measure Ω)
    (X : Matrix n k ℝ) (full : IsUnit (Xᵀ*X).det) (u : n → Ω → ℝ) (v : ℝ)
    (hi : ∀ i j, Integrable (fun ω => u i ω * u j ω) P)
    (spherical : ∀ i j, (∫ ω, u i ω * u j ω ∂P) = (v • (1 : Matrix n n ℝ)) i j)
    (i : n) :
    let H := X * LinearEstimators.leftInverse X
    let M := 1-H
    (∫ ω, ((M *ᵥ (fun j => u j ω)) i)^2 ∂P) = v*(1-H i i) := by
  intro H M
  have proj := LinearEstimators.projectionPair X full (0 : n → ℝ)
  have hH : Hᵀ = H := proj.1
  have hM : Mᵀ = M := by simp [M, transpose_sub, hH]
  have idem : M*M = M := proj.2.1
  have cov : (Matrix.of fun a b => ∫ ω, u a ω * u b ω ∂P) = v • (1 : Matrix n n ℝ) :=
    Matrix.ext fun a b => spherical a b
  rw [show (fun ω => ((M *ᵥ (fun j => u j ω)) i)^2) =
    (fun ω => (M *ᵥ (fun j => u j ω)) i * (M *ᵥ (fun j => u j ω)) i) by simp [pow_two],
    Covariance.sandwichEntry M u hi i i, cov, hM, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, idem]
  simp [M]

/-- If the residual at each row has a common standardized marginal law,
a lower bound on its scale gives one inverse-moment bound for all rows.
In a spherical Gaussian regression the row scale is σ sqrt(1-hᵢᵢ). -/
theorem residualScaleNegativeMoment {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : I → Ω → ℝ) (Z : Ω → ℝ) (s : I → ℝ) (a p : ℝ) (ha : 0 < a) (hp : 0 < p)
    (lower : ∀ i, a ≤ s i)
    (law : ∀ i, ProbabilityTheory.IdentDistrib (r i) (fun ω => s i * Z ω) P P)
    (moment : Integrable (fun ω => (|Z ω| ^ p)⁻¹) P) :
    ∀ i, Integrable (fun ω => (|r i ω| ^ p)⁻¹) P ∧
      (∫ ω, (|r i ω| ^ p)⁻¹ ∂P) ≤ (a^p)⁻¹ * ∫ ω, (|Z ω| ^ p)⁻¹ ∂P := by
  intro i
  let f := fun x : ℝ => (|x| ^ p)⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have h := (law i).comp hf
  have hs := ha.trans_le (lower i)
  have scaled : (fun ω => f (s i * Z ω)) = fun ω => ((s i)^p)⁻¹ * f (Z ω) := by
    funext ω
    simp [f, abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _), mul_comm]
  constructor
  · apply h.integrable_iff.2
    change Integrable (fun ω => f (s i * Z ω)) P
    rw [scaled]
    exact moment.const_mul _
  · change (∫ ω, f (r i ω) ∂P) ≤ _
    calc
      _ = ∫ ω, f (s i * Z ω) ∂P := h.integral_eq
      _ = _ := by rw [scaled, integral_const_mul]
      _ ≤ (a^p)⁻¹ * ∫ ω, (|Z ω| ^ p)⁻¹ ∂P := by
        apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun ω => by positivity)
        exact inv_anti₀ (Real.rpow_pos_of_pos ha p) (Real.rpow_le_rpow ha.le (lower i) hp.le)

open ProbabilityTheory Set

/-- The inverse absolute moment needed for log-score replacement is finite
for a standard Gaussian at every order strictly between zero and one. -/
theorem standardGaussianNegativeMoment (p : ℝ) (hp : 0 < p) (hlt : p < 1) :
    Integrable (fun x : ℝ => (|x| ^ p)⁻¹) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
  let f := fun x : ℝ => (|x| ^ p)⁻¹ * gaussianPDFReal 0 1 x
  change Integrable _ volume
  simp only [toReal_gaussianPDF]
  change Integrable f volume
  have right : IntegrableOn f (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
      (show -1 < -p by linarith)
    apply (h.const_mul (Real.sqrt (2*Real.pi))⁻¹).congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    have xpos : 0 ≤ x := le_of_lt hx
    dsimp [f, gaussianPDFReal]
    rw [abs_of_nonneg xpos, Real.rpow_neg xpos]
    norm_num
    ring_nf
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0:ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, right⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, f, gaussianPDFReal, neg_preimage, neg_Iio] using right

/-- Under the unit-contrast characterization of spherical standard Gaussian
errors, dividing an OLS residual by its leverage-adjusted scale gives a
standard Gaussian whenever the leverage is strictly below one. -/
theorem standardizedResidualLaw {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype k] [DecidableEq n] [DecidableEq k] (P : Measure Ω)
    (X : Matrix n k ℝ) (full : IsUnit (Xᵀ*X).det) (Z : Ω → n → ℝ)
    (normal : ∀ w : n → ℝ, w ⬝ᵥ w = 1 →
      P.map (fun ω => w ⬝ᵥ Z ω) = gaussianReal 0 1) (σ : ℝ) (hs : 0 < σ) (i : n) :
    let H := X * LinearEstimators.leftInverse X
    let M := 1-H
    H i i < 1 → P.map (fun ω => (M *ᵥ (σ • Z ω)) i /
      (σ * Real.sqrt (1-H i i))) = gaussianReal 0 1 := by
  intro H M hi
  have proj := LinearEstimators.projectionPair X full (0 : n → ℝ)
  have hH : Hᵀ = H := proj.1
  have sym : Mᵀ = M := by simp [M, transpose_sub, hH]
  have idem : M*M = M := proj.2.1
  have normRow : M i ⬝ᵥ M i = 1-H i i := by
    have eq := congrArg (fun A : Matrix n n ℝ => A i i)
      (show M*Mᵀ = M by rw [sym,idem])
    change M i ⬝ᵥ M i = M i i at eq
    simpa only [M, Matrix.sub_apply, Matrix.one_apply_eq] using eq
  let a := Real.sqrt (1-H i i)
  have positive : 0 < a := Real.sqrt_pos.2 (sub_pos.mpr hi)
  have sq : a*a = 1-H i i := Real.mul_self_sqrt (sub_nonneg.mpr hi.le)
  have unit : (a⁻¹ • M i) ⬝ᵥ (a⁻¹ • M i) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, normRow, ← sq]
    simp [smul_eq_mul, positive.ne', ← mul_assoc]
  convert normal (a⁻¹ • M i) unit using 2
  funext ω
  rw [mulVec_smul, Pi.smul_apply, smul_dotProduct]
  change σ * (M i ⬝ᵥ Z ω) / (σ*a) = a⁻¹ * (M i ⬝ᵥ Z ω)
  field_simp; ring

/-- For uncorrelated heteroskedastic disturbances the residual variance is
a weighted sum of the disturbance variances. A common lower variance bound
survives residualization with a factor of one minus the row leverage. -/
theorem heteroskedasticResidualMoment {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype k] [DecidableEq n] [DecidableEq k] (P : Measure Ω)
    (X : Matrix n k ℝ) (full : IsUnit (Xᵀ*X).det) (u : n → Ω → ℝ) (v : n → ℝ)
    (hi : ∀ i j, Integrable (fun ω => u i ω * u j ω) P)
    (diag : ∀ i j, (∫ ω, u i ω * u j ω ∂P) = Matrix.diagonal v i j)
    (a : ℝ) (lower : ∀ j, a ≤ v j) (i : n) :
    let H := X * LinearEstimators.leftInverse X
    let M := 1-H
    let second := ∫ ω, ((M *ᵥ (fun j => u j ω)) i)^2 ∂P
    second = ∑ j, (M i j)^2 * v j ∧ a*(1-H i i) ≤ second := by
  intro H M second
  have cov : (Matrix.of fun i j => ∫ ω, u i ω * u j ω ∂P) = Matrix.diagonal v :=
    Matrix.ext diag
  have value : second = ∑ j, (M i j)^2 * v j := by
    dsimp only [second]
    simp_rw [pow_two, Covariance.sandwichEntry M u hi i i, cov]
    rw [Matrix.mul_apply]
    simp [Matrix.mul_diagonal, mul_comm, mul_left_comm]
  refine ⟨value, ?_⟩
  have proj := LinearEstimators.projectionPair X full (0 : n → ℝ)
  have hH : Hᵀ = H := proj.1
  have sym : Mᵀ = M := by simp [M, transpose_sub, hH]
  have eq := congrArg (fun A : Matrix n n ℝ => A i i)
    (show M*Mᵀ = M by rw [sym]; exact proj.2.1)
  change (∑ j, M i j * M i j) = M i i at eq
  have weights : (∑ j, (M i j)^2) = 1-H i i := by
    simpa only [pow_two, M, Matrix.sub_apply, Matrix.one_apply_eq] using eq
  rw [value, ← weights, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [mul_comm a]; gcongr; exact lower j

/-- Mean absolute log-square replacement error for one observation. No
independence between its true and fitted residuals is required. -/
private theorem integrableLogReplacement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u r : Ω → ℝ) (mu : Measurable u) (mr : Measurable r)
    (hu : ∀ᵐ ω ∂P, u ω ≠ 0) (hr : ∀ᵐ ω ∂P, r ω ≠ 0)
    (c p : ℝ) (hc : 0 < c) (hp : 0 < p)
    (iu : Integrable (fun ω => (|u ω| ^ p)⁻¹) P)
    (ir : Integrable (fun ω => (|r ω| ^ p)⁻¹) P)
    (err : Integrable (fun ω => |r ω-u ω|) P) :
    Integrable (fun ω => |Real.log ((r ω)^2) - Real.log ((u ω)^2)|) P ∧
    (∫ ω, |Real.log ((r ω)^2) - Real.log ((u ω)^2)| ∂P) ≤
      2*((∫ ω, |r ω-u ω| ∂P)/c + (c^p/p)*
        ((∫ ω, (|r ω| ^ p)⁻¹ ∂P) + ∫ ω, (|u ω| ^ p)⁻¹ ∂P)) := by
  obtain ⟨su,bu⟩ := expectedLogShortfall P u mu hu c p hc hp iu
  obtain ⟨sr,br⟩ := expectedLogShortfall P r mr hr c p hc hp ir
  let F := fun ω => |Real.log ((r ω)^2) - Real.log ((u ω)^2)|
  let G := fun ω => 2*(|r ω-u ω|/c + logShortfall c (r ω) + logShortfall c (u ω))
  have dom : F ≤ᵐ[P] G := by
    filter_upwards [hu,hr] with ω uz rz
    simpa [F,G] using logScoreShortfallBound (n := 1) (fun _ => 1) (fun _ => u ω)
      (fun _ => r ω) c hc (fun _ => uz) (fun _ => rz)
  have gi : Integrable G P := (((err.div_const c).add sr).add su).const_mul 2
  have fi : Integrable F P := gi.mono' (by dsimp [F]; apply Measurable.aestronglyMeasurable; fun_prop)
    (by simpa [F,Real.norm_eq_abs] using dom)
  refine ⟨fi, ?_⟩
  have bound := integral_mono_ae fi gi dom
  dsimp [G] at bound
  have hsum : Integrable (fun ω => |r ω-u ω|/c + logShortfall c (r ω)) P := (err.div_const c).add sr
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hsum su,
    MeasureTheory.integral_add (err.div_const c) sr, MeasureTheory.integral_div] at bound
  dsimp [F] at bound
  linarith only [bound, bu, br, mul_add (c^p/p) (∫ ω, (|r ω| ^ p)⁻¹ ∂P) (∫ ω, (|u ω| ^ p)⁻¹ ∂P)]

theorem expectedLogReplacement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u r : Ω → ℝ) (mu : Measurable u) (mr : Measurable r)
    (hu : ∀ᵐ ω ∂P, u ω ≠ 0) (hr : ∀ᵐ ω ∂P, r ω ≠ 0)
    (c p : ℝ) (hc : 0 < c) (hp : 0 < p)
    (iu : Integrable (fun ω => (|u ω| ^ p)⁻¹) P)
    (ir : Integrable (fun ω => (|r ω| ^ p)⁻¹) P)
    (err : Integrable (fun ω => |r ω-u ω|) P) :
    (∫ ω, |Real.log ((r ω)^2) - Real.log ((u ω)^2)| ∂P) ≤
      2*((∫ ω, |r ω-u ω| ∂P)/c + (c^p/p)*
        ((∫ ω, (|r ω| ^ p)⁻¹ ∂P) + ∫ ω, (|u ω| ^ p)⁻¹ ∂P)) :=
  (integrableLogReplacement P u r mu mr hu hr c p hc hp iu ir err).2

/-- Finite-sample expected error of an auxiliary score coordinate, allowing
dependence across all rows and between regressors and residuals. -/
theorem expectedAuxiliaryScore {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (z u r : Fin n → Ω → ℝ) (M c p : ℝ) (hM : 0 ≤ M) (hc : 0 < c) (hp : 0 < p)
    (hz : ∀ i, Measurable (z i)) (bounded : ∀ i ω, |z i ω| ≤ M)
    (mu : ∀ i, Measurable (u i)) (mr : ∀ i, Measurable (r i))
    (hu : ∀ i, ∀ᵐ ω ∂P, u i ω ≠ 0) (hr : ∀ i, ∀ᵐ ω ∂P, r i ω ≠ 0)
    (iu : ∀ i, Integrable (fun ω => (|u i ω| ^ p)⁻¹) P)
    (ir : ∀ i, Integrable (fun ω => (|r i ω| ^ p)⁻¹) P)
    (err : ∀ i, Integrable (fun ω => |r i ω-u i ω|) P) :
    let d := fun i ω => Real.log ((r i ω)^2) - Real.log ((u i ω)^2)
    (∫ ω, |(∑ i, z i ω * d i ω)/(n:ℝ)| ∂P) ≤
      (∑ i, M*(2*((∫ ω, |r i ω-u i ω| ∂P)/c + (c^p/p)*
        ((∫ ω, (|r i ω| ^ p)⁻¹ ∂P) + ∫ ω, (|u i ω| ^ p)⁻¹ ∂P))))/n := by
  intro d
  have row (i) := integrableLogReplacement P _ _ (mu i) (mr i) (hu i) (hr i) c p hc hp
    (iu i) (ir i) (err i)
  have hint (i) : Integrable (fun ω => M*|d i ω|) P := (row i).1.const_mul M
  have upper := (integrable_finset_sum Finset.univ (fun i _ => hint i)).div_const (n:ℝ)
  have dom (ω) : |(∑ i, z i ω * d i ω)/(n:ℝ)| ≤ (∑ i, M*|d i ω|)/n := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact bounded i ω
  apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    upper (Filter.Eventually.of_forall dom))
  rw [integral_div, integral_finset_sum _ (fun i _ => hint i)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (row i).2 hM

/-- The total mean squared error in the fitted values of a fixed-design
regression is at most the largest disturbance variance times the number of
regressors. Under spherical errors the inequality is an equality. -/
theorem totalFittingError {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (P : Measure Ω) (X : Matrix n k ℝ)
    (full : IsUnit (Xᵀ*X).det) (u : n → Ω → ℝ) (v : n → ℝ) (V : ℝ)
    (hi : ∀ i j, Integrable (fun ω => u i ω * u j ω) P)
    (diag : ∀ i j, (∫ ω, u i ω * u j ω ∂P) = Matrix.diagonal v i j)
    (upper : ∀ i, v i ≤ V) :
    let H := X * LinearEstimators.leftInverse X
    (∑ i, ∫ ω, ((H *ᵥ (fun j => u j ω)) i)^2 ∂P) ≤ V * Fintype.card k := by
  intro H
  have sym : Hᵀ = H := (LinearEstimators.projectionPair X full (0 : n → ℝ)).1
  have gram : H*Hᵀ = H := by rw [sym]; exact LinearEstimators.hat_idempotent _ full
  have cov : (Matrix.of fun i j => ∫ ω, u i ω * u j ω ∂P) = Matrix.diagonal v :=
    Matrix.ext diag
  have row (i : n) : (∫ ω, ((H *ᵥ (fun j => u j ω)) i)^2 ∂P) ≤ V*H i i := by
    simp_rw [pow_two, Covariance.sandwichEntry H u hi i i, cov]
    have normRow := congrArg (fun A : Matrix n n ℝ => A i i) gram
    change (∑ j, H i j * H i j) = H i i at normRow
    rw [← normRow, Finset.mul_sum, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro j _
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    nlinarith [mul_nonneg (sq_nonneg (H i j)) (sub_nonneg.mpr (upper j))]
  apply (Finset.sum_le_sum fun i _ => row i).trans_eq
  rw [← Finset.mul_sum]
  change V * Matrix.trace (X * LinearEstimators.leftInverse X) = _
  rw [Matrix.trace_mul_comm, LinearEstimators.leftInverse_design _ full, Matrix.trace_one]

/-- The average expected absolute fitting error is bounded by the square
root of the average expected squared error, including for dependent rows. -/
theorem averageAbsoluteFittingError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (e : Fin n → Ω → ℝ)
    (first : ∀ i, Integrable (e i) P) (second : ∀ i, Integrable (fun ω => (e i ω)^2) P)
    (B : ℝ) (bound : (∑ i, ∫ ω, (e i ω)^2 ∂P) ≤ B) :
    (∑ i, ∫ ω, |e i ω| ∂P)/(n:ℝ) ≤ Real.sqrt (B/n) := by
  let m := fun i => ∫ ω, |e i ω| ∂P
  have row (i) : (m i)^2 ≤ ∫ ω, (e i ω)^2 ∂P := by
    have h := integral_mono (((first i).abs.const_mul (2*m i)).sub (integrable_const ((m i)^2)))
      (second i) (fun ω => show 2*m i* |e i ω| - (m i)^2 ≤ (e i ω)^2 by
        nlinarith [sq_nonneg (|e i ω| - m i), sq_abs (e i ω)])
    change (∫ ω, 2*m i* |e i ω| - (m i)^2 ∂P) ≤ _ at h
    rw [integral_sub ((first i).abs.const_mul _) (integrable_const _), integral_const_mul] at h
    simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
    change 2*m i*m i - (m i)^2 ≤ _ at h
    linarith only [h, show 2*m i*m i - (m i)^2 = (m i)^2 by ring]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) m
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at cs
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos pos) pos]
  have total := cs.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => row i).trans bound) pos.le)
  calc
    _ ≤ ((n:ℝ)*B)*n := mul_le_mul_of_nonneg_right total pos.le
    _ = _ := by ring

/-- Mean absolute consistency of log-score replacement with arbitrarily small
nonzero residuals. Only the average absolute fitting error must vanish and
the sum of the two inverse moments must be uniformly bounded. -/
theorem auxiliaryLogConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z u r : (n : ℕ) → Fin n → Ω → ℝ) (M p K : ℝ) (hM : 0 ≤ M) (hp : 0 < p)
    (hz : ∀ n i, Measurable (z n i)) (bounded : ∀ n i ω, |z n i ω| ≤ M)
    (mu : ∀ n i, Measurable (u n i)) (mr : ∀ n i, Measurable (r n i))
    (hu : ∀ n i, ∀ᵐ ω ∂P, u n i ω ≠ 0) (hr : ∀ n i, ∀ᵐ ω ∂P, r n i ω ≠ 0)
    (iu : ∀ n i, Integrable (fun ω => (|u n i ω| ^ p)⁻¹) P)
    (ir : ∀ n i, Integrable (fun ω => (|r n i ω| ^ p)⁻¹) P)
    (moment : ∀ n i, (∫ ω, (|r n i ω| ^ p)⁻¹ ∂P) + (∫ ω, (|u n i ω| ^ p)⁻¹ ∂P) ≤ K)
    (err : ∀ n i, Integrable (fun ω => |r n i ω-u n i ω|) P)
    (small : Tendsto (fun n => (∑ i, ∫ ω, |r n i ω-u n i ω| ∂P)/(n:ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, |(∑ i, z n i ω * (Real.log ((r n i ω)^2) -
      Real.log ((u n i ω)^2)))/(n:ℝ)| ∂P) atTop (nhds 0) := by
  let E := fun n (i : Fin n) => ∫ ω, |r n i ω-u n i ω| ∂P
  let A := fun n => (∑ i, E n i)/(n:ℝ)
  let c := fun n : ℕ => Real.sqrt (A n) + ((n:ℝ)+1)⁻¹
  have hc (n) : 0 < c n := by dsimp [c]; positivity
  have invlim := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have lim : Tendsto c atTop (nhds 0) := by simpa [c,A,E] using small.sqrt.add invlim
  have powlim : Tendsto (fun n => c n ^ p) atTop (nhds 0) := by
    simpa [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto.comp lim
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa using (lim.add ((powlim.div_const p).mul_const K)).const_mul (M*2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := expectedAuxiliaryScore P _ _ _ M (c n) p hM (hc n) hp (hz n) (bounded n)
    (mu n) (mr n) (hu n) (hr n) (iu n) (ir n) (err n)
  apply h.trans
  have cut : A n/(c n) ≤ c n := by
    apply (div_le_iff₀ (hc n)).2
    have an : 0 ≤ A n := by dsimp [A,E]; positivity
    rw [← Real.mul_self_sqrt an]
    have le : Real.sqrt (A n) ≤ c n := by dsimp [c]; exact le_add_of_nonneg_right (by positivity)
    exact mul_le_mul le le (Real.sqrt_nonneg _) (hc n).le
  calc
    _ ≤ (∑ i : Fin n, M*(2*(E n i/c n+(c n^p/p)*K)))/(n:ℝ) := by
      gcongr with i
      exact moment n i
    _ = (M*2)*(A n/c n+(c n^p/p)*K) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
      field_simp [np.ne', (hc n).ne', hp.ne']; ring
    _ ≤ _ := by gcongr

open Matrix

/-- A full-rank OLS first stage with k/n tending to zero and uniformly
bounded diagonal disturbance second moments has vanishing average absolute
fitting error. Regressor dimension and design may vary with sample size. -/
theorem olsMeanFittingError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ → ℕ) (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ)
    (full : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n).det)
    (dim : Tendsto (fun n => (k n : ℝ)/(n : ℝ)) atTop (nhds 0))
    (u : (n : ℕ) → Fin n → Ω → ℝ) (m : ∀ n i, MemLp (u n i) 2 P)
    (v : (n : ℕ) → Fin n → ℝ) (V : ℝ) (upper : ∀ n i, v n i ≤ V)
    (diag : ∀ n i j, (∫ ω, u n i ω*u n j ω ∂P) = Matrix.diagonal (v n) i j) :
    let H := fun n => X n * LinearEstimators.leftInverse (X n)
    Tendsto (fun n => (∑ i, ∫ ω, |(H n *ᵥ (fun j => u n j ω)) i| ∂P)/(n:ℝ))
      atTop (nhds 0) := by
  intro H
  have row (n i) : MemLp (fun ω => (H n *ᵥ (fun j => u n j ω)) i) 2 P :=
    memLp_finset_sum Finset.univ fun j _ => (m n j).const_mul (H n i j)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) (by positivity)) _
    (by simpa [mul_div_assoc] using (dim.const_mul V).sqrt)
  filter_upwards [full,eventually_ge_atTop 1] with n hf hn
  rw [← mul_div_assoc]
  apply averageAbsoluteFittingError P (by omega) _ (fun i => (row n i).integrable (by norm_num))
    (fun i => (row n i).integrable_sq)
  simpa using totalFittingError P (X n) hf (u n) (v n) V
    (fun i j => (m n i).integrable_mul (m n j)) (diag n) (upper n)

/-- Actual OLS residuals can replace errors in the log-variance score
under a vanishing regressor fraction and a uniform inverse-moment bound. -/
theorem olsAuxiliaryLogConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ → ℕ) (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ)
    (full : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n).det)
    (dim : Tendsto (fun n => (k n : ℝ)/(n : ℝ)) atTop (nhds 0))
    (u : (n : ℕ) → Fin n → Ω → ℝ) (m : ∀ n i, MemLp (u n i) 2 P)
    (v : (n : ℕ) → Fin n → ℝ) (V : ℝ) (upper : ∀ n i, v n i ≤ V)
    (diag : ∀ n i j, (∫ ω, u n i ω*u n j ω ∂P) = Matrix.diagonal (v n) i j)
    (z r : (n : ℕ) → Fin n → Ω → ℝ) (M p K : ℝ) (hM : 0 ≤ M) (hp : 0 < p)
    (hz : ∀ n i, Measurable (z n i)) (bounded : ∀ n i ω, |z n i ω| ≤ M)
    (mu : ∀ n i, Measurable (u n i)) (mr : ∀ n i, Measurable (r n i))
    (residual : ∀ n i ω, r n i ω = u n i ω -
      ((X n * LinearEstimators.leftInverse (X n)) *ᵥ (fun j => u n j ω)) i)
    (hu : ∀ n i, ∀ᵐ ω ∂P, u n i ω ≠ 0) (hr : ∀ n i, ∀ᵐ ω ∂P, r n i ω ≠ 0)
    (iu : ∀ n i, Integrable (fun ω => (|u n i ω| ^ p)⁻¹) P)
    (ir : ∀ n i, Integrable (fun ω => (|r n i ω| ^ p)⁻¹) P)
    (moment : ∀ n i, (∫ ω, (|r n i ω| ^ p)⁻¹ ∂P) + (∫ ω, (|u n i ω| ^ p)⁻¹ ∂P) ≤ K) :
    Tendsto (fun n => ∫ ω, |(∑ i, z n i ω * (Real.log ((r n i ω)^2) -
      Real.log ((u n i ω)^2)))/(n:ℝ)| ∂P) atTop (nhds 0) := by
  apply auxiliaryLogConsistency P z u r M p K hM hp hz bounded mu mr hu hr iu ir moment
  · intro n i
    simp_rw [residual, sub_sub_cancel_left, abs_neg]
    exact ((memLp_finset_sum Finset.univ fun j _ => (m n j).const_mul
      ((X n * LinearEstimators.leftInverse (X n)) i j)).integrable (by norm_num)).abs
  · simp_rw [residual, sub_sub_cancel_left, abs_neg]
    exact olsMeanFittingError P k X full dim u m v V upper diag


/-- A Gaussian contrast with scale bounded below by a has a uniformly
bounded inverse absolute moment of every order strictly between 0 and 1. -/
theorem gaussianContrastNegativeMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : Ω → ℝ) (mr : Measurable r) (s a p : ℝ) (ha : 0 < a) (hs : a ≤ s)
    (law : P.map (fun ω => r ω / s) = gaussianReal 0 1) (hp : 0 < p) (hlt : p < 1) :
    Integrable (fun ω => (|r ω| ^ p)⁻¹) P ∧
      (∫ ω, (|r ω| ^ p)⁻¹ ∂P) ≤ (a^p)⁻¹ * ∫ z, (|z| ^ p)⁻¹ ∂gaussianReal 0 1 := by
  let f := fun z : ℝ => (|z| ^ p)⁻¹
  have mf : Measurable f := by dsimp [f]; fun_prop
  have hz : Measurable (fun ω => r ω / s) := mr.div_const _
  have mom := standardGaussianNegativeMoment p hp hlt
  have int : Integrable (fun ω => f (r ω / s)) P := by
    apply (integrable_map_measure mf.aestronglyMeasurable hz.aemeasurable).mp
    rwa [law]
  have eq (ω) : (|r ω| ^ p)⁻¹ = (s^p)⁻¹ * f (r ω / s) := by
    have sp := ha.trans_le hs
    simp [f, abs_div, abs_of_pos sp,Real.div_rpow (abs_nonneg _) sp.le,
      (Real.rpow_pos_of_pos sp p).ne']
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos sp p).ne', one_mul]
  simp_rw [eq]
  refine ⟨int.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_map hz.aemeasurable mf.aestronglyMeasurable, law]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.rpow_pos_of_pos ha p)
    (Real.rpow_le_rpow ha.le hs hp.le)) (integral_nonneg fun z => by dsimp [f]; positivity)

/-- A positive leverage gap gives one inverse-moment bound for all OLS
residuals in a spherical Gaussian regression. -/
theorem gaussianResidualNegativeMoment {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype k] [DecidableEq n] [DecidableEq k] (P : Measure Ω) (X : Matrix n k ℝ)
    (full : IsUnit (Xᵀ*X).det) (Z : Ω → n → ℝ) (mz : ∀ j, Measurable (fun ω => Z ω j))
    (normal : ∀ w : n → ℝ, w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z ω) = gaussianReal 0 1)
    (σ δ p : ℝ) (hs : 0 < σ) (hd : 0 < δ) (hp : 0 < p) (hlt : p < 1) (i : n)
    (gap : δ ≤ 1-(X * LinearEstimators.leftInverse X) i i) :
    let H := X * LinearEstimators.leftInverse X
    let r := fun ω => ((1-H) *ᵥ (σ • Z ω)) i
    Integrable (fun ω => (|r ω| ^ p)⁻¹) P ∧
      (∫ ω, (|r ω| ^ p)⁻¹ ∂P) ≤ ((σ * Real.sqrt δ)^p)⁻¹ *
        ∫ z, (|z| ^ p)⁻¹ ∂gaussianReal 0 1 := by
  intro H r
  have g : δ ≤ 1-H i i := gap
  apply gaussianContrastNegativeMoment P r _ (σ * Real.sqrt (1-H i i)) _ p
    (mul_pos hs (Real.sqrt_pos.mpr hd)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt g) hs.le)
    (standardizedResidualLaw P X full Z normal σ hs i (by linarith)) hp hlt
  dsimp [r,Matrix.mulVec,dotProduct]
  fun_prop



/-- Standardization of an OLS residual under unequal Gaussian error scales. -/
theorem heteroskedasticResidualScaleLaw {Ω n k : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] (P : Measure Ω) (X : Matrix n k ℝ)
    (full : IsUnit (Xᵀ*X).det) (Z : Ω → n → ℝ)
    (normal : ∀ w : n → ℝ, w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z ω) = gaussianReal 0 1)
    (σ : n → ℝ) (a δ : ℝ) (ha : 0 < a) (lower : ∀ j, a ≤ σ j)
    (hd : 0 < δ) (i : n)
    (gap : δ ≤ 1-(X * LinearEstimators.leftInverse X) i i) :
    let H := X * LinearEstimators.leftInverse X
    let r := fun ω => ((1-H) *ᵥ (fun j => σ j * Z ω j)) i
    ∃ s : ℝ, a * Real.sqrt δ ≤ s ∧ P.map (fun ω => r ω / s) = gaussianReal 0 1 := by
  intro H r
  let M := 1-H
  let w := fun j => M i j * σ j
  let s := Real.sqrt (w ⬝ᵥ w)
  have proj := LinearEstimators.projectionPair X full (0 : n → ℝ)
  have hH : Hᵀ = H := proj.1
  have sym : Mᵀ = M := by simp [M,transpose_sub,hH]
  have eq := congrArg (fun A : Matrix n n ℝ => A i i)
    (show M*Mᵀ = M by rw [sym]; exact proj.2.1)
  change (∑ j, M i j * M i j) = M i i at eq
  have row : (∑ j, (M i j)^2) = 1-H i i := by
    simpa only [pow_two,M,Matrix.sub_apply,Matrix.one_apply_eq] using eq
  have bound : a^2 * δ ≤ w ⬝ᵥ w := by
    calc
      _ ≤ a^2 * (1-H i i) := mul_le_mul_of_nonneg_left gap (sq_nonneg _)
      _ = ∑ j, a^2 * (M i j)^2 := by rw [←row,Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        change _ ≤ (M i j * σ j) * (M i j * σ j)
        have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (lower j) 2) (sq_nonneg (M i j))
        nlinarith only [b]
  have scale : a * Real.sqrt δ ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rwa [mul_pow,Real.sq_sqrt hd.le]
  have pos := (mul_pos ha (Real.sqrt_pos.mpr hd)).trans_le scale
  have sq : s*s = w ⬝ᵥ w := Real.mul_self_sqrt ((by positivity : 0 ≤ a^2*δ).trans bound)
  have unit : (s⁻¹ • w) ⬝ᵥ (s⁻¹ • w) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,← sq]
    simp [smul_eq_mul,pos.ne',← mul_assoc]
  have rep (ω) : r ω = w ⬝ᵥ Z ω := by simp [r,M,w,mulVec,dotProduct,mul_assoc]
  refine ⟨s,scale,?_⟩
  convert normal (s⁻¹ • w) unit using 2
  funext ω
  rw [rep,smul_dotProduct]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Unequal error scales are allowed. A common lower scale and a leverage
gap control the inverse moment of each actual OLS residual. -/
theorem heteroskedasticGaussianResidualNegativeMoment {Ω n k : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] (P : Measure Ω) (X : Matrix n k ℝ)
    (full : IsUnit (Xᵀ*X).det) (Z : Ω → n → ℝ) (mz : ∀ j, Measurable (fun ω => Z ω j))
    (normal : ∀ w : n → ℝ, w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z ω) = gaussianReal 0 1)
    (σ : n → ℝ) (a δ p : ℝ) (ha : 0 < a) (lower : ∀ j, a ≤ σ j)
    (hd : 0 < δ) (hp : 0 < p) (hlt : p < 1) (i : n)
    (gap : δ ≤ 1-(X * LinearEstimators.leftInverse X) i i) :
    let H := X * LinearEstimators.leftInverse X
    let r := fun ω => ((1-H) *ᵥ (fun j => σ j * Z ω j)) i
    Integrable (fun ω => (|r ω| ^ p)⁻¹) P ∧
      (∫ ω, (|r ω| ^ p)⁻¹ ∂P) ≤ ((a * Real.sqrt δ)^p)⁻¹ *
        ∫ z, (|z| ^ p)⁻¹ ∂gaussianReal 0 1 := by
  intro H r
  obtain ⟨s,hs,law⟩ := heteroskedasticResidualScaleLaw P X full Z normal σ a δ ha lower hd i gap
  apply gaussianContrastNegativeMoment P r _ s _ p (mul_pos ha (Real.sqrt_pos.mpr hd)) hs law hp hlt
  dsimp [r,mulVec,dotProduct]; fun_prop

private theorem gaussianScaledNonzero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : Ω → ℝ) (mr : Measurable r) (s : ℝ)
    (law : P.map (fun ω => r ω / s) = gaussianReal 0 1) : ∀ᵐ ω ∂P, r ω ≠ 0 := by
  have null : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  rw [← law,Measure.map_apply (mr.div_const _) (measurableSet_singleton _)] at null
  apply ae_iff.mpr
  apply measure_mono_null _ null
  intro ω h
  change r ω / s = 0
  simp_all


/-- Mean absolute consistency of the actual residual log-score under
heteroskedastic Gaussian errors, bounded leverage, and k/n tending to zero. -/
theorem gaussianOLSLogScoreConsistency {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ → ℕ)
    (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ) (full : ∀ n, IsUnit ((X n)ᵀ*X n).det)
    (dim : Tendsto (fun n => (k n : ℝ)/(n : ℝ)) atTop (nhds 0))
    (Z : (n : ℕ) → Ω → Fin n → ℝ) (mz : ∀ n i, Measurable (fun ω => Z n ω i))
    (normal : ∀ n (w : Fin n → ℝ), w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z n ω) = gaussianReal 0 1)
    (σ : (n : ℕ) → Fin n → ℝ) (a δ V : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (lower : ∀ n i, a ≤ σ n i) (upper : ∀ n i, (σ n i)^2 ≤ V)
    (gap : ∀ n i, δ ≤ 1-(X n * LinearEstimators.leftInverse (X n)) i i)
    (m : ∀ n i, MemLp (fun ω => σ n i * Z n ω i) 2 P)
    (diag : ∀ n i j, (∫ ω, (σ n i * Z n ω i)*(σ n j * Z n ω j) ∂P) =
      Matrix.diagonal (fun t => (σ n t)^2) i j)
    (z : (n : ℕ) → Fin n → Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hz : ∀ n i, Measurable (z n i)) (bounded : ∀ n i ω, |z n i ω| ≤ M) :
    let u := fun n i ω => σ n i * Z n ω i
    let r := fun n (i : Fin n) ω => ((1-X n * LinearEstimators.leftInverse (X n)) *ᵥ
      (fun j => u n j ω)) i
    Tendsto (fun n => ∫ ω, |(∑ i, z n i ω * (Real.log ((r n i ω)^2) -
      Real.log ((u n i ω)^2)))/(n:ℝ)| ∂P) atTop (nhds 0) := by
  intro u r
  have mu (n i) : Measurable (u n i) := (mz n i).const_mul _
  have mr (n i) : Measurable (r n i) := by dsimp [r,mulVec,dotProduct]; fun_prop
  have lu (n i) : P.map (fun ω => u n i ω / σ n i) = gaussianReal 0 1 := by
    have h := normal n (Pi.single i 1) (by simp [single_one_dotProduct])
    simpa [u,single_one_dotProduct,(ha.trans_le (lower n i)).ne'] using h
  have lr (n i) := heteroskedasticResidualScaleLaw P (X n) (full n) (Z n) (normal n)
    (σ n) a δ ha (lower n) hd i (gap n i)
  let p : ℝ := 1/2
  have hp : 0 < p := by norm_num [p]
  have hlt : p < 1 := by norm_num [p]
  have iu (n i) := gaussianContrastNegativeMoment P (u n i) (mu n i) (σ n i) a p ha
    (lower n i) (lu n i) hp hlt
  have ir (n i) := heteroskedasticGaussianResidualNegativeMoment P (X n) (full n)
    (Z n) (mz n) (normal n) (σ n) a δ p ha (lower n) hd hp hlt i (gap n i)
  apply olsAuxiliaryLogConsistency P k X (Eventually.of_forall full) dim u m _ V upper diag
    z r M p _ hM hp hz bounded mu mr
  · intro n i ω
    simp [r,sub_mulVec]
  · exact fun n i => gaussianScaledNonzero P _ (mu n i) _ (lu n i)
  · intro n i
    obtain ⟨s,_,h⟩ := lr n i
    exact gaussianScaledNonzero P _ (mr n i) s h
  · exact fun n i => (iu n i).1
  · exact fun n i => (ir n i).1
  · exact fun n i => add_le_add (ir n i).2 (iu n i).2


/-- For a fixed auxiliary design, mean absolute replacement error vanishes
for each OLS log-variance coefficient with bounded normalized OLS weights. -/
theorem gaussianOLSLogCoefficientReplacement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ → ℕ)
    (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ) (full : ∀ n, IsUnit ((X n)ᵀ*X n).det)
    (dim : Tendsto (fun n => (k n : ℝ)/(n : ℝ)) atTop (nhds 0))
    (Z : (n : ℕ) → Ω → Fin n → ℝ) (mz : ∀ n i, Measurable (fun ω => Z n ω i))
    (normal : ∀ n (w : Fin n → ℝ), w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z n ω) = gaussianReal 0 1)
    (σ : (n : ℕ) → Fin n → ℝ) (a δ V : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (lower : ∀ n i, a ≤ σ n i) (upper : ∀ n i, (σ n i)^2 ≤ V)
    (gap : ∀ n i, δ ≤ 1-(X n * LinearEstimators.leftInverse (X n)) i i)
    (m : ∀ n i, MemLp (fun ω => σ n i * Z n ω i) 2 P)
    (diag : ∀ n i j, (∫ ω, (σ n i * Z n ω i)*(σ n j * Z n ω j) ∂P) =
      Matrix.diagonal (fun t => (σ n t)^2) i j)
    {q : ℕ} (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ) (j : Fin q)
    (M : ℝ) (hM : 0 ≤ M)
    (weights : ∀ (n : ℕ) i, |(n:ℝ) * LinearEstimators.leftInverse (D n) j i| ≤ M) :
    let u := fun n i ω => σ n i * Z n ω i
    let r := fun n (i : Fin n) ω => ((1-X n * LinearEstimators.leftInverse (X n)) *ᵥ
      (fun j => u n j ω)) i
    let fit := fun n (y : Fin n → ℝ) => (LinearEstimators.leftInverse (D n) *ᵥ
      (fun i => Real.log ((y i)^2))) j
    Tendsto (fun n => ∫ ω, |fit n (fun i => r n i ω) - fit n (fun i => u n i ω)| ∂P)
      atTop (nhds 0) := by
  intro u r fit
  let z := fun (n : ℕ) i (_ : Ω) => (n:ℝ) * LinearEstimators.leftInverse (D n) j i
  have lim := gaussianOLSLogScoreConsistency P k X full dim Z mz normal σ a δ V ha hd lower upper
    gap m diag z M hM (fun _ _ => measurable_const) (fun n i _ => weights n i)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  apply congrArg abs
  change (∑ i, (n:ℝ) * LinearEstimators.leftInverse (D n) j i *
    (Real.log ((r n i ω)^2) - Real.log ((u n i ω)^2))) / n = _
  simp only [mul_assoc, ← Finset.mul_sum,fit,mulVec,dotProduct,mul_sub,Finset.sum_sub_distrib]
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
  ring

/-- A common log-shock mean contributes only to the intercept coordinate
of a full-rank auxiliary regression containing a column of ones. -/
theorem logVarianceInterceptShift {n q : ℕ} (D : Matrix (Fin n) (Fin q) ℝ)
    (full : IsUnit (Dᵀ*D).det) (j : Fin q) (intercept : ∀ i, D i j = 1)
    (γ : Fin q → ℝ) (c : ℝ) :
    LinearEstimators.leftInverse D *ᵥ (fun i => (D *ᵥ γ) i + c) = γ + Pi.single j c := by
  have column : D *ᵥ Pi.single j c = fun _ => c := by
    funext i
    simp [mulVec,dotProduct_single,intercept]
  have h := congrArg (fun A : Matrix (Fin q) (Fin q) ℝ => A *ᵥ (γ + Pi.single j c))
    (LinearEstimators.leftInverse_design D full)
  dsimp only at h
  rw [← mulVec_mulVec, mulVec_add D, column, one_mulVec] at h
  exact h


/-- With a log-linear variance, a common log-shock mean, and uncorrelated
centered log shocks of bounded variance, vanishing squared auxiliary OLS
weights give mean-square consistency for the intercept-adjusted target. -/
theorem oracleLogVarianceCoefficientMSE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {q : ℕ} (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ)
    (full : ∀ᶠ n in atTop, IsUnit ((D n)ᵀ*D n).det)
    (b j : Fin q) (intercept : ∀ n i, D n i b = 1) (γ : Fin q → ℝ) (c : ℝ)
    (u : (n : ℕ) → Fin n → Ω → ℝ)
    (η : (n : ℕ) → Fin n → Ω → ℝ)
    (model : ∀ n, ∀ᵐ ω ∂P, ∀ i, Real.log ((u n i ω)^2) = (D n *ᵥ γ) i + c + η n i ω)
    (m : ∀ n i, MemLp (η n i) 2 P)
    (v : (n : ℕ) → Fin n → ℝ) (V : ℝ) (upper : ∀ n i, v n i ≤ V)
    (mom : ∀ n i j, (∫ ω, η n i ω * η n j ω ∂P) = Matrix.diagonal (v n) i j)
    (weights : Tendsto (fun n => ∑ i, (LinearEstimators.leftInverse (D n) j i)^2)
      atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, ((LinearEstimators.leftInverse (D n) *ᵥ
      (fun i => Real.log ((u n i ω)^2))) j - (γ + Pi.single b c : Fin q → ℝ) j)^2 ∂P)
      atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) _
    (by simpa using weights.mul_const V)
  filter_upwards [full] with n hf
  let L := LinearEstimators.leftInverse (D n)
  have rep : ∀ᵐ ω ∂P, (L *ᵥ (fun i => Real.log ((u n i ω)^2))) j -
      (γ + Pi.single b c : Fin q → ℝ) j = (L *ᵥ (fun i => η n i ω)) j := by
    filter_upwards [model n] with ω hw
    have eqn : (fun i => Real.log ((u n i ω)^2)) =
        (fun i => (D n *ᵥ γ) i + c) + (fun i => η n i ω) := funext hw
    rw [eqn,mulVec_add, show L *ᵥ (fun i => (D n *ᵥ γ) i + c) = _ from
      logVarianceInterceptShift (D n) hf b (intercept n) γ c]
    simp
  have cov : (Matrix.of fun i l => ∫ ω, η n i ω * η n l ω ∂P) = Matrix.diagonal (v n) :=
    Matrix.ext (mom n)
  have value := Covariance.sandwichEntry L (η n) (fun i l => (m n i).integrable_mul (m n l)) j j
  rw [cov] at value
  calc
    _ = ∫ ω, (L *ᵥ (fun i => η n i ω)) j * (L *ᵥ (fun i => η n i ω)) j ∂P :=
      integral_congr_ae (rep.mono fun ω h => by rw [h,pow_two])
    _ = _ := value
    _ ≤ _ := by
      rw [Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      change L j i * v n i * L j i ≤ (L j i)^2 * V
      nlinarith only [mul_nonneg (sq_nonneg (L j i)) (sub_nonneg.mpr (upper n i))]

/-- The same bounded normalized weights used for replacing the errors
also imply the squared-weight condition in the oracle coefficient law. -/
theorem vanishingSquaredOLSWeights (w : (n : ℕ) → Fin n → ℝ) (M : ℝ)
    (bound : ∀ (n : ℕ) i, |(n:ℝ)*w n i| ≤ M) :
    Tendsto (fun n => ∑ i, (w n i)^2) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (M^2)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ ∑ _i : Fin n, M^2/(n:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (le_div_iff₀ (sq_pos_of_pos h)).2
      have b := sq_le_sq.mpr ((bound n i).trans (le_abs_self _))
      simpa [mul_pow,mul_comm] using b
    _ = _ := by simp [nsmul_eq_mul]; field_simp [h.ne']; ring


/-- Each log squared Gaussian OLS residual is integrable when its leverage
stays below one and all disturbance scales have a positive lower bound. -/
theorem gaussianLogResidualIntegrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (full : IsUnit (Xᵀ*X).det) (Z : Ω → Fin n → ℝ) (mz : ∀ i, Measurable (fun ω => Z ω i))
    (normal : ∀ w : Fin n → ℝ, w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z ω) = gaussianReal 0 1)
    (σ : Fin n → ℝ) (a δ : ℝ) (ha : 0 < a) (hd : 0 < δ) (lower : ∀ i, a ≤ σ i)
    (m : ∀ i, MemLp (fun ω => σ i * Z ω i) 2 P) (i : Fin n)
    (gap : δ ≤ 1-(X * LinearEstimators.leftInverse X) i i) :
    let r := fun ω => ((1-X * LinearEstimators.leftInverse X) *ᵥ (fun j => σ j * Z ω j)) i
    Integrable (fun ω => Real.log ((r ω)^2)) P := by
  intro r
  have mr : Measurable (r) := by dsimp [r,mulVec,dotProduct]; fun_prop
  have rm : MemLp (r) 2 P := memLp_finset_sum Finset.univ fun l _ =>
    (m l).const_mul ((1-X * LinearEstimators.leftInverse X : Matrix (Fin n) (Fin n) ℝ) i l)
  obtain ⟨s,_,law⟩ := heteroskedasticResidualScaleLaw P X full Z normal
    σ a δ ha lower hd i gap
  have neg := heteroskedasticGaussianResidualNegativeMoment P X full Z mz
    normal σ a δ (1/2) ha lower hd (by norm_num) (by norm_num) i gap
  have h := (integrableLogReplacement P (fun _ => 1) (r) measurable_const mr
    (ae_of_all _ fun _ => one_ne_zero) (gaussianScaledNonzero P _ mr s law)
    1 (1/2) one_pos (by norm_num) (by simp) neg.1
    (((rm.integrable (by norm_num)).sub (integrable_const 1)).abs)).1
  apply (integrable_norm_iff (Real.measurable_log.comp (mr.pow_const 2)).aestronglyMeasurable).mp
  simpa only [Real.norm_eq_abs,one_pow,Real.log_one,sub_zero] using h

/-- Consistency of the feasible auxiliary OLS coefficient for the variance slope
or the shifted intercept. The first stage may grow with sample size. -/
theorem feasibleLogVarianceCoefficientConsistency {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ → ℕ)
    (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ) (full : ∀ n, IsUnit ((X n)ᵀ*X n).det)
    (dim : Tendsto (fun n => (k n : ℝ)/(n : ℝ)) atTop (nhds 0))
    (Z : (n : ℕ) → Ω → Fin n → ℝ) (mz : ∀ n i, Measurable (fun ω => Z n ω i))
    (normal : ∀ n (w : Fin n → ℝ), w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z n ω) = gaussianReal 0 1)
    (σ : (n : ℕ) → Fin n → ℝ) (a δ V : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (lower : ∀ n i, a ≤ σ n i) (upper : ∀ n i, (σ n i)^2 ≤ V)
    (gap : ∀ n i, δ ≤ 1-(X n * LinearEstimators.leftInverse (X n)) i i)
    (m : ∀ n i, MemLp (fun ω => σ n i * Z n ω i) 2 P)
    (diag : ∀ n i j, (∫ ω, (σ n i * Z n ω i)*(σ n j * Z n ω j) ∂P) =
      Matrix.diagonal (fun t => (σ n t)^2) i j)
    {q : ℕ} (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ) (j : Fin q)
    (M : ℝ) (hM : 0 ≤ M)
    (weights : ∀ (n : ℕ) i, |(n:ℝ) * LinearEstimators.leftInverse (D n) j i| ≤ M)
    (dfull : ∀ᶠ n in atTop, IsUnit ((D n)ᵀ*D n).det)
    (b : Fin q) (intercept : ∀ n i, D n i b = 1) (γ : Fin q → ℝ) (c : ℝ)
    (η : (n : ℕ) → Fin n → Ω → ℝ)
    (model : ∀ n, ∀ᵐ ω ∂P, ∀ i, Real.log ((σ n i * Z n ω i)^2) = (D n *ᵥ γ) i + c + η n i ω)
    (mlog : ∀ n i, MemLp (η n i) 2 P)
    (v : (n : ℕ) → Fin n → ℝ) (W : ℝ) (vw : ∀ n i, v n i ≤ W)
    (mom : ∀ n i j, (∫ ω, η n i ω * η n j ω ∂P) = Matrix.diagonal (v n) i j) :
    let u := fun n i ω => σ n i * Z n ω i
    let r := fun n (i : Fin n) ω => ((1-X n * LinearEstimators.leftInverse (X n)) *ᵥ
      (fun j => u n j ω)) i
    let fit := fun n (y : Fin n → ℝ) => (LinearEstimators.leftInverse (D n) *ᵥ
      (fun i => Real.log ((y i)^2))) j
    Tendsto (fun n => ∫ ω, |fit n (fun i => r n i ω) - (γ + Pi.single b c : Fin q → ℝ) j| ∂P)
      atTop (nhds 0) := by
  intro u r fit
  let F := fun n ω => fit n (fun i => r n i ω)
  let O := fun n ω => fit n (fun i => u n i ω)
  let target := (γ + Pi.single b c : Fin q → ℝ) j
  have repl := gaussianOLSLogCoefficientReplacement P k X full dim Z mz normal σ a δ V ha hd lower
    upper gap m diag D j M hM weights
  have mse := oracleLogVarianceCoefficientMSE P D dfull b j intercept γ c u η model mlog v W vw mom
    (vanishingSquaredOLSWeights _ M weights)
  have base (n i) : MemLp (fun ω => Real.log ((u n i ω)^2)) 2 P := by
    apply ((memLp_const ((D n *ᵥ γ) i + c)).add (mlog n i)).ae_eq
    exact (model n).mono fun ω h => (h i).symm
  have mo (n) : MemLp (O n) 2 P := memLp_finset_sum Finset.univ fun i _ =>
    (base n i).const_mul (LinearEstimators.leftInverse (D n) j i)
  have err (n) : MemLp (fun ω => O n ω - target) 2 P := (mo n).sub (memLp_const target)
  have lr (n i) : Integrable (fun ω => Real.log ((r n i ω)^2)) P :=
    gaussianLogResidualIntegrable P (X n) (full n) (Z n) (mz n) (normal n) (σ n)
      a δ ha hd (lower n) (m n) i (gap n i)
  have mf (n) : Integrable (F n) P := integrable_finset_sum Finset.univ fun i _ =>
    (lr n i).const_mul (LinearEstimators.leftInverse (D n) j i)
  have root : Tendsto (fun n => Real.sqrt (∫ ω, (O n ω-target)^2 ∂P)) atTop (nhds 0) := by
    simpa [O,target,fit] using mse.sqrt
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa only [zero_add] using repl.add root)
  apply Eventually.of_forall
  intro n
  have h := averageAbsoluteFittingError P (n := 1) (by decide) (fun _ ω => O n ω-target)
    (fun _ => (err n).integrable (by norm_num)) (fun _ => (err n).integrable_sq) _ (le_refl _)
  simp only [Fin.sum_univ_one,Nat.cast_one,div_one] at h
  calc
    _ ≤ ∫ ω, |F n ω-O n ω| + |O n ω-target| ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (((mf n).sub ((mo n).integrable (by norm_num))).abs.add ((err n).integrable (by norm_num)).abs)
        (ae_of_all _ fun ω => abs_sub_le (F n ω) (O n ω) target)
    _ = _ := integral_add ((mf n).sub ((mo n).integrable (by norm_num))).abs
      ((err n).integrable (by norm_num)).abs
    _ ≤ _ := add_le_add_left h _


/-- An intercept shift in the fitted log variance multiplies every precision
weight by the same positive constant. -/
theorem logPrecisionInterceptShift {q : ℕ} (d γ : Fin q → ℝ) (b : Fin q)
    (intercept : d b = 1) (c : ℝ) :
    Real.exp (-(d ⬝ᵥ (γ + Pi.single b c))) = Real.exp (-c) * Real.exp (-(d ⬝ᵥ γ)) := by
  rw [dotProduct_add, dotProduct_single, intercept, one_mul, neg_add, Real.exp_add, mul_comm]

/-- Every minimizer of weighted SSR is preserved by a common log-variance
intercept shift, for every response and without requiring uniqueness. -/
theorem logWeightedSSRMinimizer {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (D : Matrix (Fin n) (Fin q) ℝ) (y : Fin n → ℝ) (γ : Fin q → ℝ) (b : Fin q)
    (intercept : ∀ i, D i b = 1) (c : ℝ) (β : Fin k → ℝ) :
    let loss := fun g θ => ∑ i, Real.exp (-(D i ⬝ᵥ g)) * (y i - (X *ᵥ θ) i)^2
    (∀ θ, loss (γ + Pi.single b c) β ≤ loss (γ + Pi.single b c) θ) ↔
      ∀ θ, loss γ β ≤ loss γ θ := by
  intro loss
  have scale (θ) : loss (γ + Pi.single b c) θ = Real.exp (-c) * loss γ θ := by
    dsimp only [loss]
    simp_rw [logPrecisionInterceptShift _ _ b (intercept _) c,mul_assoc,Finset.mul_sum]
  simp only [scale, mul_le_mul_left (Real.exp_pos (-c))]

/-- At a fixed auxiliary design row, consistent fitted coefficients give
precision weights consistent up to the intercept's common scale. -/
theorem logPrecisionConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q : ℕ} (fit : ℕ → Ω → Fin q → ℝ) (γ d : Fin q → ℝ)
    (b : Fin q) (intercept : d b = 1) (c : ℝ)
    (consistent : TendstoInMeasure P fit atTop (fun _ => γ + Pi.single b c))
    (mf : ∀ n, Measurable (fit n)) :
    TendstoInMeasure P (fun n ω => Real.exp (-(d ⬝ᵥ fit n ω))) atTop
      (fun _ => Real.exp (-c) * Real.exp (-(d ⬝ᵥ γ))) := by
  let f := fun g : Fin q → ℝ => Real.exp (-(d ⬝ᵥ g))
  have cf : Continuous f := by unfold f dotProduct; fun_prop
  rw [← logPrecisionInterceptShift d γ b intercept c]
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (cf.measurable.comp (mf n)).aestronglyMeasurable)).2
  intro ns hn
  obtain ⟨ks,hk,ha⟩ := (consistent.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ks,hk,ha.mono fun ω hω => (cf.tendsto _).comp hω⟩

/-- Coordinatewise mean absolute consistency of a finite fit gives the
joint convergence in probability needed for prediction of precision weights. -/
theorem auxiliaryFitConvergenceInMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {q : ℕ} (fit : ℕ → Ω → Fin q → ℝ) (target : Fin q → ℝ) (mf : ∀ n, Measurable (fit n))
    (hint : ∀ n j, Integrable (fun ω => fit n ω j-target j) P)
    (L1 : ∀ j, Tendsto (fun n => ∫ ω, |fit n ω j-target j| ∂P) atTop (nhds 0)) :
    TendstoInMeasure P fit atTop (fun _ => target) := by
  have coord (j) : TendstoInMeasure P (fun n ω => fit n ω j) atTop (fun _ => target j) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => ((measurable_pi_apply j).comp (mf n)).aestronglyMeasurable) aestronglyMeasurable_const
    simp_rw [eLpNorm_one_eq_lintegral_enorm]
    have eqn (n) := ofReal_integral_norm_eq_lintegral_enorm (hint n j)
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp (L1 j)
    simpa only [Function.comp_def, ← Real.norm_eq_abs,eqn,Pi.sub_apply,ENNReal.ofReal_zero] using ht
  intro ε he
  let bad := fun n j => {ω | ε ≤ dist (fit n ω j) (target j)}
  have bound (n) : P {ω | ε ≤ dist (fit n ω) target} ≤ ∑ j, P (bad n j) := by
    apply (measure_mono (t := ⋃ j, bad n j) ?_).trans
    · simpa only [tsum_fintype] using measure_iUnion_le (μ := P) (bad n)
    intro ω hw
    by_contra hbad
    simp only [Set.mem_iUnion,not_exists,bad,Set.mem_setOf_eq,not_le] at hbad
    exact (not_lt_of_ge hw) ((dist_pi_lt_iff he).mpr hbad)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => zero_le _) bound
  simpa using tendsto_finset_sum Finset.univ (fun j _ => coord j ε he)


/-- Across all rows of a growing, uniformly bounded design, the probability
that any relative precision-weight error exceeds a tolerance tends to zero. -/
theorem uniformRelativePrecision {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {q : ℕ} (fit : ℕ → Ω → Fin q → ℝ) (γ : Fin q → ℝ)
    (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ) (B : ℝ) (hB : 0 ≤ B)
    (bounded : ∀ n i, ∑ j, |D n i j| ≤ B) (b : Fin q) (c : ℝ)
    (intercept : ∀ n i, D n i b = 1)
    (consistent : TendstoInMeasure P fit atTop (fun _ => γ + Pi.single b c))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ i : Fin n, ε ≤
      |Real.exp (-(D n i ⬝ᵥ fit n ω)) / (Real.exp (-c)*Real.exp (-(D n i ⬝ᵥ γ))) - 1|})
      atTop (nhds 0) := by
  let target : Fin q → ℝ := γ + Pi.single b c
  obtain ⟨δ,hd,near⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := 0)) ε he
  have pos : 0 < B+1 := by linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (consistent (δ/(B+1)) (div_pos hd pos)) (fun _ => zero_le _)
  intro n
  apply measure_mono
  rintro ω ⟨i, hi⟩
  change δ/(B+1) ≤ dist (fit n ω) target
  by_contra! h
  have diff : |D n i ⬝ᵥ (fit n ω-target)| ≤ B * dist (fit n ω) target := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ j, |D n i j| * dist (fit n ω) target := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using
          (dist_le_pi_dist (fit n ω) target j)) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (bounded n i) dist_nonneg
  have close : dist (-(D n i ⬝ᵥ (fit n ω-target))) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_neg]
    exact diff.trans_lt (by nlinarith [dist_nonneg (x := fit n ω) (y := target), (lt_div_iff₀ pos).mp h])
  have eclose := near close
  rw [← logPrecisionInterceptShift _ _ b (intercept n i) c, ← Real.exp_sub] at hi
  simp only [Real.dist_eq,Real.exp_zero,dotProduct_sub,neg_sub] at eclose
  exact (not_lt_of_ge hi) (by simpa [target,sub_eq_add_neg,add_comm] using eclose)

/-- A rowwise relative weight bound controls weighted SSR simultaneously
at every coefficient vector, even for sample-dependent responses. -/
theorem relativeWeightedSSRBound {n : ℕ} (w v a : Fin n → ℝ) (η : ℝ)
    (pos : ∀ i, 0 < v i) (rel : ∀ i, |w i/v i-1| ≤ η) :
    |(∑ i, w i*(a i)^2) - ∑ i, v i*(a i)^2| ≤ η * ∑ i, v i*(a i)^2 := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := mul_le_mul_of_nonneg_right (rel i) (pos i).le
  have eqn : (w i/v i-1)*v i = w i - v i := by field_simp [(pos i).ne']
  rw [← abs_of_pos (pos i)] at h
  rw [← abs_mul,abs_of_pos (pos i),eqn] at h
  rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (a i)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)


/-- A feasible WLS minimizer is consistent if relative precision errors
vanish uniformly and, with probability tending to one, the oracle SSR
outside each target neighborhood exceeds its target value by a fixed factor. -/
theorem feasibleWeightedLeastSquaresConsistency {Ω Θ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Θ] (P : Measure Ω) (target : Θ) (est : ℕ → Ω → Θ)
    (a : (n : ℕ) → Ω → Θ → Fin n → ℝ) (v w : (n : ℕ) → Ω → Fin n → ℝ)
    (pos : ∀ n ω i, 0 < v n ω i)
    (weights : ∀ η > 0, Tendsto (fun n => P {ω | ∃ i, η ≤ |w n ω i / v n ω i - 1|})
      atTop (nhds 0))
    (sep : ∀ ε > 0, ∃ δ > 0, Tendsto (fun n => P {ω | ∃ θ, ε ≤ dist θ target ∧
      (∑ i, v n ω i*(a n ω θ i)^2) ≤ (1+δ)*∑ i, v n ω i*(a n ω target i)^2})
      atTop (nhds 0))
    (fit : ∀ n ω, (∑ i, w n ω i*(a n ω (est n ω) i)^2) ≤
      ∑ i, w n ω i*(a n ω target i)^2) :
    TendstoInMeasure P est atTop (fun _ => target) := by
  intro ε he
  obtain ⟨δ,hd,hsep⟩ := sep ε he
  let η := δ/(2+δ)
  have denom : 0 < 2+δ := by linarith
  have hp : 0 < η := div_pos hd denom
  have hm : 0 < 1-η := by dsimp [η]; apply sub_pos.mpr; apply (div_lt_one denom).2; linarith
  have eqn : (1-η)*(1+δ) = 1+η := by dsimp [η]; field_simp; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using (weights η hp).add hsep) (fun _ => zero_le _)
  intro n
  apply (measure_mono _).trans (measure_union_le _ _)
  intro ω far
  by_cases bad : ∃ i, η ≤ |w n ω i / v n ω i - 1|
  · exact Or.inl bad
  right
  refine ⟨est n ω, far, ?_⟩
  have rel (i) := le_of_lt (lt_of_not_ge (fun h => bad ⟨i,h⟩))
  let Q := fun θ => ∑ i, v n ω i*(a n ω θ i)^2
  let F := fun θ => ∑ i, w n ω i*(a n ω θ i)^2
  have close (θ) : |F θ-Q θ| ≤ η*Q θ :=
    relativeWeightedSSRBound _ _ _ _ (pos n ω) rel
  have low := (abs_le.mp (close (est n ω))).1
  have high := (abs_le.mp (close target)).2
  have opt : F (est n ω) ≤ F target := fit n ω
  apply (le_of_mul_le_mul_left _ hm)
  change (1-η)*Q (est n ω) ≤ (1-η)*((1+δ)*Q target)
  rw [← mul_assoc,eqn]
  linarith

open Matrix

/-- Feasible log-linear WLS with a same-sample auxiliary estimate. Oracle
identification uses the true precision weights; their common scale cancels. -/
theorem logFeasibleWLSConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k q : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin k) ℝ)
    (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ) (y : (n : ℕ) → Ω → Fin n → ℝ)
    (γ : Fin q → ℝ) (b : Fin q) (c B : ℝ) (hB : 0 ≤ B)
    (intercept : ∀ n i, D n i b = 1) (bounded : ∀ n i, ∑ j, |D n i j| ≤ B)
    (aux : ℕ → Ω → Fin q → ℝ)
    (consistent : TendstoInMeasure P aux atTop (fun _ => γ + Pi.single b c))
    (β : Fin k → ℝ) (est : ℕ → Ω → Fin k → ℝ) :
    let loss := fun n ω g θ => ∑ i, Real.exp (-(D n i ⬝ᵥ g))*(y n ω i-(X n *ᵥ θ) i)^2
    (∀ ε > 0, ∃ δ > 0, Tendsto (fun n => P {ω | ∃ θ, ε ≤ dist θ β ∧
      loss n ω γ θ ≤ (1+δ)*loss n ω γ β}) atTop (nhds 0)) →
    (∀ n ω, loss n ω (aux n ω) (est n ω) ≤ loss n ω (aux n ω) β) →
    TendstoInMeasure P est atTop (fun _ => β) := by
  intro loss sep fit
  apply feasibleWeightedLeastSquaresConsistency P β est
    (fun n ω θ i => y n ω i-(X n *ᵥ θ) i)
    (fun n _ i => Real.exp (-c)*Real.exp (-(D n i ⬝ᵥ γ)))
    (fun n ω i => Real.exp (-(D n i ⬝ᵥ aux n ω)))
    (fun _ _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (uniformRelativePrecision P aux γ D B hB bounded b c intercept consistent) _ fit
  intro ε he
  obtain ⟨δ,hd,h⟩ := sep ε he
  refine ⟨δ,hd,?_⟩
  apply h.congr'
  apply Eventually.of_forall
  intro n
  apply congrArg (fun s : Set Ω => P s)
  ext ω
  simp only [Set.mem_setOf_eq,loss,mul_assoc,← Finset.mul_sum]
  simp_rw [mul_left_comm (1+δ) (Real.exp (-c)),mul_le_mul_left (Real.exp_pos (-c))]

open Finset

/-- Relative identification for weighted least squares in a linear model.
A lower bound on the normalized Gram quadratic form and an upper bound on
the normalized disturbance energy give a fixed relative gap once the
normalized score is small compared with the requested coefficient radius. -/
theorem weightedSSRGap {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (v u : Fin n → ℝ)
    (h : Fin k → ℝ) (κ K ε : ℝ) (hl : 0 < κ) (hK : 0 < K) (he : 0 < ε)
    (hn : 0 < n) (far : ε ≤ ‖h‖)
    (gram : (n:ℝ)*κ*‖h‖^2 ≤ ∑ i, v i*((X *ᵥ h) i)^2)
    (score : ∑ i, v i*u i*(X *ᵥ h) i ≤ (n:ℝ)*κ*ε/4*‖h‖)
    (energy : ∑ i, v i*(u i)^2 ≤ (n:ℝ)*K) :
    (1+κ*ε^2/(4*K))*(∑ i, v i*(u i)^2) <
      ∑ i, v i*(u i-(X *ᵥ h) i)^2 := by
  have expand (i) : v i*(u i-(X *ᵥ h) i)^2 =
      v i*(u i)^2 + v i*((X *ᵥ h) i)^2 - 2*(v i*u i*(X *ᵥ h) i) := by ring
  simp_rw [expand, sum_sub_distrib,sum_add_distrib, ← mul_sum]
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have gap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right far (norm_nonneg h))
    (show 0 ≤ (n:ℝ)*κ by positivity)
  have gap' := mul_le_mul_of_nonneg_left (mul_self_le_mul_self he.le far)
    (show 0 ≤ (n:ℝ)*κ by positivity)
  have small := mul_le_mul_of_nonneg_left energy (show 0 ≤ κ*ε^2/(4*K) by positivity)
  have cancel : κ*ε^2/(4*K)*((n:ℝ)*K) = (n:ℝ)*κ*ε^2/4 := by field_simp; ring
  rw [cancel] at small
  nlinarith only [small,gram,score,gap,gap',show 0 < (n:ℝ)*κ*ε^2 by positivity]

/-- Probability version of the oracle separation condition, expressed
in terms of design curvature, score and disturbance energy. -/
theorem weightedSSRIdentification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin k) ℝ)
    (v : (n : ℕ) → Fin n → ℝ) (y : (n : ℕ) → Ω → Fin n → ℝ) (β : Fin k → ℝ)
    (κ K : ℝ) (hl : 0 < κ) (hK : 0 < K) :
    let u := fun n ω i => y n ω i-(X n *ᵥ β) i
    let loss := fun n ω θ => ∑ i, v n i*(y n ω i-(X n *ᵥ θ) i)^2
    (∀ᶠ (n : ℕ) in atTop, ∀ h, (n:ℝ)*κ*‖h‖^2 ≤ ∑ i, v n i*((X n *ᵥ h) i)^2) →
    (∀ α > 0, Tendsto (fun (n : ℕ) => P {ω | ∃ h, (n:ℝ)*α*‖h‖ <
      ∑ i, v n i*u n ω i*(X n *ᵥ h) i}) atTop (nhds 0)) →
    Tendsto (fun (n : ℕ) => P {ω | (n:ℝ)*K < loss n ω β}) atTop (nhds 0) →
    ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) => P {ω | ∃ θ, ε ≤ dist θ β ∧
      loss n ω θ ≤ (1+δ)*loss n ω β}) atTop (nhds 0) := by
  intro u loss gram score energy ε he
  refine ⟨κ*ε^2/(4*K),by positivity,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using (score (κ*ε/4) (by positivity)).add energy)
    (Eventually.of_forall fun _ => zero_le _)
  filter_upwards [gram,eventually_ge_atTop 1] with n hg hn
  apply (measure_mono _).trans (measure_union_le _ _)
  rintro ω ⟨θ,far,near⟩
  by_contra bad
  have sc (h : Fin k → ℝ) : ∑ i, v n i*u n ω i*(X n *ᵥ h) i ≤ (n:ℝ)*κ*ε/4*‖h‖ := by
    have t := le_of_not_gt (fun ht => bad (Or.inl ⟨h,ht⟩))
    convert t using 1; ring
  have en : loss n ω β ≤ (n:ℝ)*K := le_of_not_gt (fun h => bad (Or.inr h))
  have h := weightedSSRGap (X n) (v n) (u n ω) (θ-β) κ K ε hl hK he (by omega)
    (by simpa [dist_eq_norm] using far) (hg _) (sc _) en
  apply (not_lt_of_ge near)
  simpa [loss,u,mulVec_sub,Pi.sub_apply,sub_sub_sub_cancel_right] using h


/-- With precision weighting, the disturbance energy is the sum of the
squared standardized shocks, including for a triangular scale design.
A finite second moment suffices for the energy condition in WLS identification. -/
theorem oracleWeightedEnergy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : ℕ → Ω → ℝ) (m : ∀ i, Measurable (e i))
    (ind : ∀ i j, i ≠ j → IndepFun (e i) (e j) P)
    (ident : ∀ i, IdentDistrib (e i) (e 0) P P) (second : Integrable (fun ω => (e 0 ω)^2) P)
    (σ : (n : ℕ) → Fin n → ℝ) (nonzero : ∀ n i, σ n i ≠ 0)
    (K : ℝ) (above : (∫ ω, (e 0 ω)^2 ∂P) < K) :
    Tendsto (fun (n : ℕ) => P {ω | (n:ℝ)*K <
      ∑ i : Fin n, ((σ n i)^2)⁻¹ * (σ n i * e i ω)^2}) atTop (nhds 0) := by
  let avg := fun (n : ℕ) ω => (∑ i ∈ range n, (e i ω)^2)/(n:ℝ)
  have sq : Measurable (fun x : ℝ => x^2) := by fun_prop
  have law := strong_law_ae_real (μ := P) (fun i ω => (e i ω)^2) second
    (fun i j hij => (ind i j hij).comp sq sq) (fun i => (ident i).comp sq)
  have prob : TendstoInMeasure P avg atTop (fun _ => ∫ ω, (e 0 ω)^2 ∂P) :=
    tendstoInMeasure_of_tendsto_ae (fun n => by apply Measurable.aestronglyMeasurable; dsimp [avg]; fun_prop) law
  let E := ∫ ω, (e 0 ω)^2 ∂P
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (prob (K-E) (sub_pos.mpr above)) (Eventually.of_forall fun _ => zero_le _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply measure_mono
  intro ω h
  change (n:ℝ)*K < ∑ i : Fin n, ((σ n i)^2)⁻¹ * (σ n i * e i ω)^2 at h
  simp only [mul_pow, ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (nonzero n _)),one_mul] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (e i ω)^2) n] at h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have big : K < avg n ω := (lt_div_iff₀ np).2 (by simpa [mul_comm] using h)
  change K-E ≤ dist (avg n ω) E
  rw [Real.dist_eq]
  exact (sub_le_sub_right big.le E).trans (le_abs_self _)

open Matrix

/-- The normalized score for any one regressor has second moment at most
V B²/n when the standardized shocks are orthogonal and the regressor
divided by its error scale is bounded by B. -/
theorem normalizedWeightedScoreMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 0 < n) (x σ : Fin n → ℝ) (e : Fin n → Ω → ℝ)
    (m : ∀ i, MemLp (e i) 2 P) (v : Fin n → ℝ)
    (diag : ∀ i j, (∫ ω, e i ω * e j ω ∂P) = Matrix.diagonal v i j)
    (V B : ℝ) (hv : 0 ≤ V) (upper : ∀ i, v i ≤ V) (bound : ∀ i, |x i / σ i| ≤ B) :
    (∫ ω, ((∑ i, (x i / σ i) * e i ω)/(n:ℝ))^2 ∂P) ≤ V*B^2/n := by
  let A : Matrix Unit (Fin n) ℝ := fun _ i => x i / σ i
  have cov : (Matrix.of fun i j => ∫ ω, e i ω * e j ω ∂P) = Matrix.diagonal v :=
    Matrix.ext diag
  have value := Covariance.sandwichEntry A e (fun i j => (m i).integrable_mul (m j)) () ()
  rw [cov] at value
  dsimp only at value
  rw [Matrix.mul_apply] at value
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply] at value
  have h : (∫ ω, (∑ i, (x i/σ i)*e i ω)^2 ∂P) ≤ ∑ _i : Fin n, V*B^2 := by
    rw [show (fun ω => (∑ i, (x i/σ i)*e i ω)^2) =
      fun ω => (A *ᵥ (fun i => e i ω)) () * (A *ᵥ (fun i => e i ω)) () by funext ω; exact pow_two _]
    rw [value]
    apply Finset.sum_le_sum
    intro i _
    have sq := sq_le_sq.mpr ((bound i).trans (le_abs_self _))
    change x i/σ i*v i*(x i/σ i) ≤ _
    nlinarith only [mul_nonneg (sq_nonneg (x i/σ i)) (sub_nonneg.mpr (upper i)),
      mul_nonneg hv (sub_nonneg.mpr sq)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp_rw [div_pow,integral_div]
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_div_iff₀ (sq_pos_of_pos np) np).2
  nlinarith only [mul_le_mul_of_nonneg_right h np.le]

/-- Joint convergence of a normalized score controls its action on all
coefficient directions simultaneously, including random directions. -/
theorem uniformScoreDirections {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (s : ℕ → Ω → Fin k → ℝ)
    (conv : TendstoInMeasure P s atTop (fun _ => 0)) (α : ℝ) (ha : 0 < α) :
    Tendsto (fun n => P {ω | ∃ h : Fin k → ℝ, α * ‖h‖ < ∑ j, s n ω j * h j})
      atTop (nhds 0) := by
  have kp : 0 < (k:ℝ)+1 := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (conv (α/(k+1)) (div_pos ha kp)) (Eventually.of_forall fun _ => zero_le _)
  apply Eventually.of_forall
  intro n
  apply measure_mono
  rintro ω ⟨h, hh⟩
  change α/((k:ℝ)+1) ≤ dist (s n ω) 0
  rw [dist_zero_right]
  by_contra! small
  have upper : ∑ j, s n ω j * h j ≤ ∑ _j : Fin k, ‖s n ω‖ * ‖h‖ := by
    apply Finset.sum_le_sum
    intro j _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm (s n ω) j) (norm_le_pi_norm h j) (abs_nonneg _) (norm_nonneg _)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  have bound := (lt_div_iff₀ kp).mp small
  have factor : (k:ℝ)*‖s n ω‖ ≤ α := by nlinarith [norm_nonneg (s n ω)]
  exact (not_le_of_gt hh) (upper.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right factor (norm_nonneg h)))

/-- Coordinate second moments of order 1/n suffice for uniform directional
control of the normalized score in a fixed-dimensional regression. -/
theorem uniformScoreOfMomentRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (s : ℕ → Ω → Fin k → ℝ)
    (ms : ∀ n, Measurable (s n)) (lp : ∀ n j, MemLp (fun ω => s n ω j) 2 P)
    (C : ℝ) (rate : ∀ n, 0 < n → ∀ j, (∫ ω, (s n ω j)^2 ∂P) ≤ C/n)
    (α : ℝ) (ha : 0 < α) :
    Tendsto (fun n => P {ω | ∃ h : Fin k → ℝ, α * ‖h‖ < ∑ j, s n ω j * h j})
      atTop (nhds 0) := by
  apply uniformScoreDirections P s _ α ha
  apply auxiliaryFitConvergenceInMeasure P s 0 ms
  · intro n j
    simpa using (lp n j).integrable (by norm_num)
  intro j
  simp only [Pi.zero_apply,sub_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat C).sqrt)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := averageAbsoluteFittingError P (n := 1) (by decide) (fun _ ω => s n ω j)
    (fun _ => (lp n j).integrable (by norm_num)) (fun _ => (lp n j).integrable_sq)
    (C/n) (by simpa using rate n hn j)
  simpa using h

/-- Identification of weighted least squares from coordinate score moments,
design curvature and a high-probability upper bound for disturbance energy. -/
theorem weightedIdentificationOfMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin k) ℝ)
    (v : (n : ℕ) → Fin n → ℝ) (y : (n : ℕ) → Ω → Fin n → ℝ) (β : Fin k → ℝ)
    (κ K C : ℝ) (hl : 0 < κ) (hK : 0 < K) :
    let u := fun n ω i => y n ω i-(X n *ᵥ β) i
    let s := fun (n : ℕ) ω j => (∑ i, v n i*u n ω i*X n i j)/(n:ℝ)
    let loss := fun n ω θ => ∑ i, v n i*(y n ω i-(X n *ᵥ θ) i)^2
    (∀ n, Measurable (s n)) → (∀ n j, MemLp (fun ω => s n ω j) 2 P) →
    (∀ n, 0 < n → ∀ j, (∫ ω, (s n ω j)^2 ∂P) ≤ C/n) →
    (∀ᶠ (n : ℕ) in atTop, ∀ h, (n:ℝ)*κ*‖h‖^2 ≤ ∑ i, v n i*((X n *ᵥ h) i)^2) →
    Tendsto (fun (n : ℕ) => P {ω | (n:ℝ)*K < loss n ω β}) atTop (nhds 0) →
    ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) => P {ω | ∃ θ, ε ≤ dist θ β ∧
      loss n ω θ ≤ (1+δ)*loss n ω β}) atTop (nhds 0) := by
  intro u s loss ms lp rate gram energy
  apply weightedSSRIdentification P X v y β κ K hl hK gram _ energy
  intro α ha
  apply (uniformScoreOfMomentRate P s ms lp C rate α ha).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  apply exists_congr
  intro h
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have identity : ∑ j, s n ω j*h j =
      (∑ i, v n i*u n ω i*(X n *ᵥ h) i)/(n:ℝ) := by
    dsimp only [s]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [identity,lt_div_iff₀ np]
  simp only [u]
  ring_nf

/-- Separation of the oracle inverse-variance objective in a fixed design.
Pairwise independent centered shocks of common law and finite second moment
supply both stochastic bounds. The scaled design has bounded entries and a
uniform lower Gram bound. -/
theorem oracleWeightedIdentification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin k) ℝ)
    (σ : (n : ℕ) → Fin n → ℝ) (nz : ∀ n i, σ n i ≠ 0)
    (e : ℕ → Ω → ℝ) (me : ∀ i, Measurable (e i))
    (ind : ∀ i j, i ≠ j → IndepFun (e i) (e j) P)
    (ident : ∀ i, IdentDistrib (e i) (e 0) P P) (lp : MemLp (e 0) 2 P)
    (center : (∫ ω, e 0 ω ∂P) = 0) (β : Fin k → ℝ)
    (B κ : ℝ) (hk : 0 < κ) (bound : ∀ n i j, |X n i j / σ n i| ≤ B)
    (gram : ∀ᶠ (n : ℕ) in atTop, ∀ h, (n:ℝ)*κ*‖h‖^2 ≤
      ∑ i, ((σ n i)^2)⁻¹*((X n *ᵥ h) i)^2) :
    let y := fun n ω i => (X n *ᵥ β) i + σ n i * e i ω
    let loss := fun n ω θ => ∑ i, ((σ n i)^2)⁻¹*(y n ω i-(X n *ᵥ θ) i)^2
    ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) => P {ω | ∃ θ, ε ≤ dist θ β ∧
      loss n ω θ ≤ (1+δ)*loss n ω β}) atTop (nhds 0) := by
  intro y loss
  let V := ∫ ω, (e 0 ω)^2 ∂P
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have m (i) := (ident i).memLp_iff.mpr lp
  have sq : Measurable (fun x : ℝ => x^2) := by fun_prop
  have diag (n) (i j : Fin n) : (∫ ω, e i ω * e j ω ∂P) =
      Matrix.diagonal (fun _ : Fin n => V) i j := by
    by_cases hij : i = j
    · subst j
      simpa [V,pow_two] using ((ident i).comp sq).integral_eq
    · rw [Matrix.diagonal_apply_ne _ hij]
      have eqn := (ind i j (fun h => hij (Fin.ext h))).integral_mul_of_integrable
        ((m i).integrable (by norm_num)) ((m j).integrable (by norm_num))
      simpa [(ident i).integral_eq,center] using eqn
  have cancel (n) (i : Fin n) j ω : ((σ n i)^2)⁻¹ *
      (y n ω i-(X n *ᵥ β) i)*X n i j = (X n i j/σ n i)*e i ω := by
    dsimp [y]
    rw [add_sub_cancel_left]
    field_simp [nz n i]
    ring
  apply weightedIdentificationOfMoments P X (fun n i => ((σ n i)^2)⁻¹) y β κ (V+1)
    (V*B^2) hk (by linarith)
  · intro n
    simp_rw [cancel]
    apply measurable_pi_lambda
    intro j
    fun_prop
  · intro n j
    simp_rw [cancel,div_eq_inv_mul]
    exact (memLp_finset_sum Finset.univ fun (i : Fin n) _ =>
      (m i).const_mul ((σ n i)⁻¹ * X n i j)).const_mul _
  · intro n hn j
    simp_rw [cancel]
    exact normalizedWeightedScoreMoment P hn (fun i => X n i j) (σ n) (fun i => e i)
      (fun i => m i) _ (diag n) V B hv (fun _ => le_rfl) (fun i => bound n i j)
  · exact gram
  · simpa only [y,add_sub_cancel_left] using
      oracleWeightedEnergy P e me ind ident lp.integrable_sq σ nz (V+1) (by dsimp [V]; linarith)

/-- Feasible WLS is consistent in the fixed-design scale model when the auxiliary
log-variance coefficients converge up to an intercept shift. -/
theorem feasibleWLSOfStandardizedErrors {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k q : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin k) ℝ)
    (σ : (n : ℕ) → Fin n → ℝ) (nz : ∀ n i, σ n i ≠ 0)
    (e : ℕ → Ω → ℝ) (me : ∀ i, Measurable (e i))
    (ind : ∀ i j, i ≠ j → IndepFun (e i) (e j) P)
    (ident : ∀ i, IdentDistrib (e i) (e 0) P P) (lp : MemLp (e 0) 2 P)
    (center : (∫ ω, e 0 ω ∂P) = 0) (β : Fin k → ℝ)
    (B κ : ℝ) (hk : 0 < κ) (bound : ∀ n i j, |X n i j / σ n i| ≤ B)
    (gram : ∀ᶠ (n : ℕ) in atTop, ∀ h, (n:ℝ)*κ*‖h‖^2 ≤
      ∑ i, ((σ n i)^2)⁻¹*((X n *ᵥ h) i)^2)
    (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ) (γ : Fin q → ℝ)
    (precision : ∀ n i, Real.exp (-(D n i ⬝ᵥ γ)) = ((σ n i)^2)⁻¹)
    (b : Fin q) (c M : ℝ) (hm : 0 ≤ M) (intercept : ∀ n i, D n i b = 1)
    (rows : ∀ n i, ∑ j, |D n i j| ≤ M) (aux : ℕ → Ω → Fin q → ℝ)
    (consistent : TendstoInMeasure P aux atTop (fun _ => γ + Pi.single b c))
    (est : ℕ → Ω → Fin k → ℝ) :
    let y := fun n ω i => (X n *ᵥ β) i + σ n i * e i ω
    let loss := fun n ω θ => ∑ i, Real.exp (-(D n i ⬝ᵥ aux n ω))*(y n ω i-(X n *ᵥ θ) i)^2
    (∀ n ω, loss n ω (est n ω) ≤ loss n ω β) →
    TendstoInMeasure P est atTop (fun _ => β) := by
  intro y loss fit
  apply logFeasibleWLSConsistency P X D y γ b c M hm intercept rows aux consistent β est _ fit
  simp_rw [precision]
  exact oracleWeightedIdentification P X σ nz e me ind ident lp center β B κ hk bound gram

/-- The auxiliary regression on log squared OLS residuals converges jointly
to the variance slopes and the shifted intercept. -/
theorem residualLogVarianceFitInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ → ℕ)
    (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ) (full : ∀ n, IsUnit ((X n)ᵀ*X n).det)
    (dim : Tendsto (fun n => (k n : ℝ)/(n : ℝ)) atTop (nhds 0))
    (Z : (n : ℕ) → Ω → Fin n → ℝ) (mz : ∀ n i, Measurable (fun ω => Z n ω i))
    (normal : ∀ n (w : Fin n → ℝ), w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ Z n ω) = gaussianReal 0 1)
    (σ : (n : ℕ) → Fin n → ℝ) (a δ V : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (lower : ∀ n i, a ≤ σ n i) (upper : ∀ n i, (σ n i)^2 ≤ V)
    (gap : ∀ n i, δ ≤ 1-(X n * LinearEstimators.leftInverse (X n)) i i)
    (m : ∀ n i, MemLp (fun ω => σ n i * Z n ω i) 2 P)
    (diag : ∀ n i j, (∫ ω, (σ n i * Z n ω i)*(σ n j * Z n ω j) ∂P) =
      Matrix.diagonal (fun t => (σ n t)^2) i j)
    {q : ℕ} (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (weights : ∀ (j : Fin q) (n : ℕ) i, |(n:ℝ) * LinearEstimators.leftInverse (D n) j i| ≤ M)
    (dfull : ∀ᶠ n in atTop, IsUnit ((D n)ᵀ*D n).det)
    (b : Fin q) (intercept : ∀ n i, D n i b = 1) (γ : Fin q → ℝ) (c : ℝ)
    (η : (n : ℕ) → Fin n → Ω → ℝ)
    (model : ∀ n, ∀ᵐ ω ∂P, ∀ i, Real.log ((σ n i * Z n ω i)^2) = (D n *ᵥ γ) i + c + η n i ω)
    (mlog : ∀ n i, MemLp (η n i) 2 P)
    (v : (n : ℕ) → Fin n → ℝ) (W : ℝ) (vw : ∀ n i, v n i ≤ W)
    (mom : ∀ n i j, (∫ ω, η n i ω * η n j ω ∂P) = Matrix.diagonal (v n) i j) :
    let u := fun n i ω => σ n i * Z n ω i
    let r := fun n (i : Fin n) ω => ((1-X n * LinearEstimators.leftInverse (X n)) *ᵥ
      (fun j => u n j ω)) i
    let fit := fun n ω => LinearEstimators.leftInverse (D n) *ᵥ
      (fun i => Real.log ((r n i ω)^2))
    TendstoInMeasure P fit atTop (fun _ => γ + Pi.single b c) := by
  intro u r fit
  apply auxiliaryFitConvergenceInMeasure P fit _ 
  · intro n
    dsimp [fit,r,u,mulVec,dotProduct]
    fun_prop
  · intro n j
    apply Integrable.sub _ (integrable_const _)
    exact integrable_finset_sum Finset.univ fun i _ =>
      (gaussianLogResidualIntegrable P (X n) (full n) (Z n) (mz n) (normal n) (σ n)
        a δ ha hd (lower n) (m n) i (gap n i)).const_mul (LinearEstimators.leftInverse (D n) j i)
  · intro j
    exact feasibleLogVarianceCoefficientConsistency P k X full dim Z mz normal σ a δ V ha hd
      lower upper gap m diag D j M hM (weights j) dfull b intercept γ c η model mlog v W vw mom

/-- Three-stage feasible WLS using observed OLS residuals in the Gaussian scale
model. The preliminary regression spans the outcome signal. -/
theorem residualBasedFeasibleWLS {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ → ℕ)
    (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ) (full : ∀ n, IsUnit ((X n)ᵀ*X n).det)
    (dim : Tendsto (fun n => (k n : ℝ)/(n : ℝ)) atTop (nhds 0))
    (e : ℕ → Ω → ℝ) (me : ∀ i, Measurable (e i))
    (normal : ∀ n (w : Fin n → ℝ), w ⬝ᵥ w = 1 → P.map (fun ω => w ⬝ᵥ (fun i : Fin n => e i ω)) = gaussianReal 0 1)
    (σ : (n : ℕ) → Fin n → ℝ) (a δ V : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (lower : ∀ n i, a ≤ σ n i) (upper : ∀ n i, (σ n i)^2 ≤ V)
    (gap : ∀ n i, δ ≤ 1-(X n * LinearEstimators.leftInverse (X n)) i i)
    (m : ∀ n i, MemLp (fun ω => σ n i * e i ω) 2 P)
    (diag : ∀ n i j, (∫ ω, (σ n i * e i ω)*(σ n j * e j ω) ∂P) =
      Matrix.diagonal (fun t => (σ n t)^2) i j)
    {q : ℕ} (D : (n : ℕ) → Matrix (Fin n) (Fin q) ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (weights : ∀ (j : Fin q) (n : ℕ) i, |(n:ℝ) * LinearEstimators.leftInverse (D n) j i| ≤ M)
    (dfull : ∀ᶠ n in atTop, IsUnit ((D n)ᵀ*D n).det)
    (b : Fin q) (intercept : ∀ n i, D n i b = 1) (γ : Fin q → ℝ) (c : ℝ)
    (η : (n : ℕ) → Fin n → Ω → ℝ)
    (model : ∀ n, ∀ᵐ ω ∂P, ∀ i, Real.log ((σ n i * e i ω)^2) = (D n *ᵥ γ) i + c + η n i ω)
    (mlog : ∀ n i, MemLp (η n i) 2 P)
    (v : (n : ℕ) → Fin n → ℝ) (W : ℝ) (vw : ∀ n i, v n i ≤ W)
    (mom : ∀ n i j, (∫ ω, η n i ω * η n j ω ∂P) = Matrix.diagonal (v n) i j)
    (ind : ∀ i j, i ≠ j → IndepFun (e i) (e j) P)
    (ident : ∀ i, IdentDistrib (e i) (e 0) P P) (lp : MemLp (e 0) 2 P)
    (center : (∫ ω, e 0 ω ∂P) = 0) {d : ℕ}
    (A : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ)
    (signal : ∀ n, (1-X n * LinearEstimators.leftInverse (X n)) *ᵥ (A n *ᵥ β) = 0)
    (B κ : ℝ) (hk : 0 < κ) (bound : ∀ n i j, |A n i j / σ n i| ≤ B)
    (gram : ∀ᶠ (n : ℕ) in atTop, ∀ h, (n:ℝ)*κ*‖h‖^2 ≤
      ∑ i, ((σ n i)^2)⁻¹*((A n *ᵥ h) i)^2)
    (precision : ∀ n i, Real.exp (-(D n i ⬝ᵥ γ)) = ((σ n i)^2)⁻¹)
    (L : ℝ) (hL : 0 ≤ L) (rows : ∀ n i, ∑ j, |D n i j| ≤ L)
    (est : ℕ → Ω → Fin d → ℝ) :
    let y := fun n ω => (A n *ᵥ β) + (fun i => σ n i * e i ω)
    let residual := fun n ω => (1-X n * LinearEstimators.leftInverse (X n)) *ᵥ y n ω
    let fit := fun n ω => LinearEstimators.leftInverse (D n) *ᵥ
      (fun i => Real.log ((residual n ω i)^2))
    let loss := fun n ω θ => ∑ i, Real.exp (-(D n i ⬝ᵥ fit n ω))*(y n ω i-(A n *ᵥ θ) i)^2
    (∀ n ω, loss n ω (est n ω) ≤ loss n ω β) →
    TendstoInMeasure P est atTop (fun _ => β) := by
  intro y residual fit loss optimal
  apply feasibleWLSOfStandardizedErrors P A σ (fun n i => (ha.trans_le (lower n i)).ne')
    e me ind ident lp center β B κ hk bound gram D γ precision b c L hL intercept rows fit _ est optimal
  have eqn (n ω) : residual n ω = (1-X n * LinearEstimators.leftInverse (X n)) *ᵥ
      (fun i => σ n i * e i ω) := by simp [residual,y,mulVec_add,signal]
  simp only [fit,eqn]
  exact residualLogVarianceFitInMeasure P k X full dim (fun n ω (i : Fin n) => e i ω)
    (fun _ i => me i) normal σ a δ V ha hd lower upper gap m diag D M hM weights dfull
    b intercept γ c η model mlog v W vw mom

open Set Real intervalIntegral

/-- If the magnitude of an error has density f on the positive half-line,
only its density on (0,c] enters the expected log shortfall. A bound D on
that interval gives D*c, including for non-Gaussian errors. -/
theorem boundedDensityLogShortfall (f : ℝ → ℝ) (mf : Measurable f) (D c : ℝ)
    (hc : 0 < c) (density : ∀ x ∈ Ioc 0 c, 0 ≤ f x ∧ f x ≤ D) :
    IntegrableOn (fun x => logShortfall c x * f x) (Ioi 0) ∧
    (∫ x in Ioi 0, logShortfall c x * f x) ≤ D*c := by
  let g := fun x => log c - log x
  have hg : IntervalIntegrable g volume 0 c :=
    intervalIntegrable_const.sub intervalIntegrable_log'
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp hg
  have eqn (x : ℝ) (hx : x ∈ Ioc 0 c) : logShortfall c x = g x := by
    simp [logShortfall,g,abs_of_pos hx.1,max_eq_left hx.2]
  have ng (x : ℝ) (hx : x ∈ Ioc 0 c) : 0 ≤ g x := sub_nonneg.mpr (log_le_log hx.1 hx.2)
  have maj : ∀ᵐ x ∂volume.restrict (Ioc 0 c), ‖logShortfall c x*f x‖ ≤ D*g x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    rw [eqn x hx,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ng x hx) (density x hx).1),mul_comm]
    exact mul_le_mul_of_nonneg_right (density x hx).2 (ng x hx)
  have inner : IntegrableOn (fun x => logShortfall c x*f x) (Ioc 0 c) :=
    (hi.const_mul D).mono' (by apply Measurable.aestronglyMeasurable; unfold logShortfall; fun_prop) maj
  have outside : ∀ x ∈ Ioi c, logShortfall c x*f x = 0 := by
    intro x hx
    change c < x at hx
    simp [logShortfall,abs_of_pos (hc.trans hx),max_eq_right (le_of_lt hx)]
  have zero : (fun x => logShortfall c x*f x) =ᵐ[volume.restrict (Ioi c)] (fun _ => 0) := ae_restrict_of_forall_mem measurableSet_Ioi outside
  have outer : IntegrableOn (fun x => logShortfall c x*f x) (Ioi c) :=
    (integrable_zero _ _ _).congr zero.symm
  rw [← Ioc_union_Ioi_eq_Ioi hc.le]
  refine ⟨integrableOn_union.mpr ⟨inner,outer⟩,?_⟩
  rw [setIntegral_union (by exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) hy)
    measurableSet_Ioi inner outer, integral_congr_ae zero, integral_zero, add_zero]
  calc
    _ ≤ ∫ x in Ioc 0 c, D*g x := integral_mono_ae inner (hi.const_mul D)
      (maj.mono fun x h => (le_abs_self _).trans h)
    _ = D*c := by
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hc.le]
      congr 1
      dsimp [g]
      rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
        integral_log, intervalIntegral.integral_const]
      simp
/-- For fixed design, a residual has the form aU+V with own-error
coefficient a=1-hᵢᵢ. An independent shift V preserves the density bound
of aU. Domination is stated on all measurable sets. -/
theorem independentResidualDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U V : Ω → ℝ) (mu : Measurable U) (mv : Measurable V)
    (ind : IndepFun V U P) (a : ℝ) (ha : a ≠ 0) (D : ENNReal)
    (density : P.map U ≤ D • volume) :
    P.map (fun ω => a*U ω + V ω) ≤ (D * ENNReal.ofReal |a⁻¹|) • volume := by
  apply Measure.le_iff.mpr
  intro s hs
  let F := fun p : ℝ × ℝ => a*p.2+p.1
  have mf : Measurable F := by dsimp [F]; fun_prop
  have joint := (indepFun_iff_map_prod_eq_prod_map_map mv.aemeasurable mu.aemeasurable).mp ind
  have law : P.map (fun ω => a*U ω+V ω) = ((P.map V).prod (P.map U)).map F := by
    rw [← joint, Measure.map_map mf (mv.prodMk mu)]; rfl
  rw [law, Measure.map_apply mf hs, Measure.prod_apply (mf hs)]
  letI := isProbabilityMeasure_map mv.aemeasurable (μ := P)
  calc
    _ ≤ ∫⁻ _ : ℝ, D * ENNReal.ofReal |a⁻¹| * volume s ∂P.map V := by
      apply lintegral_mono
      intro v
      let t := (fun x : ℝ => x+v) ⁻¹' s
      have trans : volume t = volume s :=
        (measurePreserving_add_right volume v).measure_preimage hs.nullMeasurableSet
      have h := density ((fun x : ℝ => a*x) ⁻¹' t)
      change P.map U ((fun x : ℝ => a*x) ⁻¹' t) ≤ _
      exact h.trans_eq (by rw [Measure.smul_apply, smul_eq_mul, Real.volume_preimage_mul_left ha,
        trans, mul_assoc])
    _ = _ := by simp

/-- Independent observation errors with bounded densities give bounded
OLS residual densities at every coordinate with leverage below one. -/
theorem olsResidualDensity {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (P : Measure Ω) [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (u : n → Ω → ℝ) (mu : ∀ i, Measurable (u i)) (ind : iIndepFun u P)
    (i : n) (D : ENNReal) (density : P.map (u i) ≤ D • volume) :
    let H := X * LinearEstimators.leftInverse X
    let M := 1-H
    H i i < 1 → P.map (fun ω => (M.mulVec (fun j => u j ω)) i) ≤
      (D * ENNReal.ofReal |(1-H i i)⁻¹|) • volume := by
  intro H M lev
  let S := Finset.univ.erase i
  let read := fun z : S → ℝ => ∑ j : S, M i j.val * z j
  have mr : Measurable read := by dsimp [read]; fun_prop
  let V := fun ω => read (fun j => u j.val ω)
  have mv : Measurable V := mr.comp (measurable_pi_lambda _ fun j => mu j.val)
  have ds : Disjoint S {i} := by simp [S]
  have cross := (ind.indepFun_finset S {i} ds mu).comp mr
    (measurable_pi_apply (⟨i,Finset.mem_singleton_self i⟩ : ({i} : Finset n)))
  have result := independentResidualDensity P (u i) V (mu i) mv cross (1-H i i)
    (sub_ne_zero.mpr lev.ne') D density
  have split ω : (M.mulVec (fun j => u j ω)) i = (1-H i i)*u i ω + V ω := by
    change ∑ j, M i j*u j ω = _
    dsimp [V,read]
    rw [Finset.sum_attach S (fun j => M i j*u j ω)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [M,S,Matrix.sub_apply,Matrix.one_apply,add_comm]
  simpa only [split] using result
/-- A bound on the signed density controls clipping on both sides of zero. -/
theorem dominatedLogShortfall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (mx : Measurable X) (D : NNReal) (density : P.map X ≤ (D:ENNReal) • volume)
    (c : ℝ) (hc : 0 < c) :
    Integrable (fun ω => logShortfall c (X ω)) P ∧
    (∫ ω, logShortfall c (X ω) ∂P) ≤ 2*D*c := by
  have pos := boundedDensityLogShortfall (fun _ => 1) measurable_const 1 c hc (by simp)
  simp only [mul_one,one_mul] at pos
  have left : IntegrableOn (logShortfall c) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
      (show MeasurableEmbedding (fun x : ℝ => -x) from (Homeomorph.neg ℝ).measurableEmbedding).integrableOn_map_iff]
    simpa [Function.comp_def,logShortfall,neg_preimage,neg_Iic,
      integrableOn_Ici_iff_integrableOn_Ioi] using pos.1
  have all : Integrable (logShortfall c) volume := by
    rw [← integrableOn_univ, ← @Iic_union_Ioi ℝ _ 0]
    exact integrableOn_union.mpr ⟨left,pos.1⟩
  have scaled := all.smul_measure (c := (D:ENNReal)) ENNReal.coe_ne_top
  have bound := integral_mono_measure density (f := logShortfall c) (Measure.ae_smul_measure (by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
    exact sub_nonneg.mpr (log_le_log (abs_pos.mpr hx) (le_max_right _ _))) _) scaled
  have meas : Measurable (logShortfall c) := by unfold logShortfall; fun_prop
  refine ⟨(scaled.mono_measure density).comp_measurable mx,?_⟩
  rw [← integral_map mx.aemeasurable meas.aestronglyMeasurable]
  rw [MeasureTheory.integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at bound
  have sym : (∫ x, logShortfall c x) = 2 * ∫ x in Ioi 0, logShortfall c x := by
    simpa [logShortfall] using (integral_comp_abs (f := logShortfall c))
  rw [sym] at bound
  exact bound.trans (by nlinarith [mul_le_mul_of_nonneg_left pos.2 D.coe_nonneg])

/-- Replacing true errors by fitted residuals in the log-square response.
The two signed density bounds can differ and the variables can be dependent. -/
theorem densityLogReplacement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u r : Ω → ℝ) (mu : Measurable u) (mr : Measurable r)
    (Du Dr : NNReal) (du : P.map u ≤ (Du:ENNReal) • volume)
    (dr : P.map r ≤ (Dr:ENNReal) • volume) (c : ℝ) (hc : 0 < c)
    (err : Integrable (fun ω => |r ω-u ω|) P) :
    Integrable (fun ω => |Real.log ((r ω)^2) - Real.log ((u ω)^2)|) P ∧
    (∫ ω, |Real.log ((r ω)^2) - Real.log ((u ω)^2)| ∂P) ≤
      2*((∫ ω, |r ω-u ω| ∂P)/c + 2*(Du+Dr:ℝ)*c) := by
  have nz (X : Ω → ℝ) (mx : Measurable X) (D : NNReal)
      (d : P.map X ≤ (D:ENNReal) • volume) : ∀ᵐ ω ∂P, X ω ≠ 0 := by
    have h := d ({0} : Set ℝ)
    simpa [Measure.map_apply mx (measurableSet_singleton _), ae_iff] using h
  have hu := nz u mu Du du
  have hr := nz r mr Dr dr
  obtain ⟨su,bu⟩ := dominatedLogShortfall P u mu Du du c hc
  obtain ⟨sr,br⟩ := dominatedLogShortfall P r mr Dr dr c hc
  let F := fun ω => |Real.log ((r ω)^2) - Real.log ((u ω)^2)|
  let G := fun ω => 2*(|r ω-u ω|/c + logShortfall c (r ω) + logShortfall c (u ω))
  have dom : F ≤ᵐ[P] G := by
    filter_upwards [hu,hr] with ω uz rz
    simpa [F,G] using logScoreShortfallBound (n := 1) (fun _ => 1) (fun _ => u ω)
      (fun _ => r ω) c hc (fun _ => uz) (fun _ => rz)
  have gi : Integrable G P := (((err.div_const c).add sr).add su).const_mul 2
  have fi : Integrable F P := gi.mono' (by dsimp [F]; apply Measurable.aestronglyMeasurable; fun_prop)
    (by simpa [F,Real.norm_eq_abs] using dom)
  refine ⟨fi, ?_⟩
  have bound := integral_mono_ae fi gi dom
  dsimp [G] at bound
  have hsum : Integrable (fun ω => |r ω-u ω|/c + logShortfall c (r ω)) P := (err.div_const c).add sr
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hsum su,
    MeasureTheory.integral_add (err.div_const c) sr, MeasureTheory.integral_div] at bound
  dsimp [F] at bound
  linarith only [bound, bu, br, add_mul (Du:ℝ) (Dr:ℝ) c]
/-- The clipping bound for a fitted OLS residual depends on its own
leverage and its mean absolute fitted error. Independent errors need only
be integrable and have the stated own-coordinate density bound. -/
theorem leverageLogReplacement {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (P : Measure Ω) [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (u : n → Ω → ℝ) (mu : ∀ j, Measurable (u j)) (integ : ∀ j, Integrable (u j) P)
    (ind : iIndepFun u P) (i : n) (D : NNReal) (density : P.map (u i) ≤ (D:ENNReal) • volume)
    (c : ℝ) (hc : 0 < c) :
    let H := X * EconometricsGuide.LinearEstimators.leftInverse X
    let r := fun ω => ((1-H).mulVec (fun j => u j ω)) i
    H i i < 1 →
    (∫ ω, |Real.log ((r ω)^2) - Real.log ((u i ω)^2)| ∂P) ≤
      2*((∫ ω, |(H.mulVec (fun j => u j ω)) i| ∂P)/c + 2*(D+D/(1-H i i):ℝ)*c) := by
  intro H r lev
  have pos := sub_pos.mpr lev
  let inv : NNReal := ⟨(1-H i i)⁻¹, (inv_pos.mpr pos).le⟩
  have dr : P.map r ≤ ((D*inv:NNReal):ENNReal) • volume := by
    have law := olsResidualDensity P X u mu ind i D density lev
    change P.map r ≤ ((D:ENNReal) * ENNReal.ofReal |(1-H i i)⁻¹|) • volume at law
    simpa only [ENNReal.coe_mul, abs_of_pos (inv_pos.mpr pos),
      show ENNReal.ofReal (1-H i i)⁻¹ = (inv:ENNReal) from @ENNReal.ofReal_coe_nnreal inv] using law
  have mr : Measurable r := Finset.measurable_sum _ fun j _ => (mu j).const_mul _
  have fit : Integrable (fun ω => (H.mulVec (fun j => u j ω)) i) P :=
    integrable_finset_sum _ fun j _ => (integ j).const_mul _
  have diff ω : |r ω-u i ω| = |(H.mulVec (fun j => u j ω)) i| := by
    simp [r,sub_mulVec,one_mulVec]
  have err : Integrable (fun ω => |r ω-u i ω|) P := by simpa only [diff] using fit.abs
  have h := (densityLogReplacement P (u i) r (mu i) mr D (D*inv) density dr c hc err).2
  simpa only [diff, NNReal.coe_mul, inv, div_eq_mul_inv] using h

/-- Finite-sample bound for a bounded auxiliary regressor, allowing
dependence between its value and the fitted residual at every row. -/
theorem densityAuxiliaryScore {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (z u r : Fin n → Ω → ℝ) (M c : ℝ) (hM : 0 ≤ M) (hc : 0 < c)
    (bounded : ∀ i ω, |z i ω| ≤ M) (hz : ∀ i, Measurable (z i))
    (mu : ∀ i, Measurable (u i)) (mr : ∀ i, Measurable (r i))
    (Du Dr : NNReal) (du : ∀ i, P.map (u i) ≤ (Du:ENNReal) • volume)
    (dr : ∀ i, P.map (r i) ≤ (Dr:ENNReal) • volume)
    (err : ∀ i, Integrable (fun ω => |r i ω-u i ω|) P) :
    let d := fun i ω => Real.log ((r i ω)^2) - Real.log ((u i ω)^2)
    (∫ ω, |(∑ i, z i ω * d i ω)/(n:ℝ)| ∂P) ≤
      (∑ i, M*(2*((∫ ω, |r i ω-u i ω| ∂P)/c + 2*(Du+Dr:ℝ)*c)))/n := by
  intro d
  have row i := densityLogReplacement P (u i) (r i) (mu i) (mr i) Du Dr (du i) (dr i) c hc (err i)
  have hint (i) : Integrable (fun ω => M*|d i ω|) P := (row i).1.const_mul M
  have upper := (integrable_finset_sum Finset.univ (fun i _ => hint i)).div_const (n:ℝ)
  have dom (ω) : |(∑ i, z i ω * d i ω)/(n:ℝ)| ≤ (∑ i, M*|d i ω|)/n := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact bounded i ω
  apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    upper (Filter.Eventually.of_forall dom))
  rw [MeasureTheory.integral_div, integral_finset_sum _ (fun i _ => hint i)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (row i).2 hM


/-- For uniformly bounded densities and regressors, vanishing average
absolute fitting error gives mean absolute convergence of the score change. -/
theorem densityAuxiliaryScoreConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z u r : (n : ℕ) → Fin n → Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (bounded : ∀ n i ω, |z n i ω| ≤ M) (hz : ∀ n i, Measurable (z n i))
    (mu : ∀ n i, Measurable (u n i)) (mr : ∀ n i, Measurable (r n i))
    (Du Dr : NNReal) (du : ∀ n i, P.map (u n i) ≤ (Du:ENNReal) • volume)
    (dr : ∀ n i, P.map (r n i) ≤ (Dr:ENNReal) • volume)
    (err : ∀ n i, Integrable (fun ω => |r n i ω-u n i ω|) P)
    (small : Tendsto (fun n => (∑ i, ∫ ω, |r n i ω-u n i ω| ∂P)/(n:ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, |(∑ i, z n i ω * (Real.log ((r n i ω)^2) -
      Real.log ((u n i ω)^2)))/(n:ℝ)| ∂P) atTop (nhds 0) := by
  let E := fun n (i : Fin n) => ∫ ω, |r n i ω-u n i ω| ∂P
  let A := fun n => (∑ i, E n i)/(n:ℝ)
  let c := fun n : ℕ => Real.sqrt (A n) + ((n:ℝ)+1)⁻¹
  have hc (n) : 0 < c n := by dsimp [c]; positivity
  have invlim := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have lim : Tendsto c atTop (nhds 0) := by simpa [c,A,E] using small.sqrt.add invlim
  let K := 2*(Du+Dr:ℝ)
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa using (lim.add (lim.const_mul K)).const_mul (M*2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (densityAuxiliaryScore P _ _ _ M (c n) hM (hc n) (bounded n) (hz n) (mu n) (mr n)
    Du Dr (du n) (dr n) (err n)).trans
  have cut : A n/(c n) ≤ c n := by
    apply (div_le_iff₀ (hc n)).2
    have an : 0 ≤ A n := by dsimp [A,E]; positivity
    rw [← Real.mul_self_sqrt an]
    have le : Real.sqrt (A n) ≤ c n := by dsimp [c]; exact le_add_of_nonneg_right (by positivity)
    exact mul_le_mul le le (Real.sqrt_nonneg _) (hc n).le
  calc
    _ = (M*2)*(A n/c n+K*c n) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A,E,K]
      field_simp [np.ne', (hc n).ne']; ring
    _ ≤ _ := by gcongr
/-- Chapter 3. Independent centered errors with uniformly bounded densities
and second moments suffice for normalized log-score replacement under a
fixed-design sequence with k/n vanishing and leverage uniformly below one. -/
theorem independentOLSLogScoreConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ → ℕ) (X : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ)
    (full : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n).det)
    (dim : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (nhds 0))
    (u z : (n : ℕ) → Fin n → Ω → ℝ) (mu : ∀ n i, Measurable (u n i))
    (lp : ∀ n i, MemLp (u n i) 2 P) (ind : ∀ n, iIndepFun (u n) P)
    (center : ∀ n i, ∫ ω, u n i ω ∂P = 0) (V : ℝ)
    (varBound : ∀ n i, (∫ ω, (u n i ω)^2 ∂P) ≤ V)
    (D : NNReal) (du : ∀ n i, P.map (u n i) ≤ (D:ENNReal) • volume)
    (M : ℝ) (hM : 0 ≤ M) (bounded : ∀ n i ω, |z n i ω| ≤ M)
    (mz : ∀ n i, Measurable (z n i)) (η : NNReal) (pos : 0 < η) :
    let H := fun n => X n * LinearEstimators.leftInverse (X n)
    let r := fun n (i : Fin n) ω => ((1-H n).mulVec (fun j => u n j ω)) i
    (∀ n i, (η:ℝ) ≤ 1-H n i i) →
    Tendsto (fun n => ∫ ω, |(∑ i, z n i ω * (Real.log ((r n i ω)^2) -
      Real.log ((u n i ω)^2)))/(n:ℝ)| ∂P) atTop (nhds 0) := by
  intro H r gap
  let v := fun n i => ∫ ω, (u n i ω)^2 ∂P
  have diag n i j : (∫ ω, u n i ω*u n j ω ∂P) = Matrix.diagonal (v n) i j := by
    by_cases h : i=j
    · subst j; simp [v,pow_two]
    · change integral P (u n i * u n j) = _
      rw [Matrix.diagonal_apply_ne _ h, ((ind n).indepFun h).integral_mul_of_integrable
        ((lp n i).integrable (by norm_num)) ((lp n j).integrable (by norm_num)),center,zero_mul]
  have diff n i ω : |r n i ω-u n i ω| = |((H n).mulVec (fun j => u n j ω)) i| := by
    simp [r, sub_mulVec,one_mulVec]
  have mr n i : Measurable (r n i) := Finset.measurable_sum Finset.univ fun j _ => (mu n j).const_mul ((1-H n) i j)
  apply densityAuxiliaryScoreConsistency P z u r M hM bounded mz mu mr D (D/η) du
  · intro n i
    have p : 0 < (η:ℝ) := pos
    have h := gap n i
    apply (olsResidualDensity P (X n) (u n) (mu n) (ind n) i D (du n i) (by change H n i i < 1; linarith)).trans
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    apply mul_le_mul_right'
    rw [div_eq_mul_inv, ENNReal.coe_mul]
    apply mul_le_mul_left'
    rw [← ENNReal.ofReal_coe_nnreal (p := η⁻¹)]
    change ENNReal.ofReal |(1-H n i i)⁻¹| ≤ ENNReal.ofReal (η:ℝ)⁻¹
    rw [abs_of_pos (inv_pos.mpr (p.trans_le h))]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ p h)
  · intro n i
    simp_rw [diff]
    exact (integrable_finset_sum Finset.univ fun j _ =>
      ((lp n j).integrable (by norm_num)).const_mul (H n i j)).abs
  · simp_rw [diff]
    exact olsMeanFittingError P k X full dim u lp v V varBound diag
end EconometricsGuide.LogVariance
