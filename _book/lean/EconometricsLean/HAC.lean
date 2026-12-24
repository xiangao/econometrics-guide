import Mathlib
import EconometricsLean.Population

open Matrix Finset
open scoped Matrix

namespace EconometricsGuide.HAC

private def window {n : ℕ} (b : ℕ) (t : Fin n) : Finset (Fin (n+b)) :=
  Icc ⟨t.val, by omega⟩ ⟨t.val+b, by omega⟩

/-- Overlap of two windows of length b+1, measured in observations. -/
private theorem overlap {n : ℕ} (b : ℕ) (s t : Fin n) :
    ((window b s) ∩ (window b t)).card = b+1 - Nat.dist s.val t.val := by
  have inter (a c d e : Fin (n+b)) : Icc a c ∩ Icc d e = Icc (max a d) (min c e) := by
    ext i
    simp [max_le_iff, le_min_iff, and_assoc, and_left_comm, and_comm]
  rw [window, window, inter, Fin.card_Icc]
  simp [Nat.dist, max_def, min_def]
  split_ifs <;> simp_all <;> omega

/-- Window indicators scaled to have unit squared norm. -/
noncomputable def windowMatrix (n b : ℕ) : Matrix (Fin (n+b)) (Fin n) ℝ :=
  fun i t => if i ∈ window b t then (Real.sqrt (b+1))⁻¹ else 0

/-- The Gram entry is the Bartlett weight at lag |s-t|, including zero
outside the bandwidth. Natural subtraction implements the truncation. -/
theorem bartlettWeight {n : ℕ} (b : ℕ) (s t : Fin n) :
    ((windowMatrix n b)ᵀ * windowMatrix n b) s t =
      ((b+1 - Nat.dist s.val t.val : ℕ) : ℝ) / (b+1) := by
  let a := (Real.sqrt (b+1))⁻¹
  have h (i : Fin (n+b)) :
      windowMatrix n b i s * windowMatrix n b i t =
      if i ∈ window b s ∩ window b t then a^2 else 0 := by
    by_cases hs : i ∈ window b s <;> by_cases ht : i ∈ window b t <;>
      simp [windowMatrix, a, hs, ht, pow_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, overlap]
  simp [a, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)+1), div_eq_mul_inv]

/-- The Bartlett-weighted score cross-products form a positive semidefinite
matrix for every finite sample, even when the score matrix is rank deficient. -/
theorem neweyWestPSD {n b : ℕ} {k : Type*} [Fintype k] (Z : Matrix (Fin n) k ℝ) :
    (Zᵀ * ((windowMatrix n b)ᵀ * windowMatrix n b) * Z).PosSemidef := by
  have gram := Matrix.posSemidef_conjTranspose_mul_self (windowMatrix n b * Z)
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using gram

/-- White's HC0 meat uses the squared residuals as diagonal weights. -/
theorem whiteEntry {n k : Type*} [Fintype n] [DecidableEq n] (X : Matrix n k ℝ)
    (u : n → ℝ) (i j : k) :
    (Xᵀ * Matrix.diagonal (fun t => (u t)^2) * X) i j =
      ∑ t, (u t)^2 * X t i * X t j := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, mul_comm, mul_left_comm]

open Filter MeasureTheory
open scoped Topology

private noncomputable def weight (b j : ℕ) : ℝ := max 0 (1 - (j:ℝ)/(b+1))

private theorem weight_bounds (b j : ℕ) : 0 ≤ weight b j ∧ weight b j ≤ 1 := by
  unfold weight
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

/-- One entry of the Bartlett long-run covariance. Lag zero enters once.
For j > 0, g j is the sum of the forward and transposed lag entries. -/
noncomputable def bartlettSum (b : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (b+1), weight b j * g j

/-- Absolute summability of autocovariances removes the population
truncation and weighting bias as the bandwidth diverges. -/
theorem bartlettPopulation (g : ℕ → ℝ) (hg : Summable fun j => ‖g j‖) :
    Tendsto (fun b => bartlettSum b g) atTop (𝓝 (∑' j, g j)) := by
  have fixed (j : ℕ) : Tendsto (fun b : ℕ => weight b j * g j) atTop (𝓝 (g j)) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)).const_mul (j:ℝ)
    simpa [weight, div_eq_mul_inv] using
      ((tendsto_const_nhds.max (tendsto_const_nhds.sub h)).mul_const (g j) :
        Tendsto (fun b : ℕ => max 0 (1-(j:ℝ)*((b:ℝ)+1)⁻¹) * g j) atTop _)
  have limit := tendsto_tsum_of_dominated_convergence hg fixed
    (Eventually.of_forall fun b j => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (weight_bounds b j).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_bounds b j).2)
  apply limit.congr (fun b => ?_)
  apply tsum_eq_sum
  intro j hj
  have lt : b+1 ≤ j := by simpa using hj
  have hw : 1 ≤ (j:ℝ)/(b+1) := (le_div_iff₀ (by positivity)).2 (by exact_mod_cast (by simpa using lt : 1*(b+1) ≤ j))
  simp [weight, max_eq_left (sub_nonpos.mpr hw)]

/-- A uniform sample autocovariance error of order o_p(1/(b+1))
suffices for consistency with growing bandwidth. -/
theorem bartlettConsistent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (g : ℕ → ℝ) (hg : Summable fun j => ‖g j‖)
    (est : ℕ → Ω → ℕ → ℝ) (b : ℕ → ℕ) (grow : Tendsto b atTop atTop)
    (δ : ℕ → Ω → ℝ)
    (bound : ∀ n, ∀ᵐ ω ∂P, ∀ j ≤ b n, |est n ω j - g j| ≤ δ n ω)
    (small : TendstoInMeasure P (fun n ω => ((b n:ℝ)+1)*δ n ω) atTop (fun _ => 0))
    (meas : ∀ n, AEStronglyMeasurable (fun ω => bartlettSum (b n) (est n ω)) P) :
    TendstoInMeasure P (fun n ω => bartlettSum (b n) (est n ω)) atTop (fun _ => ∑' j, g j) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro ns hs
  obtain ⟨ms, hm, he⟩ := (small.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hm, ?_⟩
  filter_upwards [he, ae_all_iff.2 bound] with ω hω hbound
  have pop := (bartlettPopulation g hg).comp (grow.comp (hs.comp hm).tendsto_atTop)
  have gap (n : ℕ) : |bartlettSum (b n) (est n ω) - bartlettSum (b n) g| ≤ ((b n:ℝ)+1)*δ n ω := by
    unfold bartlettSum
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j ∈ range (b n+1), δ n ω := sum_le_sum fun j hj => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (weight_bounds _ _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bounds _ _).2).trans
          (hbound n j (Nat.le_of_lt_succ (mem_range.mp hj)))
      _ = _ := by simp
  have diff : Tendsto (fun j => bartlettSum (b (ns (ms j))) (est (ns (ms j)) ω) - bartlettSum (b (ns (ms j))) g) atTop (𝓝 0) := squeeze_zero_norm' (Eventually.of_forall fun j => gap (ns (ms j))) hω
  simpa [Function.comp_def] using diff.add pop

/-- Entrywise mean absolute consistency. A bound r(n) on the expected
absolute error of each included lag suffices if (b(n)+1) r(n) vanishes.
This allows dependence between estimates at different lags. -/
theorem bartlettMeanConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : ℕ → ℝ) (hg : Summable fun j => ‖g j‖)
    (est : ℕ → Ω → ℕ → ℝ) (b : ℕ → ℕ) (grow : Tendsto b atTop atTop)
    (r : ℕ → ℝ) (rate : Tendsto (fun n => ((b n:ℝ)+1)*r n) atTop (𝓝 0))
    (hi : ∀ n j, Integrable (fun ω => est n ω j - g j) P)
    (err : ∀ n j, j ≤ b n → (∫ ω, |est n ω j - g j| ∂P) ≤ r n) :
    Tendsto (fun n => ∫ ω, |bartlettSum (b n) (est n ω) - ∑' j, g j| ∂P) atTop (𝓝 0) := by
  let bias := fun n => bartlettSum (b n) g - ∑' j, g j
  have hb : Tendsto (fun n => |bias n|) atTop (𝓝 0) := by
    simpa [bias, Function.comp_def] using (((bartlettPopulation g hg).comp grow).sub_const (∑' j, g j)).abs
  apply squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) _ (by simpa using rate.add hb)
  intro n
  let d := fun j ω => est n ω j - g j
  have eqn (ω : Ω) : bartlettSum (b n) (est n ω) - ∑' j, g j =
      (∑ j ∈ range (b n+1), weight (b n) j * d j ω) + bias n := by
    simp only [d, bias, bartlettSum, mul_sub, sum_sub_distrib]
    ring
  simp_rw [eqn]
  have hd := fun j => (hi n j).const_mul (weight (b n) j)
  have hsum := integrable_finset_sum (range (b n+1)) (fun j _ => hd j)
  calc
    _ ≤ ∫ ω, (∑ j ∈ range (b n+1), |d j ω|) + |bias n| ∂P := by
      apply integral_mono (hsum.add (integrable_const _)).abs
        ((integrable_finset_sum _ (fun j _ => (hi n j).abs)).add (integrable_const _))
      intro ω
      apply (abs_add_le ..).trans
      apply add_le_add_right
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (weight_bounds _ _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (weight_bounds _ _).2
    _ = (∑ j ∈ range (b n+1), ∫ ω, |d j ω| ∂P) + |bias n| := by
      rw [integral_add (integrable_finset_sum _ (fun j _ => (hi n j).abs)) (integrable_const _),
        integral_finset_sum _ (fun j _ => (hi n j).abs)]
      simp [d]
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ ∑ _j ∈ range (b n+1), r n := sum_le_sum fun j hj => err n j (Nat.le_of_lt_succ (mem_range.mp hj))
        _ = _ := by simp

/-- For a lag-product average, if every centered lag product has a
uniformly bounded sum of absolute covariances with the others, its mean
absolute sampling error is at most sqrt(C/N). All cross-time dependence
enters through the covariance sums. -/
theorem lagProductMeanError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) (hN : 0 < N) (x : Fin N → Ω → ℝ)
    (hi : ∀ i, Integrable (x i) P)
    (hij : ∀ i j, Integrable (fun ω => x i ω * x j ω) P)
    (C : ℝ) (rows : ∀ i, ∑ j, |∫ ω, x i ω * x j ω ∂P| ≤ C) :
    (∫ ω, |(∑ i, x i ω)/(N:ℝ)| ∂P) ≤ Real.sqrt (C/N) := by
  let f := fun ω => (∑ i, x i ω)/(N:ℝ)
  have hf : Integrable f P := (integrable_finset_sum univ (fun i _ => hi i)).div_const _
  have expand (ω : Ω) : f ω ^ 2 = (∑ i, ∑ j, x i ω * x j ω)/(N:ℝ)^2 := by
    dsimp only [f]
    rw [div_pow, pow_two, sum_mul]
    simp only [mul_sum]
  have integr : ∀ i, Integrable (fun ω => ∑ j, x i ω*x j ω) P :=
    fun i => integrable_finset_sum _ (fun j _ => hij i j)
  have hsq : Integrable (fun ω => f ω ^ 2) P := by
    simp_rw [expand]
    exact (integrable_finset_sum _ (fun i _ => integr i)).div_const _
  have pos : (0:ℝ) < N := by exact_mod_cast hN
  have second : (∫ ω, f ω ^ 2 ∂P) ≤ C/N := by
    simp_rw [expand, integral_div, integral_finset_sum _ (fun i _ => integr i),
      integral_finset_sum _ (fun j _ => hij _ j)]
    apply (div_le_iff₀ (sq_pos_of_pos pos)).2
    calc
      _ ≤ ∑ _i : Fin N, C := sum_le_sum fun i _ =>
        (sum_le_sum fun j _ => le_abs_self (∫ ω, x i ω*x j ω ∂P)).trans (rows i)
      _ = _ := by simp; field_simp; ring
  let a := ∫ ω, |f ω| ∂P
  have ineq (ω : Ω) : 2*a*|f ω| - a^2 ≤ f ω^2 := by
    nlinarith [sq_nonneg (|f ω|-a), sq_abs (f ω)]
  have h := integral_mono (((hf.abs).const_mul (2*a)).sub (integrable_const _)) hsq ineq
  change (∫ ω, 2*a*|f ω|-a^2 ∂P) ≤ _ at h
  rw [integral_sub ((hf.abs).const_mul _) (integrable_const _), integral_const_mul] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  change a ≤ Real.sqrt (C/N)
  apply Real.le_sqrt_of_sq_le
  change 2*a*a - a^2 ≤ _ at h
  linarith only [second, h, show 2*a*a-a^2 = a^2 by ring]

/-- The book divides the lag-j cross-product sum by T = N+j, even though
only N pairs enter. The first term bounds sampling fluctuations and the
second is the exact absolute boundary bias for a common lag mean γ. -/
theorem fullSampleLagError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N j : ℕ) (hN : 0 < N) (γ : ℝ) (x : Fin N → Ω → ℝ)
    (hi : ∀ i, Integrable (fun ω => x i ω - γ) P)
    (hij : ∀ i t, Integrable (fun ω => (x i ω-γ)*(x t ω-γ)) P)
    (C : ℝ) (rows : ∀ i, ∑ t, |∫ ω, (x i ω-γ)*(x t ω-γ) ∂P| ≤ C) :
    (∫ ω, |(∑ i, x i ω)/((N:ℝ)+j)-γ| ∂P) ≤
      (N/((N:ℝ)+j))*Real.sqrt (C/N) + (j/((N:ℝ)+j))*|γ| := by
  let T : ℝ := N+j
  let f := fun ω => (∑ i, (x i ω-γ))/(N:ℝ)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht : 0 < T := by dsimp [T]; positivity
  have hf : Integrable f P := (integrable_finset_sum univ (fun i _ => hi i)).div_const _
  have eqn (ω : Ω) : (∑ i, x i ω)/T-γ = (N/T)*f ω - (j/T)*γ := by
    dsimp [f,T]
    rw [sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn.ne', ht.ne']
    ring
  change (∫ ω, |(∑ i, x i ω)/T-γ| ∂P) ≤ _
  simp_rw [eqn]
  have hnT : 0 ≤ (N:ℝ)/T := by positivity
  have hjT : 0 ≤ (j:ℝ)/T := by positivity
  calc
    _ ≤ ∫ ω, (N/T)*|f ω| + (j/T)*|γ| ∂P := by
      apply integral_mono (((hf.const_mul _).sub (integrable_const _)).abs)
        ((hf.abs.const_mul _).add (integrable_const _))
      intro ω
      simpa [abs_mul, abs_of_nonneg hnT, abs_of_nonneg hjT] using
        abs_sub ((N/T)*f ω) ((j/T)*γ)
    _ = (N/T)*(∫ ω, |f ω| ∂P) + (j/T)*|γ| := by
      rw [integral_add (hf.abs.const_mul _) (integrable_const _), integral_const_mul]
      simp
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (lagProductMeanError P N hN (fun i ω => x i ω-γ) hi hij C rows) hnT) _

/-- Replacing true scores by residual-based scores in one lag entry.
Each true score coordinate has magnitude at most M and each replacement
changes it by at most D. The two coordinates can be different regressors. -/
theorem fittedLagDifference (N j : ℕ) (u v du dv : Fin N → ℝ) (M D : ℝ)
    (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M)
    (hdu : ∀ i, |du i| ≤ D) (hdv : ∀ i, |dv i| ≤ D) :
    |(∑ i, (u i + du i)*(v i + dv i))/((N:ℝ)+j) -
      (∑ i, u i*v i)/((N:ℝ)+j)| ≤ (N/((N:ℝ)+j))*(2*M*D+D^2) := by
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ N+j), ← sum_sub_distrib]
  have bound (i : Fin N) : |(u i+du i)*(v i+dv i)-u i*v i| ≤ 2*M*D+D^2 := by
    rw [show (u i+du i)*(v i+dv i)-u i*v i = u i*dv i + v i*du i + du i*dv i by ring]
    apply (abs_add_le ..).trans
    apply le_trans (add_le_add_right (abs_add_le ..) _)
    simp only [abs_mul]
    have d := (abs_nonneg _).trans (hdv i)
    nlinarith only [mul_le_mul (hu i) (hdv i) (abs_nonneg _) ((abs_nonneg _).trans (hu i)),
      mul_le_mul (hv i) (hdu i) (abs_nonneg _) ((abs_nonneg _).trans (hv i)),
      mul_le_mul (hdu i) (hdv i) (abs_nonneg _) d]
  calc
    _ ≤ (∑ _i : Fin N, (2*M*D+D^2))/((N:ℝ)+j) :=
      div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => bound i)) (by positivity)
    _ = _ := by simp [div_eq_mul_inv]; ring

/-- For bounded design coordinates, the error in a fitted regression score
is bounded by K² times the coefficient error in the ℓ¹ norm. -/
theorem regressionScoreError {k : Type*} [Fintype k] (x β fit : k → ℝ) (i : k)
    (y K : ℝ) (hx : ∀ j, |x j| ≤ K) :
    |x i*(y-x ⬝ᵥ fit) - x i*(y-x ⬝ᵥ β)| ≤ K^2 * ∑ j, |fit j-β j| := by
  have factor : x i*(y-x ⬝ᵥ fit) - x i*(y-x ⬝ᵥ β) = -(x i*(x ⬝ᵥ (fit-β))) := by
    rw [dotProduct_sub]; ring
  rw [factor, abs_neg, abs_mul]
  have hk := (abs_nonneg _).trans (hx i)
  calc
    _ ≤ K * (∑ j, K*|fit j-β j|) := by
      apply mul_le_mul (hx i) _ (abs_nonneg _) hk
      apply (abs_sum_le_sum_abs ..).trans
      exact sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

/-- One orientation of a score cross-covariance at lag j, with the book's
full-sample denominator. The transposed orientation swaps the two sequences. -/
noncomputable def scoreLag (T j : ℕ) (u v : ℕ → ℝ) : ℝ :=
  (∑ t : Fin (T-j), u (t.val+j)*v t.val)/(T:ℝ)

/-- A uniform coordinate error D in the fitted scores changes a one-sided
Bartlett sum by at most (b+1)(2MD+D²). This applies to both orientations. -/
theorem bartlettReplacement (T b : ℕ) (hb : b ≤ T) (u v du dv : ℕ → ℝ)
    (M D : ℝ) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hu : ∀ i < T, |u i| ≤ M) (hv : ∀ i < T, |v i| ≤ M)
    (hdu : ∀ i < T, |du i| ≤ D) (hdv : ∀ i < T, |dv i| ≤ D) :
    |bartlettSum b (fun j => scoreLag T j (u+du) (v+dv)) -
      bartlettSum b (fun j => scoreLag T j u v)| ≤ ((b:ℝ)+1)*(2*M*D+D^2) := by
  have lag (j : ℕ) (hj : j ≤ b) :
      |scoreLag T j (u+du) (v+dv) - scoreLag T j u v| ≤ 2*M*D+D^2 := by
    have h := fittedLagDifference (T-j) j (fun t => u (t.val+j)) (fun t => v t.val)
      (fun t => du (t.val+j)) (fun t => dv t.val) M D
      (fun t => hu _ (by have := t.isLt; omega)) (fun t => hv _ (by have := t.isLt; omega))
      (fun t => hdu _ (by have := t.isLt; omega)) (fun t => hdv _ (by have := t.isLt; omega))
    have sumN : ((T-j:ℕ):ℝ)+j = T := by exact_mod_cast Nat.sub_add_cancel (hj.trans hb)
    rw [sumN] at h
    exact h.trans (mul_le_of_le_one_left (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le T j) (by positivity)))
  unfold bartlettSum
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ range (b+1), (2*M*D+D^2) := sum_le_sum fun j hj => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (weight_bounds _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bounds _ _).2).trans
        (lag j (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp [mul_add]

/-- For independent observations, centered scalar lag products from disjoint
date pairs have zero cross-moment. At most three starting dates can overlap
a fixed pair, uniformly in the lag and the sample size. -/
theorem independentLagCovarianceRows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (ind : ProbabilityTheory.iIndepFun X P)
    (meas : ∀ i, Measurable (X i)) (N lag : ℕ) (C : ℝ) (pos : 0 ≤ C)
    (hi : ∀ i, Integrable (X i * X (i+lag)) P) :
    let centered := fun (i : ℕ) ω => X i ω * X (i+lag) ω - ∫ w, X i w * X (i+lag) w ∂P
    (∀ i j : Fin N, |∫ ω, centered i ω * centered j ω ∂P| ≤ C) →
    ∀ i : Fin N, ∑ j : Fin N, |∫ ω, centered i ω * centered j ω ∂P| ≤ 3*C := by
  classical
  intro centered bound i
  let dates : Finset ℕ := {i.val, i.val+lag, i.val-lag}
  let hits := univ.filter fun j : Fin N => j.val ∈ dates
  have card : hits.card ≤ 3 := by
    rw [← card_image_of_injective hits Fin.val_injective]
    apply le_trans (card_le_card (show hits.image Fin.val ⊆ dates by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2))
    dsimp [dates]
    exact (card_insert_le ..).trans (by have := card_insert_le (i.val+lag) ({i.val-lag} : Finset ℕ); simp at this; omega)
  have mean (j : ℕ) : ∫ ω, centered j ω ∂P = 0 := by
    dsimp [centered]
    have hint : Integrable (fun ω => X j ω * X (j+lag) ω) P := hi j
    rw [integral_sub hint (integrable_const _)]
    simp
  have off (j : Fin N) (hj : j ∉ hits) : (∫ ω, centered i ω * centered j ω ∂P) = 0 := by
    simp [hits, dates] at hj
    have independent := ind.indepFun_mul_mul meas i (i+lag) j (j+lag)
      (by omega) (by omega) (by omega) (by omega)
    have centeredInd := independent.comp
      (measurable_id.sub (measurable_const (a := ∫ ω, X i ω * X (i+lag) ω ∂P)))
      (measurable_id.sub (measurable_const (a := ∫ ω, X j ω * X (j+lag) ω ∂P)))
    change ProbabilityTheory.IndepFun (centered i) (centered j) P at centeredInd
    change integral P (centered i * centered j) = 0
    rw [centeredInd.integral_mul_of_integrable ((hi i).sub (integrable_const _))
      ((hi j).sub (integrable_const _)), mean, zero_mul]
  calc
    _ = ∑ j ∈ hits, |∫ ω, centered i ω * centered j ω ∂P| := by
      apply (sum_subset (subset_univ _) _).symm
      intro j _ hj
      simp [off j hj]
    _ ≤ ∑ _j ∈ hits, C := sum_le_sum fun j _ => bound i j
    _ = hits.card * C := by simp
    _ ≤ 3*C := mul_le_mul_of_nonneg_right (by exact_mod_cast card) pos

/-- For observations whose date pairs are independent beyond distance m, each
lag-product covariance row is supported on three intervals of length 2m+1. -/
theorem crossDependenceLagCovarianceRows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℝ) (m : ℕ)
    (blocks : ∀ a b c d : ℕ,
      (∀ u ∈ ({a,b} : Finset ℕ), ∀ v ∈ ({c,d} : Finset ℕ), u+m < v ∨ v+m < u) →
      ProbabilityTheory.IndepFun (X a * Y b) (X c * Y d) P)
    (N lag : ℕ) (C : ℝ) (pos : 0 ≤ C)
    (hi : ∀ i, Integrable (X i * Y (i+lag)) P) :
    let centered := fun (i : ℕ) ω => X i ω * Y (i+lag) ω - ∫ w, X i w * Y (i+lag) w ∂P
    (∀ i j : Fin N, |∫ ω, centered i ω * centered j ω ∂P| ≤ C) →
    ∀ i : Fin N, ∑ j : Fin N, |∫ ω, centered i ω * centered j ω ∂P| ≤ (3*(2*m+1):ℕ)*C := by
  classical
  intro centered bound i
  let near := fun t : ℕ => Icc (t-m) (t+m)
  let dates := near i.val ∪ near (i.val+lag) ∪ near (i.val-lag)
  let hits := univ.filter fun j : Fin N => j.val ∈ dates
  have size (t : ℕ) : (near t).card ≤ 2*m+1 := by simp [near]; omega
  have card : hits.card ≤ 3*(2*m+1) := by
    rw [← card_image_of_injective hits Fin.val_injective]
    apply le_trans (card_le_card (show hits.image Fin.val ⊆ dates by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2))
    have h₁ := card_union_le (near i.val) (near (i.val+lag))
    have h₂ := card_union_le (near i.val ∪ near (i.val+lag)) (near (i.val-lag))
    dsimp only [dates]
    have := size i.val
    have := size (i.val+lag)
    have := size (i.val-lag)
    omega
  have mean (j : ℕ) : ∫ ω, centered j ω ∂P = 0 := by
    dsimp [centered]
    have hint : Integrable (fun ω => X j ω * Y (j+lag) ω) P := hi j
    rw [integral_sub hint (integrable_const _)]
    simp
  have off (j : Fin N) (hj : j ∉ hits) : (∫ ω, centered i ω * centered j ω ∂P) = 0 := by
    simp [hits, dates, near] at hj
    have independent := blocks i (i+lag) j (j+lag) (by
      intro u hu v hv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega)
    have centeredInd := independent.comp
      (measurable_id.sub (measurable_const (a := ∫ ω, X i ω * Y (i+lag) ω ∂P)))
      (measurable_id.sub (measurable_const (a := ∫ ω, X j ω * Y (j+lag) ω ∂P)))
    change ProbabilityTheory.IndepFun (centered i) (centered j) P at centeredInd
    change integral P (centered i * centered j) = 0
    rw [centeredInd.integral_mul_of_integrable ((hi i).sub (integrable_const _))
      ((hi j).sub (integrable_const _)), mean, zero_mul]
  calc
    _ = ∑ j ∈ hits, |∫ ω, centered i ω * centered j ω ∂P| := by
      apply (sum_subset (subset_univ _) _).symm
      intro j _ hj
      simp [off j hj]
    _ ≤ ∑ _j ∈ hits, C := sum_le_sum fun j _ => bound i j
    _ = hits.card * C := by simp
    _ ≤ (3*(2*m+1):ℕ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast card) pos

theorem finiteDependenceLagCovarianceRows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (m : ℕ)
    (blocks : ∀ a b c d : ℕ,
      (∀ u ∈ ({a,b} : Finset ℕ), ∀ v ∈ ({c,d} : Finset ℕ), u+m < v ∨ v+m < u) →
      ProbabilityTheory.IndepFun (X a * X b) (X c * X d) P)
    (N lag : ℕ) (C : ℝ) (pos : 0 ≤ C)
    (hi : ∀ i, Integrable (X i * X (i+lag)) P) :
    let centered := fun (i : ℕ) ω => X i ω * X (i+lag) ω - ∫ w, X i w * X (i+lag) w ∂P
    (∀ i j : Fin N, |∫ ω, centered i ω * centered j ω ∂P| ≤ C) →
    ∀ i : Fin N, ∑ j : Fin N, |∫ ω, centered i ω * centered j ω ∂P| ≤ (3*(2*m+1):ℕ)*C := by
  exact crossDependenceLagCovarianceRows P X X m blocks N lag C pos hi

/-- At lag j a covariance envelope may peak at offsets 0, j and -j.
Each translate of a nonnegative summable envelope contributes at most its
total mass, independently of the lag or the length of the series. -/
theorem summableLagProductError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N lag : ℕ) (hN : 0 < N) (x : Fin N → Ω → ℝ)
    (hi : ∀ i, Integrable (x i) P)
    (hij : ∀ i j, Integrable (fun ω => x i ω * x j ω) P)
    (g : ℤ → ℝ) (hg : Summable g) (pos : ∀ k, 0 ≤ g k)
    (decay : ∀ i j : Fin N, let k : ℤ := (j.val : ℤ) - i.val
      |∫ ω, x i ω * x j ω ∂P| ≤ g k + g (k+lag) + g (k-lag)) :
    (∫ ω, |(∑ i, x i ω)/(N:ℝ)| ∂P) ≤ Real.sqrt ((3 * ∑' k, g k)/N) := by
  apply lagProductMeanError P N hN x hi hij
  intro i
  have translated (a : ℤ) : (∑ j : Fin N, g ((j.val : ℤ) + a)) ≤ ∑' k, g k := by
    let f := fun j : Fin N => (j.val : ℤ) + a
    have inj : Function.Injective f := by
      intro u v h
      apply Fin.ext
      dsimp [f] at h
      omega
    change (∑ j : Fin N, g (f j)) ≤ _
    rw [← sum_image (f := g) (g := f) (fun _ _ _ _ eq => inj eq)]
    exact hg.sum_le_tsum _ (fun j _ => pos j)
  have h := sum_le_sum (s := univ) (fun j _ => decay i j)
  simp only [sum_add_distrib] at h
  have a := translated (-(i.val : ℤ))
  have b := translated (-(i.val : ℤ) + lag)
  have c := translated (-(i.val : ℤ) - lag)
  simp only [sub_eq_add_neg, add_assoc] at *
  linarith

/-- Equation 41, one component. Absolute summability of stationary
autocovariances bounds the mean squared error by their absolute sum / N. -/
theorem stationaryMeanSquare {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ : ℝ) (γ : ℤ → ℝ)
    (summ : Summable fun k => |γ k|)
    (hi : ∀ i j, Integrable (fun ω => (X i ω - μ)*(X j ω - μ)) P)
    (cov : ∀ i j, (∫ ω, (X i ω - μ)*(X j ω - μ) ∂P) = γ ((j:ℤ)-i))
    (N : ℕ) (hN : 0 < N) :
    (∫ ω, ((∑ i ∈ range N, X i ω)/(N:ℝ) - μ)^2 ∂P) ≤ (∑' k, |γ k|)/N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have expand (ω : Ω) : ((∑ i ∈ range N, X i ω)/(N:ℝ) - μ)^2 =
      (∑ i ∈ range N, ∑ j ∈ range N, (X i ω-μ)*(X j ω-μ))/(N:ℝ)^2 := by
    rw [show (∑ i ∈ range N, X i ω)/(N:ℝ) - μ = (∑ i ∈ range N, (X i ω-μ))/(N:ℝ) by
      rw [sum_sub_distrib]; simp; field_simp]
    rw [div_pow, pow_two, sum_mul]
    simp only [mul_sum]
  simp_rw [expand, integral_div, integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => hi i j)), integral_finset_sum _ (fun j _ => hi _ j), cov]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  have row (i : ℕ) : (∑ j ∈ range N, γ ((j:ℤ)-i)) ≤ ∑' k, |γ k| := by
    apply le_trans (sum_le_sum fun j (_ : j ∈ range N) => le_abs_self _)
    let f := fun j : ℕ => (j:ℤ)-i
    have inj : Function.Injective f := by intro a b h; dsimp [f] at h; omega
    change (∑ j ∈ range N, |γ (f j)|) ≤ _
    rw [← sum_image (f := fun k => |γ k|) (g := f) (fun _ _ _ _ e => inj e)]
    exact summ.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ _i ∈ range N, ∑' k, |γ k| := sum_le_sum fun i _ => row i
    _ = _ := by simp; field_simp; ring

/-- Equation 42, one matrix entry. Summing the stationary covariance
matrix over observation pairs and dividing by N gives the two-sided
long-run covariance limit. The zero lag enters exactly once. -/
theorem longRunCovariance (γ : ℤ → ℝ)
    (summ : Summable fun k : ℕ => γ ((k:ℤ)+1) + γ (-((k:ℤ)+1))) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, ∑ j ∈ range n, γ ((j:ℤ)-i))
      atTop (𝓝 (γ 0 + ∑' k : ℕ, (γ ((k:ℤ)+1) + γ (-((k:ℤ)+1))))) := by
  let g := fun k : ℕ => γ ((k:ℤ)+1) + γ (-((k:ℤ)+1))
  let layer := fun n : ℕ => γ 0 + ∑ k ∈ range n, g k
  have identity (n : ℕ) : (∑ i ∈ range n, ∑ j ∈ range n, γ ((j:ℤ)-i)) =
      ∑ i ∈ range n, layer i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ (f := layer)]
      simp_rw [sum_range_succ (f := fun j : ℕ => γ ((j:ℤ)-_))]
      rw [sum_add_distrib, ih]
      have cross : (∑ i ∈ range n, γ ((n:ℤ)-i)) + (∑ i ∈ range n, γ ((i:ℤ)-n)) =
          ∑ k ∈ range n, g k := by
        rw [← sum_add_distrib, ← sum_range_reflect g n]
        apply sum_congr rfl
        intro i hi
        have lt := mem_range.mp hi
        have eq : ((n-1-i:ℕ):ℤ)+1 = (n:ℤ)-i := by omega
        simp only [g, eq, neg_sub]
      simp only [sub_self]
      dsimp only [layer] at *
      linarith
  have lim : Tendsto layer atTop (𝓝 (γ 0 + ∑' k, g k)) :=
    tendsto_const_nhds.add summ.hasSum.tendsto_sum_nat
  simpa only [identity] using lim.cesaro

/-- The scaled cross-moment of two centered sample means converges entrywise
to the two-sided sum in equation 42, allowing asymmetric cross-covariances. -/
theorem stationaryMeanCrossLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (γ : ℤ → ℝ)
    (hi : ∀ i j, Integrable (fun ω => X i ω * Y j ω) P)
    (cov : ∀ i j, (∫ ω, X i ω * Y j ω ∂P) = γ ((j:ℤ)-i))
    (summ : Summable fun k : ℕ => γ ((k:ℤ)+1) + γ (-((k:ℤ)+1))) :
    Tendsto (fun n : ℕ => n * ∫ ω, ((∑ i ∈ range n, X i ω)/(n:ℝ)) *
      ((∑ j ∈ range n, Y j ω)/(n:ℝ)) ∂P) atTop
      (𝓝 (γ 0 + ∑' k : ℕ, (γ ((k:ℤ)+1) + γ (-((k:ℤ)+1))))) := by
  apply (longRunCovariance γ summ).congr
  intro n
  have expand (ω : Ω) : ((∑ i ∈ range n, X i ω)/(n:ℝ))*((∑ j ∈ range n, Y j ω)/(n:ℝ)) =
      (∑ i ∈ range n, ∑ j ∈ range n, X i ω * Y j ω)/((n:ℝ)*n) := by
    rw [div_mul_div_comm, sum_mul]; simp only [mul_sum]
  simp_rw [expand, integral_div,
    integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j)),
    integral_finset_sum _ (fun j _ => hi _ j), cov]
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  · field_simp; ring

/-- Equation 43. U and V are two coordinate loadings of each centered
innovation, indexed by coefficient lag. Orthogonality of innovations at
distinct dates suffices, including for correlated innovation coordinates. -/
theorem movingAverageCutoff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℕ) (U V : Fin (q+1) → ℤ → Ω → ℝ)
    (hi : ∀ i j a b, Integrable (fun ω => U i a ω * V j b ω) P)
    (white : ∀ i j a b, a ≠ b → (∫ ω, U i a ω * V j b ω ∂P) = 0)
    (s t : ℤ) (far : s + q < t ∨ t + q < s) :
    (∫ ω, (∑ i, U i (s-i.val) ω) * (∑ j, V j (t-j.val) ω) ∂P) = 0 := by
  simp_rw [sum_mul, mul_sum, integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => hi i j _ _)), integral_finset_sum _ (fun j _ => hi _ j _ _)]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  apply white
  have := i.isLt
  have := j.isLt
  omega

/-- With lag support from -q through q the covariance limit of equation 42
is exactly the finite two-sided sum in equation 43. -/
theorem finiteLagLongRunCovariance (q : ℕ) (γ : ℤ → ℝ)
    (cutoff : ∀ v : ℤ, v < -(q:ℤ) ∨ (q:ℤ) < v → γ v = 0) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, ∑ j ∈ range n, γ ((j:ℤ)-i))
      atTop (𝓝 (γ 0 + ∑ k ∈ range q, (γ ((k:ℤ)+1) + γ (-((k:ℤ)+1))))) := by
  let g := fun k : ℕ => γ ((k:ℤ)+1) + γ (-((k:ℤ)+1))
  have vanishes (k : ℕ) (hk : k ∉ range q) : g k = 0 := by
    have h : q ≤ k := by simpa using hk
    simp only [g, cutoff _ (Or.inr (show (q:ℤ) < (k:ℤ)+1 by omega)),
      cutoff _ (Or.inl (show -((k:ℤ)+1) < -(q:ℤ) by omega)), add_zero]
  have hs := hasSum_sum_of_ne_finset_zero vanishes
  have limit := longRunCovariance γ hs.summable
  change Tendsto _ _ (𝓝 (γ 0 + ∑ k ∈ range q, g k))
  rw [← hs.tsum_eq]
  exact limit

/-- Equation 45. Subtracting full-sample means a and b from the two
coordinates changes the lag product by two partial sums and a pair-count
term. Its denominator is the full sample size T. -/
theorem centeredLagIdentity (T j : ℕ) (u v : ℕ → ℝ) (a b : ℝ) :
    scoreLag T j (fun t => u t-a) (fun t => v t-b) =
      scoreLag T j u v - b * scoreLag T j u (fun _ => 1)
      - a * scoreLag T j (fun _ => 1) v + a*b*((T-j:ℕ):ℝ)/(T:ℝ) := by
  unfold scoreLag
  simp only [mul_one, one_mul]
  have expand (t : Fin (T-j)) : (u (t.val+j)-a)*(v t.val-b) =
      u (t.val+j)*v t.val - b*u (t.val+j) - a*v t.val + a*b := by ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Fixed-lag sample centering preserves consistency when both mean errors
vanish, the two partial means converge, and the oracle lag product converges.
The same deterministic limit argument applies on each path of a strong law. -/
theorem centeredLagLimit (j : ℕ) (u v : ℕ → ℝ) (a b : ℕ → ℝ) (γ U V : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hu : Tendsto (fun T => scoreLag T j u (fun _ => 1)) atTop (𝓝 U))
    (hv : Tendsto (fun T => scoreLag T j (fun _ => 1) v) atTop (𝓝 V))
    (raw : Tendsto (fun T => scoreLag T j u v) atTop (𝓝 γ)) :
    Tendsto (fun T => scoreLag T j (fun t => u t-a T) (fun t => v t-b T)) atTop (𝓝 γ) := by
  have count : ∀ T : ℕ, |((T-j:ℕ):ℝ)/(T:ℝ)| ≤ 1 := by
    intro T
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le T j) (Nat.cast_nonneg _)
  have last : Tendsto (fun T : ℕ => a T*b T*((T-j:ℕ):ℝ)/(T:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa using (ha.mul hb).abs)
    intro T
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (count T)
  simp_rw [centeredLagIdentity]
  simpa using ((raw.sub (hb.mul hu)).sub (ha.mul hv)).add last

/-- Equations 44–45, fixed q. The full-sample means of the centered scores
are calculated from the data. Consistency of the included population-centered
lag products and convergence of their two partial means give the whole
matrix limit, with the transposed orientation added only for positive lags. -/
theorem fixedOrderCovarianceLimit {k : Type*} (q : ℕ) (u : k → ℕ → ℝ)
    (Γ : ℕ → Matrix k k ℝ) (left right : ℕ → k → ℝ)
    (hl : ∀ j ≤ q, ∀ i, Tendsto (fun T => scoreLag T j (u i) (fun _ => 1))
      atTop (𝓝 (left j i)))
    (hr : ∀ j ≤ q, ∀ i, Tendsto (fun T => scoreLag T j (fun _ => 1) (u i))
      atTop (𝓝 (right j i)))
    (zeroMean : ∀ i, left 0 i = 0)
    (oracle : ∀ j ≤ q, ∀ i l, Tendsto (fun T => scoreLag T j (u i) (u l))
      atTop (𝓝 (Γ j i l))) :
    let mean := fun T i => scoreLag T 0 (u i) (fun _ => 1)
    let fit := fun T j i l => scoreLag T j (fun t => u i t - mean T i)
      (fun t => u l t - mean T l)
    Tendsto (fun T i l => fit T 0 i l +
      ∑ h ∈ range q, (fit T (h+1) i l + fit T (h+1) l i)) atTop
      (𝓝 (fun i l => Γ 0 i l + ∑ h ∈ range q, (Γ (h+1) i l + Γ (h+1) l i))) := by
  intro mean fit
  have hm (i : k) : Tendsto (fun T => mean T i) atTop (𝓝 0) := by
    simpa [mean, zeroMean] using hl 0 (Nat.zero_le q) i
  have lag (j : ℕ) (hj : j ≤ q) (i l : k) :
      Tendsto (fun T => fit T j i l) atTop (𝓝 (Γ j i l)) :=
    centeredLagLimit j _ _ _ _ _ _ _ (hm i) (hm l) (hl j hj i) (hr j hj l) (oracle j hj i l)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro l
  apply (lag 0 (Nat.zero_le q) i l).add
  exact tendsto_finset_sum _ fun h hh =>
    (lag _ (mem_range.mp hh) i l).add (lag _ (mem_range.mp hh) l i)

/-- Equations 44–46. On the centered sample (1,-2,1), truncation at
lag one gives a negative variance estimate; the Bartlett estimate is 2/3. -/
theorem negativeTruncatedVariance :
    let y := fun t : ℕ => if t = 1 then (-2 : ℝ) else 1
    let g := fun j => scoreLag 3 j y y
    (∑ t ∈ range 3, y t) = 0 ∧ g 0 + 2*g 1 = -2/3 ∧
      g 0 + 2*(1-(1:ℝ)/2)*g 1 = 2/3 := by
  intro y g
  have zero : g 0 = 2 := by
    change (∑ t : Fin 3, y (t.val+0)*y t.val)/(3:ℝ) = 2
    norm_num [Fin.sum_univ_succ, y]
  have one : g 1 = -4/3 := by
    change (∑ t : Fin 2, y (t.val+1)*y t.val)/(3:ℝ) = -4/3
    norm_num [Fin.sum_univ_succ, y]
  rw [zero, one]
  norm_num [sum_range_succ, y]

/-- Equation 52. Dividing the covariance of the root-T coefficient by T
cancels all normalizations in the Gram and score cross-product matrices. -/
theorem coefficientSandwichScale {k : Type*} [Fintype k] [DecidableEq k]
    (G M : Matrix k k ℝ) (hG : IsUnit G.det) (T : ℝ) (hT : 0 < T) :
    T⁻¹ • ((T⁻¹ • G)⁻¹ * (T⁻¹ • M) * (T⁻¹ • G)⁻¹) = G⁻¹ * M * G⁻¹ := by
  letI : Invertible T⁻¹ := invertibleOfNonzero (inv_ne_zero hT.ne')
  rw [Matrix.inv_smul _ _ hG, invOf_eq_inv, inv_inv]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hT.ne']

/-- Equations 50–52. Congruence by the inverse Gram matrix preserves the
Bartlett Gram representation for the covariance of the coefficients. -/
theorem coefficientNeweyWestPSD {T q : ℕ} {k : Type*} [Fintype k] [DecidableEq k]
    (X Z : Matrix (Fin T) k ℝ) :
    let A := (Xᵀ*X)⁻¹
    (A * (Zᵀ * ((windowMatrix T q)ᵀ * windowMatrix T q) * Z) * A).PosSemidef := by
  intro A
  have sym : Aᵀ = A := by simp [A, transpose_nonsing_inv, transpose_mul]
  have gram := Matrix.posSemidef_conjTranspose_mul_self (windowMatrix T q * Z * A)
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, sym] using gram

open ProbabilityTheory MeasureTheory

/-- A score can be any measurable function of m+1 consecutive independent
innovations. Products on two separated pairs of dates depend on disjoint
innovation sets, even when the windows within either pair overlap. -/
theorem windowCrossProductIndependence {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (e : ℕ → Ω → A) (ind : iIndepFun e P) (me : ∀ t, Measurable (e t))
    (m : ℕ) (f g : ℕ → (Fin (m+1) → A) → ℝ) (mf : ∀ t, Measurable (f t)) (mg : ∀ t, Measurable (g t))
    (a b c d : ℕ) (sep : ∀ u ∈ ({a,b} : Finset ℕ), ∀ v ∈ ({c,d} : Finset ℕ),
      u+m < v ∨ v+m < u) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    let Y := fun t ω => g t (fun j => e (t+j.val) ω)
    IndepFun (X a * Y b) (X c * Y d) P := by
  intro X Y
  let win := fun t => Icc t (t+m)
  let pair := fun u v => win u ∪ win v
  have dis : Disjoint (pair a b) (pair c d) := by
    apply disjoint_left.mpr
    intro t ht ht'
    simp only [pair,win,mem_union,mem_Icc] at ht ht'
    have ac := sep a (by simp) c (by simp)
    have ad := sep a (by simp) d (by simp)
    have bc := sep b (by simp) c (by simp)
    have bd := sep b (by simp) d (by simp)
    omega
  let read (S : Finset ℕ) (t : ℕ) (sub : win t ⊆ S) (z : S → A) :=
    (fun j : Fin (m+1) => z ⟨t+j.val, sub (mem_Icc.mpr ⟨by omega,by have := j.isLt; omega⟩)⟩)
  have mr S t sub : Measurable (read S t sub) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let prod (u v : ℕ) (z : pair u v → A) :=
    f u (read _ u subset_union_left z) * g v (read _ v subset_union_right z)
  have mp u v : Measurable (prod u v) := ((mf u).comp (mr _ _ _)).mul ((mg v).comp (mr _ _ _))
  exact (ind.indepFun_finset _ _ dis me).comp (mp a b) (mp c d)

theorem windowScoreProductIndependence {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (e : ℕ → Ω → A) (ind : iIndepFun e P) (me : ∀ t, Measurable (e t))
    (m : ℕ) (f : ℕ → (Fin (m+1) → A) → ℝ) (mf : ∀ t, Measurable (f t))
    (a b c d : ℕ) (sep : ∀ u ∈ ({a,b} : Finset ℕ), ∀ v ∈ ({c,d} : Finset ℕ),
      u+m < v ∨ v+m < u) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    IndepFun (X a * X b) (X c * X d) P := by
  exact windowCrossProductIndependence P e ind me m f f mf mf a b c d sep

private theorem crossMomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V : Ω → ℝ) (hu : MemLp U 2 P) (hv : MemLp V 2 P) (C : ℝ)
    (bu : (∫ ω, (U ω)^2 ∂P) ≤ C) (bv : (∫ ω, (V ω)^2 ∂P) ≤ C) :
    |∫ ω, U ω*V ω ∂P| ≤ C := by
  have bound := integral_mono (hu.integrable_mul hv).abs
    ((hu.integrable_sq.add hv.integrable_sq).div_const 2)
    (show ∀ ω, |U ω*V ω| ≤ ((U ω)^2+(V ω)^2)/2 by
      intro ω; apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (U ω + V ω),sq_nonneg (U ω - V ω)])
  simp only [Pi.add_apply, Pi.mul_apply, integral_div,integral_add hu.integrable_sq hv.integrable_sq] at bound
  exact (abs_integral_le_integral_abs ..).trans (by linarith)

private theorem fourFourTwo : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

/-- Uniform fourth moments bound every covariance of two centered lag products,
without requiring independence at overlapping dates. -/
theorem crossLagFourthMomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X W : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 4 P)
    (C : ℝ) (lw : ∀ i, MemLp (W i) 4 P) (fw : ∀ i, (∫ ω, (W i ω)^4 ∂P) ≤ C) (fourth : ∀ i, (∫ ω, (X i ω)^4 ∂P) ≤ C) (lag i j : ℕ) :
    let Y := fun k ω => X k ω*W (k+lag) ω
    let Z := fun k ω => Y k ω - ∫ w, Y k w ∂P
    |∫ ω, Z i ω*Z j ω ∂P| ≤ C := by
  intro Y Z
  have prod {U V : Ω → ℝ} (hu : MemLp U 4 P) (hv : MemLp V 4 P) : MemLp (U * V) 2 P := by
    letI := fourFourTwo
    exact hv.mul hu
  have zlp k : MemLp (Z k) 2 P := (prod (lp k) (lw (k+lag))).sub (memLp_const _)
  have zz k : (∫ ω, (Z k ω)^2 ∂P) ≤ C := by
    have ylp : MemLp (Y k) 2 P := prod (lp k) (lw (k+lag))
    rw [show (∫ ω, (Z k ω)^2 ∂P) = variance (Y k) P from
      (variance_eq_integral ylp.aestronglyMeasurable.aemeasurable).symm, variance_def' ylp]
    have f (u : Ω → ℝ) (h : (∫ ω, (u ω)^4 ∂P) ≤ C) : (∫ ω, (u ω*u ω)^2 ∂P) ≤ C := by simpa only [← sq,← pow_mul] using h
    have b := (abs_le.mp (crossMomentBound P _ _ (prod (lp k) (lp k)) (prod (lw (k+lag)) (lw (k+lag))) C (f _ (fourth k)) (f _ (fw (k+lag))))).2
    simp only [Pi.mul_apply] at b
    have eqn ω : ((Y k)^2) ω = (X k ω*X k ω)*(W (k+lag) ω*W (k+lag) ω) := by dsimp [Y]; ring
    simp_rw [eqn]
    exact (sub_le_self _ (sq_nonneg _)).trans b
  exact crossMomentBound P _ _ (zlp i) (zlp j) C (zz i) (zz j)

theorem lagFourthMomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 4 P)
    (C : ℝ) (fourth : ∀ i, (∫ ω, (X i ω)^4 ∂P) ≤ C) (lag i j : ℕ) :
    let Y := fun k ω => X k ω*X (k+lag) ω
    let Z := fun k ω => Y k ω - ∫ w, Y k w ∂P
    |∫ ω, Z i ω*Z j ω ∂P| ≤ C := by
  exact crossLagFourthMomentBound P X X lp C lp fourth fourth lag i j

/-- For a finite-window score, full-sample normalization gives separate
sampling and endpoint errors at each lag. The bound only requires independent
innovations, uniformly bounded fourth moments, and a common lag moment. -/
theorem windowCrossLagEstimationError {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f g : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (mg : ∀ t, Measurable (g t)) (N lag : ℕ) (hn : 0 < N) (C γ : ℝ) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    let Y := fun t ω => g t (fun j => e (t+j.val) ω)
    (∀ t, MemLp (Y t) 4 P) → (∀ t, (∫ ω, (Y t ω)^4 ∂P) ≤ C) →
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t, (∫ ω, X t ω*Y (t+lag) ω ∂P) = γ) →
    (∫ ω, |(∑ i : Fin N, X i ω*Y (i.val+lag) ω)/((N:ℝ)+lag)-γ| ∂P) ≤
      (N/((N:ℝ)+lag))*Real.sqrt (((3*(2*m+1):ℕ):ℝ)*C/N) + (lag/((N:ℝ)+lag))*|γ| := by
  intro X Y ly fy lp fourth moment
  letI := fourFourTwo
  have prod t : MemLp (X t * Y (t+lag)) 2 P := (ly _).mul (lp _)
  have z t : MemLp (fun ω => X t ω*Y (t+lag) ω - γ) 2 P := (prod t).sub (memLp_const _)
  have pos : 0 ≤ C := (integral_nonneg fun ω => by positivity).trans (fourth 0)
  have rows := crossDependenceLagCovarianceRows P X Y m (windowCrossProductIndependence P e ind me m f g mf mg)
    N lag C pos (fun t => (prod t).integrable (by norm_num))
    (fun i j => crossLagFourthMomentBound P X Y lp C ly fy fourth lag i j)
  apply fullSampleLagError P N lag hn γ (fun i ω => X i ω*Y (i.val+lag) ω)
    (fun i => (z i).integrable (by norm_num)) (fun i j => (z i).integrable_mul (z j))
  simpa only [moment] using rows

theorem windowLagEstimationError {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (N lag : ℕ) (hn : 0 < N) (C γ : ℝ) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t, (∫ ω, X t ω*X (t+lag) ω ∂P) = γ) →
    (∫ ω, |(∑ i : Fin N, X i ω*X (i.val+lag) ω)/((N:ℝ)+lag)-γ| ∂P) ≤
      (N/((N:ℝ)+lag))*Real.sqrt (((3*(2*m+1):ℕ):ℝ)*C/N) + (lag/((N:ℝ)+lag))*|γ| := by
  exact fun lp fourth => windowCrossLagEstimationError P e ind me m f f mf mf N lag hn C γ lp fourth lp fourth

/-- Finite-sample sampling error for the one-sided Bartlett sum around its
population Bartlett sum, retaining the actual weight and usable pair count
at every lag. The population taper bias is separate. -/
theorem windowBartlettSamplingError {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (T b : ℕ) (hb : b < T) (C : ℝ) (γ : ℕ → ℝ) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    let est := fun ω j => (∑ i : Fin (T-j), X i ω*X (i.val+j) ω)/(T:ℝ)
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t j, (∫ ω, X t ω*X (t+j) ω ∂P) = γ j) →
    (∫ ω, |bartlettSum b (est ω) - bartlettSum b γ| ∂P) ≤
      ∑ j ∈ range (b+1), weight b j * (((T-j:ℕ):ℝ)/T *
        Real.sqrt (((3*(2*m+1):ℕ):ℝ)*C/(T-j:ℕ)) + (j:ℝ)/T * |γ j|) := by
  intro X est lp fourth moment
  let d := fun j ω => weight b j * (est ω j - γ j)
  have hi j : Integrable (fun ω => est ω j - γ j) P := by
    apply Integrable.sub _ (integrable_const _)
    apply Integrable.div_const
    apply integrable_finset_sum
    intro i _
    exact ((lp _).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).integrable_mul
      ((lp _).mono_exponent (by norm_num : (2:ENNReal) ≤ 4))
  have hd j : Integrable (d j) P := (hi j).const_mul _
  have expand ω : bartlettSum b (est ω) - bartlettSum b γ = ∑ j ∈ range (b+1), d j ω := by
    simp only [bartlettSum,d,mul_sub,sum_sub_distrib]
  simp_rw [expand]
  calc
    _ ≤ ∫ ω, ∑ j ∈ range (b+1), |d j ω| ∂P := integral_mono
      (integrable_finset_sum _ fun j _ => hd j).abs
      (integrable_finset_sum _ fun j _ => (hd j).abs) (fun _ => abs_sum_le_sum_abs ..)
    _ = _ := integral_finset_sum _ (fun j _ => (hd j).abs)
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hjT : j ≤ T := by omega
      have den : ((T-j:ℕ):ℝ)+j = T := by rw [Nat.cast_sub hjT]; ring
      have err := windowLagEstimationError P e ind me m f mf (T-j) j (by omega) C (γ j)
        lp fourth (fun t => moment t j)
      rw [den] at err
      simp only [d,abs_mul,abs_of_nonneg (weight_bounds b j).1,integral_const_mul]
      exact mul_le_mul_of_nonneg_left err (weight_bounds b j).1
/-- When the bandwidth covers the covariance support, Bartlett tapering
subtracts the first lag-weighted moment divided by b+1. Positive lags
of g may already combine the two directions as in equation 44. -/
theorem finiteBartlettBias (g : ℕ → ℝ) (q b : ℕ) (cover : q ≤ b)
    (cutoff : ∀ j, q < j → g j = 0) :
    bartlettSum b g - (∑ j ∈ range (q+1), g j) =
      -(∑ j ∈ range (q+1), (j:ℝ)*g j)/((b:ℝ)+1) := by
  have restrict : bartlettSum b g = ∑ j ∈ range (q+1), weight b j * g j := by
    symm
    apply sum_subset (range_mono (by omega : q+1 ≤ b+1))
    intro j _ outside
    rw [cutoff j (by simpa using outside),mul_zero]
  rw [restrict, neg_div, sum_div, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  have le : (j:ℝ) ≤ b+1 := by exact_mod_cast (show j ≤ b+1 by have := mem_range.mp hj; omega)
  have pos : 0 < (b:ℝ)+1 := by positivity
  rw [weight,max_eq_right (sub_nonneg.mpr ((div_le_one pos).mpr le))]
  ring

/-- Mean absolute error around the two-sided finite-support target. The
entry at zero occurs once and each positive entry combines both signs.
The supplied lag error bounds may vary with the number of usable pairs. -/
theorem finiteBartlettLongRunError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : ℕ → ℝ) (est : Ω → ℕ → ℝ) (q b : ℕ)
    (cover : q ≤ b) (cutoff : ∀ j, q < j → g j = 0) (r : ℕ → ℝ)
    (hi : ∀ j, Integrable (fun ω => est ω j - g j) P)
    (err : ∀ j ≤ b, (∫ ω, |est ω j - g j| ∂P) ≤ r j) :
    (∫ ω, |bartlettSum b (est ω) - ∑ j ∈ range (q+1), g j| ∂P) ≤
      bartlettSum b r + |∑ j ∈ range (q+1), (j:ℝ)*g j|/((b:ℝ)+1) := by
  let d := fun j ω => weight b j * (est ω j - g j)
  let bias := bartlettSum b g - ∑ j ∈ range (q+1), g j
  have hd j : Integrable (d j) P := (hi j).const_mul _
  have eqn ω : bartlettSum b (est ω) - ∑ j ∈ range (q+1), g j =
      (∑ j ∈ range (b+1), d j ω) + bias := by
    simp only [bartlettSum,d,bias,mul_sub,sum_sub_distrib]; ring
  simp_rw [eqn]
  calc
    _ ≤ ∫ ω, (∑ j ∈ range (b+1), |d j ω|) + |bias| ∂P := by
      apply integral_mono ((integrable_finset_sum _ fun j _ => hd j).add (integrable_const _)).abs
        ((integrable_finset_sum _ fun j _ => (hd j).abs).add (integrable_const _))
      intro ω
      exact (abs_add_le ..).trans (add_le_add_right (abs_sum_le_sum_abs ..) _)
    _ = (∑ j ∈ range (b+1), ∫ ω, |d j ω| ∂P) + |bias| := by
      rw [integral_add (integrable_finset_sum _ fun j _ => (hd j).abs) (integrable_const _),
        integral_finset_sum _ fun j _ => (hd j).abs]; simp
    _ ≤ _ := by
      rw [show bias = _ from finiteBartlettBias g q b cover cutoff, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < (b:ℝ)+1)]
      apply add_le_add_right
      apply sum_le_sum
      intro j hj
      simp only [d,abs_mul,abs_of_nonneg (weight_bounds b j).1,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (err j (by have := mem_range.mp hj; omega)) (weight_bounds b j).1

end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
open MeasureTheory Filter
open scoped Topology

/-- Chapter 2 common-shock example. For centered outcomes, the common
variance contributes at every pair of dates, while the white-noise variance
contributes only on the diagonal. -/
theorem commonShockMeanSquare {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (a v : ℝ)
    (integrable : ∀ i j, Integrable (fun w => Y i w * Y j w) P)
    (cov : ∀ i j, (∫ w, Y i w * Y j w ∂P) = a + if i = j then v else 0)
    (n : ℕ) (hn : 0 < n) :
    (∫ w, ((∑ i ∈ range n, Y i w) / n)^2 ∂P) = a + v/n := by
  have expand (w : Ω) : ((∑ i ∈ range n, Y i w) / n)^2 =
      (∑ i ∈ range n, ∑ j ∈ range n, Y i w * Y j w) / (n:ℝ)^2 := by
    rw [div_pow, pow_two, sum_mul]
    simp_rw [mul_sum]
  simp_rw [expand]
  rw [integral_div, integral_finset_sum]
  · simp_rw [integral_finset_sum _ (fun j _ => integrable _ j), cov]
    have diag : (∑ x ∈ range n, if x < n then v else 0) = ∑ _x ∈ range n, v :=
      sum_congr rfl fun x hx => if_pos (mem_range.mp hx)
    simp [sum_add_distrib, diag]
    field_simp
    <;> ring
  · exact fun i _ => integrable_finset_sum _ fun j _ => integrable i j
end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
open MeasureTheory Filter
open scoped Topology

/-- Averaging observations Z + εᵢ recovers the realized common component
in mean square when the noise terms have equal second moments and zero
cross moments. No independence of Z and the noise is needed here. -/
theorem commonShockRandomLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (ε : ℕ → Ω → ℝ) (v : ℝ)
    (hi : ∀ i j, Integrable (fun w => ε i w * ε j w) P)
    (mom : ∀ i j, (∫ w, ε i w * ε j w ∂P) = if i = j then v else 0) :
    Tendsto (fun n : ℕ => ∫ w, ((∑ i ∈ range n, (Z w + ε i w)) / n - Z w)^2 ∂P)
      atTop (𝓝 0) := by
  apply (tendsto_const_div_atTop_nhds_zero_nat v).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have cancel (w : Ω) : (∑ i ∈ range n, (Z w + ε i w)) / n - Z w =
      (∑ i ∈ range n, ε i w) / n := by
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    <;> ring
  simp_rw [cancel]
  simpa using (commonShockMeanSquare P ε 0 v hi (by simpa using mom) n hn).symm
end EconometricsGuide.HAC
open Finset
namespace EconometricsGuide.HAC

/-- The lost pairs at high lags shrink the effective sample but also reduce
their weight in the estimator normalized by the full sample size. -/
theorem windowSamplingRate (T b : ℕ) (hb : b < T) (K : ℝ) (hK : 0 ≤ K) (γ : ℕ → ℝ) :
    (∑ j ∈ range (b+1), weight b j * (((T-j:ℕ):ℝ)/T *
      Real.sqrt (K/(T-j:ℕ)) + (j:ℝ)/T * |γ j|)) ≤
      ((b:ℝ)+1) * Real.sqrt (K/T) + (b:ℝ)/T * ∑ j ∈ range (b+1), |γ j| := by
  have hT : (0:ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  calc
    _ ≤ ∑ j ∈ range (b+1), (Real.sqrt (K/T) + (b:ℝ)/T * |γ j|) := by
      apply sum_le_sum
      intro j hj
      have hjb : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
      have den : (0:ℝ) < ((T-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (hjb.trans_lt hb)
      have leT : ((T-j:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.sub_le T j
      apply (mul_le_of_le_one_left (by positivity) (weight_bounds b j).2).trans
      apply add_le_add _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hjb) hT.le) (abs_nonneg _))
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc
        _ = ((T-j:ℕ):ℝ) / T * (K/T) := by field_simp [ne_of_gt den, ne_of_gt hT]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hT).2 leT)
    _ = _ := by simp [sum_add_distrib, mul_sum]
end EconometricsGuide.HAC
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace EconometricsGuide.HAC

/-- Mean absolute consistency of the one-sided Bartlett sum of raw score
cross-products for finite innovation windows, with uniform fourth moments. -/
theorem windowBartlettConsistency {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (T b : ℕ → ℕ) (valid : ∀ n, b n < T n)
    (grow : Tendsto b atTop atTop)
    (rate : Tendsto (fun n => ((b n : ℝ)+1)/Real.sqrt (T n)) atTop (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C) (γ : ℕ → ℝ) (summable : Summable fun j => ‖γ j‖) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    let est := fun n ω j => (∑ i : Fin (T n-j), X i ω*X (i.val+j) ω)/(T n:ℝ)
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t j, (∫ ω, X t ω*X (t+j) ω ∂P) = γ j) →
    Tendsto (fun n => ∫ ω, |bartlettSum (b n) (est n ω) - ∑' j, γ j| ∂P) atTop (𝓝 0) := by
  intro X est lp fourth moment
  let K := ((3*(2*m+1):ℕ):ℝ)*C
  let G := ∑' j, ‖γ j‖
  let bias := fun n => bartlettSum (b n) γ - ∑' j, γ j
  have biaslim : Tendsto (fun n => |bias n|) atTop (𝓝 0) := by
    simpa [bias, Function.comp_def] using (((bartlettPopulation γ summable).comp grow).sub_const (∑' j, γ j)).abs
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa using (rate.mul_const (Real.sqrt K + G)).add biaslim)
  intro n
  have hT : (1:ℝ) ≤ T n := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt (valid n))
  have root : Real.sqrt (T n) ≤ T n := by apply (Real.sqrt_le_iff).2; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show (0:ℝ) ≤ T n by positivity)]
  have sam := (windowBartlettSamplingError P e ind me m f mf (T n) (b n) (valid n) C γ lp fourth moment).trans
    (windowSamplingRate _ _ (valid n) K (by dsimp [K]; positivity) γ)
  have hi : Integrable (fun ω => bartlettSum (b n) (est n ω)) P := by
    unfold bartlettSum
    apply integrable_finset_sum
    intro j _
    apply Integrable.const_mul
    apply Integrable.div_const
    apply integrable_finset_sum
    intro i _
    exact ((lp _).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).integrable_mul
      ((lp _).mono_exponent (by norm_num : (2:ENNReal) ≤ 4))
  calc
    _ ≤ ∫ ω, |bartlettSum (b n) (est n ω) - bartlettSum (b n) γ| + |bias n| ∂P := by
      apply integral_mono (hi.sub (integrable_const _)).abs (((hi.sub (integrable_const _)).abs).add (integrable_const _))
      intro ω
      simpa [bias] using abs_sub_le (bartlettSum (b n) (est n ω)) (bartlettSum (b n) γ) (∑' j, γ j)
    _ ≤ _ := by
      rw [integral_add _ (integrable_const |bias n|), integral_const]
      rotate_left
      · exact (hi.sub (integrable_const _)).abs
      simp only [measure_univ, ENNReal.toReal_one, one_smul, Measure.real]
      apply add_le_add_right
      apply sam.trans
      rw [Real.sqrt_div (by dsimp [K]; positivity), mul_add]
      apply add_le_add (by exact le_of_eq (by ring))
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.2 (by linarith)) root
      · exact summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)
end EconometricsGuide.HAC
open Finset
namespace EconometricsGuide.HAC

/-- Centering each coordinate at its sample mean changes a lag estimate by
two truncated first moments and the retained fraction times the mean product. -/
theorem centeredScoreLag (T j : ℕ) (u v : ℕ → ℝ) (a c : ℝ) :
    scoreLag T j (fun i => u i - a) (fun i => v i - c) - scoreLag T j u v =
      -c * ((∑ t : Fin (T-j), u (t.val+j))/(T:ℝ)) -
      a * ((∑ t : Fin (T-j), v t.val)/(T:ℝ)) + ((T-j : ℕ):ℝ)/T*a*c := by
  unfold scoreLag
  simp_rw [show ∀ x y : ℝ, (x-a)*(y-c) = x*y-c*x-a*y+a*c by intros; ring]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A scalar Bartlett sum counts each positive lag twice in the two-sided
estimator. The lag-zero score square must be subtracted once. -/
theorem twoSidedBartlett (b : ℕ) (g : ℕ → ℝ) :
    bartlettSum b (fun j => if j = 0 then g 0 else 2*g j) =
      2*bartlettSum b g - g 0 := by
  unfold bartlettSum
  rw [mul_sum]
  simp only [Finset.sum_range_succ', if_pos, Nat.succ_ne_zero, if_false]
  have h (j : ℕ) : weight b (j+1) * (2 * g (j+1)) = 2 * (weight b (j+1) * g (j+1)) := by ring
  simp_rw [h]
  simp [weight]
  ring

end EconometricsGuide.HAC
open Finset MeasureTheory
namespace EconometricsGuide.HAC

/-- A mean-square bound for each of the three normalized sums yields a
uniform mean absolute bound on the effect of scalar demeaning at one lag. -/
theorem centeredLagMomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T j : ℕ) (X : Ω → ℕ → ℝ) (a : Ω → ℝ) (K : ℝ) :
    let p := fun ω => (∑ i : Fin (T-j), X ω (i.val+j))/(T:ℝ)
    let q := fun ω => (∑ i : Fin (T-j), X ω i.val)/(T:ℝ)
    let d := fun ω => scoreLag T j (fun i => X ω i - a ω) (fun i => X ω i - a ω) -
      scoreLag T j (X ω) (X ω)
    MemLp a 2 P → MemLp p 2 P → MemLp q 2 P →
    (∫ ω, a ω ^ 2 ∂P) ≤ K → (∫ ω, p ω ^ 2 ∂P) ≤ K → (∫ ω, q ω ^ 2 ∂P) ≤ K →
    (∫ ω, |d ω| ∂P) ≤ 3*K := by
  intro p q d ha hp hq ma mp mq
  let c := ((T-j:ℕ):ℝ)/T
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le T j) (by positivity)
  have eqn ω : d ω = -(a ω*p ω) - a ω*q ω + c*(a ω*a ω) := by
    dsimp [d,p,q,c]
    rw [centeredScoreLag]
    ring
  have ia := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).1 ha
  have ip := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).1 hp
  have iq := (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).1 hq
  simp_rw [eqn]
  calc
    _ ≤ ∫ ω, 2*a ω^2 + (p ω^2 + q ω^2)/2 ∂P := by
      apply integral_mono (((ha.integrable_mul hp).neg.sub (ha.integrable_mul hq)).add
        ((ha.integrable_mul ha).const_mul c)).abs (((ia.const_mul 2).add ((ip.add iq).div_const 2)))
      intro ω
      change |-(a ω*p ω) - a ω*q ω + c*(a ω*a ω)| ≤ 2*a ω^2 + (p ω^2 + q ω^2)/2
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (a ω+p ω), sq_nonneg (a ω-p ω),
        sq_nonneg (a ω+q ω), sq_nonneg (a ω-q ω), mul_nonneg hc (sq_nonneg (a ω)),
        mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg (a ω))]
    _ ≤ _ := by
      rw [integral_add (f := fun ω => 2*a ω^2) (g := fun ω => (p ω^2+q ω^2)/2) (ia.const_mul 2) ((ip.add iq).div_const 2), integral_const_mul,
        integral_div, integral_add ip iq]
      linarith

end EconometricsGuide.HAC
open Finset MeasureTheory
namespace EconometricsGuide.HAC

/-- A contiguous partial sum uses the full-sample denominator even when
the lag removes observations at either end. -/
theorem stationaryTruncatedMeanSquare {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 2 P) (γ : ℤ → ℝ)
    (summ : Summable fun k => |γ k|)
    (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j:ℤ)-i))
    (T N s : ℕ) (hN : N ≤ T) :
    (∫ ω, ((∑ i : Fin N, X (i.val+s) ω)/(T:ℝ))^2 ∂P) ≤ (∑' k, |γ k|)/T := by
  have nonneg : 0 ≤ ∑' k, |γ k| := tsum_nonneg fun _ => abs_nonneg _
  by_cases zero : N = 0
  · subst N
    simp [div_nonneg nonneg]
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero zero
  have leT : (N:ℝ) ≤ T := by exact_mod_cast hN
  have ht : (0:ℝ) < T := hn.trans_le leT
  have h := stationaryMeanSquare P (fun i => X (i+s)) 0 γ summ
    (fun i j => by simpa using (lp (i+s)).integrable_mul (lp (j+s)))
    (fun i j => by simpa using mom (i+s) (j+s)) N (Nat.pos_of_ne_zero zero)
  simp only [sub_zero, ← Fin.sum_univ_eq_sum_range] at h
  have eqn (ω : Ω) : ((∑ i : Fin N, X (i.val+s) ω)/(T:ℝ))^2 =
      ((N:ℝ)/T)^2 * ((∑ i : Fin N, X (i.val+s) ω)/(N:ℝ))^2 := by
    field_simp; ring
  simp_rw [eqn, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  calc
    _ = ((N:ℝ)/T) * ((∑' k, |γ k|)/T) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (div_nonneg nonneg ht.le) ((div_le_one ht).2 leT)

/-- Demeaning a stationary centered scalar score costs at most three times
the absolute autocovariance sum divided by sample size, uniformly in lag. -/
theorem stationaryCenteringError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 2 P) (γ : ℤ → ℝ)
    (summ : Summable fun k => |γ k|)
    (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j:ℤ)-i))
    (T j : ℕ) :
    let a := fun ω => (∑ i : Fin T, X i ω)/(T:ℝ)
    (∫ ω, |scoreLag T j (fun i => X i ω - a ω) (fun i => X i ω - a ω) -
      scoreLag T j (fun i => X i ω) (fun i => X i ω)| ∂P) ≤ 3*((∑' k, |γ k|)/T) := by
  intro a
  have partialLp (N s : ℕ) : MemLp (fun ω => (∑ i : Fin N, X (i.val+s) ω)/(T:ℝ)) 2 P := by
    simp only [div_eq_mul_inv]
    simpa only [mul_comm] using (memLp_finset_sum (univ : Finset (Fin N)) fun i _ => lp (i.val+s)).const_mul (T:ℝ)⁻¹
  apply centeredLagMomentBound P T j (fun ω i => X i ω) a
  · simpa [a] using partialLp T 0
  · exact partialLp _ _
  · simpa using partialLp (T-j) 0
  · simpa [a] using stationaryTruncatedMeanSquare P X lp γ summ mom T T 0 le_rfl
  · exact stationaryTruncatedMeanSquare P X lp γ summ mom T (T-j) j (Nat.sub_le ..)
  · simpa using stationaryTruncatedMeanSquare P X lp γ summ mom T (T-j) 0 (Nat.sub_le ..)

end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
open MeasureTheory Finset

/-- Total mean absolute centering error for the one-sided Bartlett estimator. -/
theorem bartlettCenteringError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 2 P) (γ : ℤ → ℝ)
    (summ : Summable fun k => |γ k|)
    (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j:ℤ)-i))
    (T b : ℕ) :
    let a := fun ω => (∑ i : Fin T, X i ω)/(T:ℝ)
    let lag := fun (Y : ℕ → Ω → ℝ) ω j => scoreLag T j (fun i => Y i ω) (fun i => Y i ω)
    (∫ ω, |bartlettSum b (lag (fun i ω => X i ω - a ω) ω) -
      bartlettSum b (lag X ω)| ∂P) ≤ ((b:ℝ)+1)* (3*((∑' k, |γ k|)/T)) := by
  intro a lag
  have ha : MemLp a 2 P := by
    simpa [a, div_eq_mul_inv, mul_comm] using
      (memLp_finset_sum (univ : Finset (Fin T)) fun i _ => lp i.val).const_mul (T:ℝ)⁻¹
  have hi (Y : ℕ → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P) (j : ℕ) :
      Integrable (fun ω => lag Y ω j) P :=
    (integrable_finset_sum (univ : Finset (Fin (T-j))) fun i _ =>
      (hY (i.val+j)).integrable_mul (hY i.val)).div_const _
  let d := fun j ω => lag (fun i w => X i w - a w) ω j - lag X ω j
  have hd j : Integrable (d j) P := (hi _ (fun i => (lp i).sub ha) j).sub (hi X lp j)
  let w := fun j ω => weight b j * d j ω
  have hw j : Integrable (w j) P := (hd j).const_mul _
  have eqn ω : bartlettSum b (lag (fun i ω => X i ω - a ω) ω) -
      bartlettSum b (lag X ω) = ∑ j ∈ range (b+1), w j ω := by
    simp [bartlettSum,w,d,mul_sub,sum_sub_distrib]
  simp_rw [eqn]
  calc
    _ ≤ ∫ ω, ∑ j ∈ range (b+1), |w j ω| ∂P := integral_mono
      (integrable_finset_sum _ fun j _ => hw j).abs
      (integrable_finset_sum _ fun j _ => (hw j).abs) (fun _ => abs_sum_le_sum_abs ..)
    _ = _ := integral_finset_sum _ (fun j _ => (hw j).abs)
    _ ≤ ∑ _j ∈ range (b+1), 3*((∑' k, |γ k|)/T) := by
      apply sum_le_sum
      intro j _
      simp only [w, abs_mul, abs_of_nonneg (weight_bounds b j).1, integral_const_mul]
      apply (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _) (weight_bounds b j).2).trans
      exact stationaryCenteringError P X lp γ summ mom T j
    _ = _ := by simp

end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
open MeasureTheory Filter Finset
open scoped Topology

/-- A consistent raw Bartlett sum retains its limit after sample demeaning
when the number of included lags is negligible relative to sample size. -/
theorem demeanedBartlettConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 2 P) (γ : ℤ → ℝ)
    (summ : Summable fun k => |γ k|)
    (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j:ℤ)-i))
    (T b : ℕ → ℕ) (L : ℝ)
    (rate : Tendsto (fun n => ((b n : ℝ)+1)/T n) atTop (𝓝 0)) :
    let a := fun n ω => (∑ i : Fin (T n), X i ω)/(T n:ℝ)
    let H := fun n (Y : ℕ → Ω → ℝ) ω => bartlettSum (b n)
      (fun j => scoreLag (T n) j (fun i => Y i ω) (fun i => Y i ω))
    Tendsto (fun n => ∫ ω, |H n X ω - L| ∂P) atTop (𝓝 0) →
    Tendsto (fun n => ∫ ω, |H n (fun i w => X i w - a n w) ω - L| ∂P) atTop (𝓝 0) := by
  intro a H raw
  have hi n (Y : ℕ → Ω → ℝ) (hy : ∀ i, MemLp (Y i) 2 P) : Integrable (H n Y) P := by
    apply integrable_finset_sum
    intro j _
    apply Integrable.const_mul
    exact (integrable_finset_sum (univ : Finset (Fin (T n-j))) fun i _ =>
      (hy (i.val+j)).integrable_mul (hy i.val)).div_const _
  have bound := (rate.mul_const (3*(∑' k, |γ k|))).add raw
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ (by simpa using bound)
  intro n
  have ha : MemLp (a n) 2 P := by
    simpa [a, div_eq_mul_inv, mul_comm] using
      (memLp_finset_sum (univ : Finset (Fin (T n))) fun i _ => lp i.val).const_mul (T n:ℝ)⁻¹
  let Y := fun i w => X i w - a n w
  have hc := hi n Y (fun i => (lp i).sub ha)
  have hr := hi n X lp
  calc
    _ ≤ ∫ ω, |H n Y ω - H n X ω| + |H n X ω - L| ∂P := integral_mono
      (hc.sub (integrable_const _)).abs ((hc.sub hr).abs.add (hr.sub (integrable_const _)).abs)
      (fun ω => abs_sub_le _ _ _)
    _ = _ := integral_add (f := fun ω => |H n Y ω - H n X ω|) (g := fun ω => |H n X ω - L|)
      (hc.sub hr).abs (hr.sub (integrable_const _)).abs
    _ ≤ _ := by
      apply add_le_add_right
      apply (bartlettCenteringError P X lp γ summ mom (T n) (b n)).trans
      exact le_of_eq (by ring)

end EconometricsGuide.HAC
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace EconometricsGuide.HAC

/-- The lag-zero term estimates the common second moment in mean absolute
error for scores formed from a fixed window of independent innovations. -/
theorem windowZeroLagConsistency {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (T : ℕ → ℕ) (grow : Tendsto T atTop atTop) (C v : ℝ) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t, (∫ ω, (X t ω)^2 ∂P) = v) →
    Tendsto (fun n => ∫ ω, |scoreLag (T n) 0 (fun i => X i ω) (fun i => X i ω) - v| ∂P)
      atTop (𝓝 0) := by
  intro X lp fourth moment
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (((3*(2*m+1):ℕ):ℝ)*C)).comp grow).sqrt
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa [Function.comp_def] using lim)
  filter_upwards [grow.eventually_gt_atTop 0] with n hn
  have h := windowLagEstimationError P e ind me m f mf (T n) 0 hn C v lp fourth
    (by simpa [pow_two] using moment)
  simpa [scoreLag, X, ne_of_gt hn] using h

/-- Combining the positive and negative scalar lag orientations preserves
mean absolute convergence, with the zero-lag term counted once. -/
theorem twoSidedBartlettConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (b : ℕ → ℕ) (g : ℕ → Ω → ℕ → ℝ) (L v : ℝ)
    (hi : ∀ n, Integrable (fun ω => bartlettSum (b n) (g n ω)) P)
    (hz : ∀ n, Integrable (fun ω => g n ω 0) P)
    (one : Tendsto (fun n => ∫ ω, |bartlettSum (b n) (g n ω)-L| ∂P) atTop (𝓝 0))
    (zero : Tendsto (fun n => ∫ ω, |g n ω 0-v| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |bartlettSum (b n) (fun j => if j=0 then g n ω 0 else 2*g n ω j)
      - (2*L-v)| ∂P) atTop (𝓝 0) := by
  simp_rw [twoSidedBartlett]
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa using (one.const_mul (2:ℝ)).add zero)
  intro n
  let x := fun ω => bartlettSum (b n) (g n ω)-L
  let y := fun ω => g n ω 0-v
  have hx : Integrable x P := (hi n).sub (integrable_const _)
  have hy : Integrable y P := (hz n).sub (integrable_const _)
  have eqn ω : 2*bartlettSum (b n) (g n ω)-g n ω 0-(2*L-v) = 2*x ω-y ω := by
    dsimp [x,y]; ring
  simp_rw [eqn]
  calc
    _ ≤ ∫ ω, 2*|x ω|+|y ω| ∂P := by
      apply integral_mono (((hx.const_mul 2).sub hy).abs) ((hx.abs.const_mul 2).add hy.abs)
      intro ω
      simpa [abs_mul] using abs_sub (2*x ω) (y ω)
    _ = _ := by
      rw [integral_add (f := fun ω => 2*|x ω|) (g := fun ω => |y ω|) (hx.abs.const_mul 2) hy.abs,
        integral_const_mul]

end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-- Scalar sample-demeaned two-sided Bartlett HAC consistency for a fixed
innovation window and absolutely summable stationary second moments. -/
theorem windowDemeanedTwoSidedHAC {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (T b : ℕ → ℕ) (valid : ∀ n, b n < T n)
    (grow : Tendsto b atTop atTop)
    (rate : Tendsto (fun n => ((b n : ℝ)+1)/Real.sqrt (T n)) atTop (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C) (γ : ℤ → ℝ) (summ : Summable fun j => |γ j|) :
    let X := fun t ω => f t (fun j => e (t+j.val) ω)
    let Y := fun n ω i => X i ω - (∑ k : Fin (T n), X k ω)/(T n:ℝ)
    let g := fun n ω j => scoreLag (T n) j (Y n ω) (Y n ω)
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ i j, (∫ ω, X i ω*X j ω ∂P) = γ ((j:ℤ)-i)) →
    Tendsto (fun n => ∫ ω, |bartlettSum (b n) (fun j => if j=0 then g n ω 0 else 2*g n ω j)
      - (2*(∑' j : ℕ, γ j)-γ 0)| ∂P) atTop (𝓝 0) := by
  intro X Y g lp fourth mom
  have lp2 i := (lp i).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)
  have Tg := tendsto_atTop_mono (fun n => (valid n).le) grow
  have slow : Tendsto (fun n => ((b n:ℝ)+1)/T n) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ rate
    intro n
    have ht : (1:ℝ) ≤ T n := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt (valid n))
    apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith))
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show (0:ℝ) ≤ T n by positivity)]⟩
  have yl n i : MemLp (fun ω => Y n ω i) 2 P := by
    apply (lp2 i).sub
    simpa [div_eq_mul_inv,mul_comm] using
      (memLp_finset_sum (univ : Finset (Fin (T n))) fun k _ => lp2 k.val).const_mul (T n:ℝ)⁻¹
  have gl n j : Integrable (fun ω => g n ω j) P :=
    (integrable_finset_sum (univ : Finset (Fin (T n-j))) fun k _ =>
      (yl n (k.val+j)).integrable_mul (yl n k.val)).div_const _
  apply twoSidedBartlettConsistency P b g _ _ (fun n =>
    integrable_finset_sum _ fun j _ => (gl n j).const_mul _) (fun n => gl n 0)
  · apply demeanedBartlettConsistency P X lp2 γ summ mom T b _ slow
    have raw := windowBartlettConsistency P e ind me m f mf T b valid grow rate C hC
      (fun j : ℕ => γ j) (summ.comp_injective Nat.cast_injective) lp fourth
      (fun t j => by simpa using mom t (t+j))
    simpa only [scoreLag, mul_comm] using raw
  · have zrate : Tendsto (fun n => (((0:ℕ):ℝ)+1)/T n) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp Tg
    have raw := windowZeroLagConsistency P e ind me m f mf T Tg C (γ 0) lp fourth
      (fun t => by simpa [pow_two] using mom t t)
    have z (h : ℕ → ℝ) : bartlettSum 0 h = h 0 := by simp [bartlettSum,weight]
    have lim := demeanedBartlettConsistency P X lp2 γ summ mom T (fun _ => 0) (γ 0) zrate
    simp only [z] at lim
    exact lim raw

end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
open Finset

/-- Scalar entry of the two-sided HAC matrix. Both lag orientations enter
at positive lags and the contemporaneous cross-product enters once. -/
noncomputable def bartlettEntry (T b : ℕ) (u v : ℕ → ℝ) : ℝ :=
  bartlettSum b (fun j => scoreLag T j u v + scoreLag T j v u) - scoreLag T 0 u v

theorem bartlettEntryDiagonal (T b : ℕ) (u : ℕ → ℝ) :
    bartlettEntry T b u u = bartlettSum b (fun j =>
      if j=0 then scoreLag T 0 u u else 2*scoreLag T j u u) := by
  rw [twoSidedBartlett b (fun j => scoreLag T j u u)]
  simp [bartlettEntry,bartlettSum, ← two_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Polarization recovers a cross entry from the two coordinate diagonals
and their sum's diagonal, for every bandwidth and every pair of score paths. -/
theorem bartlettEntryPolarization (T b : ℕ) (u v : ℕ → ℝ) :
    2 * bartlettEntry T b u v = bartlettEntry T b (u+v) (u+v) -
      bartlettEntry T b u u - bartlettEntry T b v v := by
  have expand j : scoreLag T j (u+v) (u+v) = scoreLag T j u u + scoreLag T j u v +
      scoreLag T j v u + scoreLag T j v v := by
    simp only [scoreLag,Pi.add_apply,add_mul,mul_add,sum_add_distrib,add_div]
    ring
  have symm : scoreLag T 0 u v = scoreLag T 0 v u := by simp [scoreLag,mul_comm]
  unfold bartlettEntry bartlettSum
  simp_rw [expand]
  simp only [mul_add,sum_add_distrib,mul_sub]
  linarith

end EconometricsGuide.HAC
open MeasureTheory
namespace EconometricsGuide.HAC

/-- The polarized population long-run covariance is the contemporaneous
cross moment plus both positive-lag orientations. -/
theorem longRunCrossPolarization (xx yy xy yx : ℕ → ℝ)
    (hx : Summable xx) (hy : Summable yy) (hxy : Summable xy) (hyx : Summable yx)
    (zero : yx 0 = xy 0) :
    let L := fun g : ℕ → ℝ => 2*(∑' j, g j)-g 0
    (L (fun j => xx j + yy j + xy j + yx j) - L xx - L yy)/2 =
      xy 0 + ∑' j : ℕ, (xy (j+1) + yx (j+1)) := by
  dsimp only
  rw [((hx.add hy).add hxy).tsum_add hyx, (hx.add hy).tsum_add hxy, hx.tsum_add hy]
  have h := (hxy.add hyx).tsum_eq_zero_add
  rw [hxy.tsum_add hyx] at h
  simp only [zero]
  simp only [zero] at h
  linarith

/-- Expanding the lag moment of a summed score gives the four directional
moments used in polarization. -/
theorem sumScoreLagMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P)
    (i j : ℕ) :
    (∫ ω, (X i ω + Y i ω)*(X j ω + Y j ω) ∂P) =
      (∫ ω, X i ω*X j ω ∂P) + (∫ ω, Y i ω*Y j ω ∂P) +
      (∫ ω, X i ω*Y j ω ∂P) + ∫ ω, Y i ω*X j ω ∂P := by
  simp_rw [add_mul, mul_add]
  rw [integral_add (f := fun ω => X i ω*X j ω + X i ω*Y j ω) (g := fun ω => Y i ω*X j ω + Y i ω*Y j ω) ((hx i).integrable_mul (hx j) |>.add ((hx i).integrable_mul (hy j)))
    ((hy i).integrable_mul (hx j) |>.add ((hy i).integrable_mul (hy j))),
    integral_add (f := fun ω => X i ω*X j ω) (g := fun ω => X i ω*Y j ω) ((hx i).integrable_mul (hx j)) ((hx i).integrable_mul (hy j)),
    integral_add (f := fun ω => Y i ω*X j ω) (g := fun ω => Y i ω*Y j ω) ((hy i).integrable_mul (hx j)) ((hy i).integrable_mul (hy j))]
  ring

end EconometricsGuide.HAC
open MeasureTheory Filter
open scoped Topology
namespace EconometricsGuide.HAC

/-- Mean absolute consistency of the three projected scalar estimators
implies consistency of the cross entry for its two-sided covariance sum. -/
theorem bartlettCrossConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T b : ℕ → ℕ) (u v : ℕ → Ω → ℕ → ℝ)
    (xx yy xy yx : ℕ → ℝ) (hx : Summable xx) (hy : Summable yy)
    (hxy : Summable xy) (hyx : Summable yx) (zero : yx 0 = xy 0) :
    let D := fun (w : ℕ → Ω → ℕ → ℝ) n ω => bartlettEntry (T n) (b n) (w n ω) (w n ω)
    let good := fun w (g : ℕ → ℝ) =>
      (∀ n, Integrable (D w n) P) ∧ Tendsto (fun n => ∫ ω,
        |D w n ω - (2*(∑' j, g j)-g 0)| ∂P) atTop (𝓝 0)
    good u xx → good v yy → good (u+v) (fun j => xx j + yy j + xy j + yx j) →
    Tendsto (fun n => ∫ ω, |bartlettEntry (T n) (b n) (u n ω) (v n ω) -
      (xy 0 + ∑' j : ℕ, (xy (j+1)+yx (j+1)))| ∂P) atTop (𝓝 0) := by
  intro D good hu hv hs
  let L := fun g : ℕ → ℝ => 2*(∑' j, g j)-g 0
  let e := fun w g n ω => D w n ω - L g
  let s := fun j => xx j + yy j + xy j + yx j
  have pop := longRunCrossPolarization xx yy xy yx hx hy hxy hyx zero
  have err n ω : bartlettEntry (T n) (b n) (u n ω) (v n ω) -
      (xy 0 + ∑' j : ℕ, (xy (j+1)+yx (j+1))) =
      (e (u+v) s n ω - e u xx n ω - e v yy n ω)/2 := by
    rw [← pop]
    dsimp [e,D,L,s]
    linarith [bartlettEntryPolarization (T n) (b n) (u n ω) (v n ω)]
  simp_rw [err]
  have ie w g (h : good w g) n : Integrable (e w g n) P := (h.1 n).sub (integrable_const _)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa using ((hs.2.add hu.2).add hv.2).div_const 2)
  intro n
  let a := e (u+v) s n
  let d := e u xx n
  let c := e v yy n
  have ia := ie _ _ hs n
  have id' := ie _ _ hu n
  have ic := ie _ _ hv n
  calc
    _ ≤ ∫ ω, ((|a ω|+|d ω|)+|c ω|)/2 ∂P := by
      apply integral_mono ((((ia.sub id').sub ic).div_const 2).abs)
        (((ia.abs.add id'.abs).add ic.abs).div_const 2)
      intro ω
      change |(a ω-d ω-c ω)/2| ≤ _
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ = _ := by
      rw [integral_div, integral_add (f := fun ω => |a ω|+|d ω|) (g := fun ω => |c ω|)
        (ia.abs.add id'.abs) ic.abs, integral_add (f := fun ω => |a ω|) (g := fun ω => |d ω|) ia.abs id'.abs]

end EconometricsGuide.HAC
open MeasureTheory
namespace EconometricsGuide.HAC

/-- A common fourth-moment bound for score coordinates yields a uniform
fourth-moment bound for the sum projection, allowing arbitrary dependence. -/
theorem sumScoreFourthMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (hx : MemLp X 4 P) (hy : MemLp Y 4 P) (C D : ℝ)
    (mx : (∫ ω, X ω ^ 4 ∂P) ≤ C) (my : (∫ ω, Y ω ^ 4 ∂P) ≤ D) :
    (∫ ω, (X ω + Y ω)^4 ∂P) ≤ 8*(C+D) := by
  have integ (Z : Ω → ℝ) (hz : MemLp Z 4 P) : Integrable (fun ω => Z ω^4) P := by
    simpa [Real.norm_eq_abs, ← abs_pow, show ∀ x, |Z x ^ 4| = Z x ^ 4 by intro x; apply abs_of_nonneg; positivity] using
      (hz.integrable_norm_pow (p := 4) (by norm_num))
  have point (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
    nlinarith [mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (x+y)),
      mul_nonneg (sq_nonneg (x-y)) (sq_nonneg x), mul_nonneg (sq_nonneg (x-y)) (sq_nonneg y)]
  calc
    _ ≤ ∫ ω, 8*(X ω^4+Y ω^4) ∂P := integral_mono (integ _ (hx.add hy))
      (((integ X hx).add (integ Y hy)).const_mul 8) (fun ω => point _ _)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integ X hx) (integ Y hy)]
      linarith

end EconometricsGuide.HAC
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace EconometricsGuide.HAC

/-- The sum projection of two coordinates sharing the same innovation
window satisfies scalar HAC consistency under their joint lag moments. -/
theorem windowSumProjectionHAC {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f g : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (mg : ∀ t, Measurable (g t))
    (T b : ℕ → ℕ) (valid : ∀ n, b n < T n) (grow : Tendsto b atTop atTop)
    (rate : Tendsto (fun n => ((b n : ℝ)+1)/Real.sqrt (T n)) atTop (𝓝 0))
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (xx yy xy yx : ℤ → ℝ)
    (sx : Summable xx) (sy : Summable yy) (sxy : Summable xy) (syx : Summable yx) :
    let X := fun t ω => f t (fun k => e (t+k.val) ω)
    let Y := fun t ω => g t (fun k => e (t+k.val) ω)
    let U := fun n ω i => X i ω - (∑ k : Fin (T n), X k ω)/(T n:ℝ)
    let V := fun n ω i => Y i ω - (∑ k : Fin (T n), Y k ω)/(T n:ℝ)
    let γ := fun h => xx h + yy h + xy h + yx h
    (∀ i, MemLp (X i) 4 P) → (∀ i, MemLp (Y i) 4 P) →
    (∀ i, (∫ ω, X i ω ^ 4 ∂P) ≤ C) → (∀ i, (∫ ω, Y i ω ^ 4 ∂P) ≤ D) →
    (∀ i j, (∫ ω, X i ω * X j ω ∂P) = xx ((j:ℤ)-i)) →
    (∀ i j, (∫ ω, Y i ω * Y j ω ∂P) = yy ((j:ℤ)-i)) →
    (∀ i j, (∫ ω, X i ω * Y j ω ∂P) = xy ((j:ℤ)-i)) →
    (∀ i j, (∫ ω, Y i ω * X j ω ∂P) = yx ((j:ℤ)-i)) →
    Tendsto (fun n => ∫ ω, |bartlettEntry (T n) (b n) (U n ω + V n ω) (U n ω + V n ω) -
      (2*(∑' j : ℕ, γ j)-γ 0)| ∂P) atTop (𝓝 0) := by
  intro X Y U V γ lx ly fx fy ax ay axy ayx
  have mom i j := sumScoreLagMoment P X Y
    (fun t => (lx t).mono_exponent (by norm_num : (2:ENNReal) ≤ 4))
    (fun t => (ly t).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)) i j
  simp_rw [ax, ay, axy, ayx] at mom
  have lim := windowDemeanedTwoSidedHAC P e ind me m (fun t z => f t z + g t z)
    (fun t => (mf t).add (mg t)) T b valid grow rate (8*(C+D)) (by positivity) γ
    (((sx.add sy).add sxy).add syx).abs (fun t => (lx t).add (ly t))
    (fun t => sumScoreFourthMoment P _ _ (lx t) (ly t) C D (fx t) (fy t)) mom
  have center n ω : U n ω + V n ω = fun i => X i ω + Y i ω -
      (∑ k : Fin (T n), (X k ω + Y k ω))/(T n:ℝ) := by
    funext i
    simp only [U,V,Pi.add_apply,sum_add_distrib,add_div]
    ring
  simp_rw [center, bartlettEntryDiagonal]
  exact lim

/-- Entrywise consistency of the sample-demeaned two-sided Bartlett matrix
for two coordinates of a common finite-window score process. -/
theorem windowCrossEntryHAC {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f g : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (mg : ∀ t, Measurable (g t))
    (T b : ℕ → ℕ) (valid : ∀ n, b n < T n) (grow : Tendsto b atTop atTop)
    (rate : Tendsto (fun n => ((b n : ℝ)+1)/Real.sqrt (T n)) atTop (𝓝 0))
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (xx yy xy yx : ℤ → ℝ)
    (sx : Summable xx) (sy : Summable yy) (sxy : Summable xy) (syx : Summable yx) :
    let X := fun t ω => f t (fun k => e (t+k.val) ω)
    let Y := fun t ω => g t (fun k => e (t+k.val) ω)
    let U := fun n ω i => X i ω - (∑ k : Fin (T n), X k ω)/(T n:ℝ)
    let V := fun n ω i => Y i ω - (∑ k : Fin (T n), Y k ω)/(T n:ℝ)
    (∀ i, MemLp (X i) 4 P) → (∀ i, MemLp (Y i) 4 P) →
    (∀ i, (∫ ω, X i ω ^ 4 ∂P) ≤ C) → (∀ i, (∫ ω, Y i ω ^ 4 ∂P) ≤ D) →
    (∀ i j, (∫ ω, X i ω * X j ω ∂P) = xx ((j:ℤ)-i)) →
    (∀ i j, (∫ ω, Y i ω * Y j ω ∂P) = yy ((j:ℤ)-i)) →
    (∀ i j, (∫ ω, X i ω * Y j ω ∂P) = xy ((j:ℤ)-i)) →
    (∀ i j, (∫ ω, Y i ω * X j ω ∂P) = yx ((j:ℤ)-i)) →
    Tendsto (fun n => ∫ ω, |bartlettEntry (T n) (b n) (U n ω) (V n ω) -
      (xy 0 + ∑' j : ℕ, (xy ((j+1:ℕ):ℤ) + yx ((j+1:ℕ):ℤ)))| ∂P) atTop (𝓝 0) := by
  intro X Y U V lx ly fx fy ax ay axy ayx
  have centerLp (Z : ℕ → Ω → ℝ) (lz : ∀ i, MemLp (Z i) 4 P) (n i : ℕ) :
      MemLp (fun ω => Z i ω - (∑ k : Fin (T n), Z k ω)/(T n:ℝ)) 2 P := by
    have l t := (lz t).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)
    apply (l i).sub
    simpa [div_eq_mul_inv,mul_comm] using
      (memLp_finset_sum (univ : Finset (Fin (T n))) fun k _ => l k.val).const_mul (T n:ℝ)⁻¹
  have diag (W : ℕ → Ω → ℕ → ℝ) (lw : ∀ n i, MemLp (fun ω => W n ω i) 2 P) n :
      Integrable (fun ω => bartlettEntry (T n) (b n) (W n ω) (W n ω)) P := by
    have lag j : Integrable (fun ω => scoreLag (T n) j (W n ω) (W n ω)) P :=
      (integrable_finset_sum (univ : Finset (Fin (T n-j))) fun k _ =>
        (lw n (k.val+j)).integrable_mul (lw n k.val)).div_const _
    apply Integrable.sub _ (lag 0)
    apply integrable_finset_sum
    intro j _
    exact ((lag j).add (lag j)).const_mul _
  have hz := axy 0 0
  have hz' := ayx 0 0
  simp only [Nat.cast_zero,sub_zero] at hz hz'
  have eq0 : yx 0 = xy 0 := by rw [← hz, ← hz']; simp_rw [mul_comm (X 0 _) (Y 0 _)]
  apply bartlettCrossConsistency P T b U V _ _ _ _
    (sx.comp_injective Nat.cast_injective) (sy.comp_injective Nat.cast_injective)
    (sxy.comp_injective Nat.cast_injective) (syx.comp_injective Nat.cast_injective) eq0
  · refine ⟨diag U (centerLp X lx), ?_⟩
    simp_rw [bartlettEntryDiagonal]
    exact windowDemeanedTwoSidedHAC P e ind me m f mf T b valid grow rate C hC xx sx.abs lx fx ax
  · refine ⟨diag V (centerLp Y ly), ?_⟩
    simp_rw [bartlettEntryDiagonal]
    exact windowDemeanedTwoSidedHAC P e ind me m g mg T b valid grow rate D hD yy sy.abs ly fy ay
  · exact ⟨diag _ (fun n i => (centerLp X lx n i).add (centerLp Y ly n i)),
      windowSumProjectionHAC P e ind me m f g mf mg T b valid grow rate C D hC hD xx yy xy yx
        sx sy sxy syx lx ly fx fy ax ay axy ayx⟩

end EconometricsGuide.HAC

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology
namespace EconometricsGuide.HAC
/-- Equation 45 at a fixed lag, for centered finite-window scores before
sample demeaning. The denominator includes the dates lost to the lag. -/
theorem fixedCrossLagWindowConsistency {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f g : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (mg : ∀ t, Measurable (g t)) (j : ℕ) (C γ : ℝ) :
    let X := fun t ω => f t (fun k => e (t+k.val) ω)
    let Y := fun t ω => g t (fun k => e (t+k.val) ω)
    (∀ t, MemLp (Y t) 4 P) → (∀ t, (∫ ω, (Y t ω)^4 ∂P) ≤ C) →
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t, (∫ ω, X t ω*Y (t+j) ω ∂P) = γ) →
    Tendsto (fun n : ℕ => ∫ ω, |scoreLag (n+j) j (fun i => Y i ω) (fun i => X i ω)-γ| ∂P)
      atTop (𝓝 0) := by
  intro X Y ly fy lp fourth moment
  have a := (tendsto_const_div_atTop_nhds_zero_nat (((3*(2*m+1):ℕ):ℝ)*C)).sqrt
  have b := (tendsto_const_div_atTop_nhds_zero_nat (j:ℝ)).mul_const |γ|
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (by simpa only [Real.sqrt_zero,zero_mul,add_zero] using a.add b)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have h := windowCrossLagEstimationError P e ind me m f g mf mg n j hn C γ ly fy lp fourth moment
  have eqn ω : scoreLag (n+j) j (fun i => Y i ω) (fun i => X i ω) =
      (∑ i : Fin n, X i ω*Y (i.val+j) ω)/((n:ℝ)+j) := by
    unfold scoreLag
    rw [Fin.sum_univ_eq_sum_range (fun i => Y (i+j) ω*X i ω),
      Fin.sum_univ_eq_sum_range (fun i => X i ω*Y (i+j) ω)]
    simp [mul_comm]
  simp_rw [eqn]
  apply h.trans (add_le_add _ _)
  · exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (div_le_one_of_le₀ (by linarith) (by positivity))
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg j) np (by linarith)) (abs_nonneg _)

theorem fixedLagWindowConsistency {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (j : ℕ) (C γ : ℝ) :
    let X := fun t ω => f t (fun k => e (t+k.val) ω)
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t, (∫ ω, X t ω*X (t+j) ω ∂P) = γ) →
    Tendsto (fun n : ℕ => ∫ ω, |scoreLag (n+j) j (fun i => X i ω) (fun i => X i ω)-γ| ∂P)
      atTop (𝓝 0) := by
  exact fun lp fourth => fixedCrossLagWindowConsistency P e ind me m f f mf mf j C γ lp fourth lp fourth

end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
/-- Sample demeaning preserves fixed-lag mean-absolute consistency under
summable stationary second moments. -/
theorem fixedLagDemeaningConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 2 P) (γ : ℤ → ℝ)
    (summ : Summable fun k => |γ k|)
    (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j:ℤ)-i))
    (j : ℕ) (T : ℕ → ℕ) (rate : Tendsto (fun n => 1/(T n:ℝ)) atTop (𝓝 0)) :
    let a := fun n ω => (∑ i : Fin (T n), X i ω)/(T n:ℝ)
    let H := fun n (Y : ℕ → Ω → ℝ) ω => scoreLag (T n) j (fun i => Y i ω) (fun i => Y i ω)
    Tendsto (fun n => ∫ ω, |H n X ω - γ j| ∂P) atTop (𝓝 0) →
    Tendsto (fun n => ∫ ω, |H n (fun i w => X i w - a n w) ω - γ j| ∂P) atTop (𝓝 0) := by
  intro a H raw
  have hi n (Y : ℕ → Ω → ℝ) (hy : ∀ i, MemLp (Y i) 2 P) : Integrable (H n Y) P :=
    (integrable_finset_sum (univ : Finset (Fin (T n-j))) fun i _ =>
      (hy (i.val+j)).integrable_mul (hy i.val)).div_const _
  have bound := (rate.mul_const (3*(∑' k, |γ k|))).add raw
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ (by simpa using bound)
  intro n
  have ha : MemLp (a n) 2 P := by
    simpa [a, div_eq_mul_inv, mul_comm] using
      (memLp_finset_sum (univ : Finset (Fin (T n))) fun i _ => lp i.val).const_mul (T n:ℝ)⁻¹
  let Y := fun i w => X i w - a n w
  have hc := hi n Y (fun i => (lp i).sub ha)
  have hr := hi n X lp
  calc
    _ ≤ ∫ ω, |H n Y ω - H n X ω| + |H n X ω - γ j| ∂P := integral_mono
      (hc.sub (integrable_const _)).abs ((hc.sub hr).abs.add (hr.sub (integrable_const _)).abs)
      (fun ω => abs_sub_le _ _ _)
    _ = _ := integral_add (f := fun ω => |H n Y ω - H n X ω|) (g := fun ω => |H n X ω - γ j|)
      (hc.sub hr).abs (hr.sub (integrable_const _)).abs
    _ ≤ _ := by
      apply add_le_add_right
      apply (stationaryCenteringError P X lp γ summ mom (T n) j).trans
      exact le_of_eq (by ring)
end EconometricsGuide.HAC
open Finset MeasureTheory
namespace EconometricsGuide.HAC
/-- Equation 45, off-diagonal entry. If both sample means and both
truncated means have second moment at most K, demeaning costs at most 3K. -/
theorem crossLagCenteringBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T j : ℕ) (X Y : Ω → ℕ → ℝ) (a b : Ω → ℝ) (K : ℝ) :
    let p := fun ω => (∑ i : Fin (T-j), X ω (i.val+j))/(T:ℝ)
    let q := fun ω => (∑ i : Fin (T-j), Y ω i.val)/(T:ℝ)
    let d := fun ω => scoreLag T j (fun i => X ω i-a ω) (fun i => Y ω i-b ω) -
      scoreLag T j (X ω) (Y ω)
    MemLp a 2 P → MemLp b 2 P → MemLp p 2 P → MemLp q 2 P →
    (∫ ω, a ω^2 ∂P) ≤ K → (∫ ω, b ω^2 ∂P) ≤ K →
    (∫ ω, p ω^2 ∂P) ≤ K → (∫ ω, q ω^2 ∂P) ≤ K →
    (∫ ω, |d ω| ∂P) ≤ 3*K := by
  intro p q d ha hb hp hq ma mb mp mq
  let c := ((T-j:ℕ):ℝ)/T
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le T j) (by positivity)
  have prod (u v : Ω → ℝ) (hu : MemLp u 2 P) (hv : MemLp v 2 P)
      (mu : (∫ ω, u ω^2 ∂P) ≤ K) (mv : (∫ ω, v ω^2 ∂P) ≤ K) :
      (∫ ω, |u ω*v ω| ∂P) ≤ K := by
    have iu := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
    have iv := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).1 hv
    calc
      _ ≤ ∫ ω, (u ω^2+v ω^2)/2 ∂P := integral_mono (hu.integrable_mul hv).abs
        ((iu.add iv).div_const 2) (fun ω => abs_le.mpr (by
          change -((u ω^2 + v ω^2)/2) ≤ u ω*v ω ∧ u ω*v ω ≤ (u ω^2 + v ω^2)/2
          constructor <;>
            nlinarith [sq_nonneg (u ω + v ω), sq_nonneg (u ω - v ω)]))
      _ ≤ K := by rw [integral_div, integral_add iu iv]; linarith
  have eqn ω : d ω = -(b ω*p ω) - a ω*q ω + c*(a ω*b ω) := by
    dsimp [d,p,q,c]; rw [centeredScoreLag]; ring
  have i₁ := hb.integrable_mul hp
  have i₂ := ha.integrable_mul hq
  have i₃ := ha.integrable_mul hb
  simp_rw [eqn]
  calc
    _ ≤ ∫ ω, |b ω*p ω| + |a ω*q ω| + |a ω*b ω| ∂P := by
      apply integral_mono ((i₁.neg.sub i₂).add (i₃.const_mul c)).abs ((i₁.abs.add i₂.abs).add i₃.abs)
      intro ω
      apply (abs_add_le ..).trans
      apply add_le_add
      · simpa using abs_sub (-(b ω*p ω)) (a ω*q ω)
      · rw [abs_mul,abs_of_nonneg hc]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
    _ ≤ _ := by
      rw [integral_add (f := fun ω => |b ω*p ω| + |a ω*q ω|) (g := fun ω => |a ω*b ω|) (i₁.abs.add i₂.abs) i₃.abs, integral_add (f := fun ω => |b ω*p ω|) (g := fun ω => |a ω*q ω|) i₁.abs i₂.abs]
      linarith [prod b p hb hp mb mp, prod a q ha hq ma mq, prod a b ha hb ma mb]
end EconometricsGuide.HAC

open Filter MeasureTheory Finset
open scoped Topology
namespace EconometricsGuide.HAC
/-- Sample demeaning preserves the fixed-lag cross moment limit under summable marginal second moments. -/
theorem fixedCrossLagDemeaningConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X W : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 2 P) (γ : ℤ → ℝ)
    (summ : Summable fun k => |γ k|)
    (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j:ℤ)-i))
    (lw : ∀ i, MemLp (W i) 2 P) (δ : ℤ → ℝ) (sd : Summable fun k => |δ k|)
    (mw : ∀ i j, (∫ ω, W i ω * W j ω ∂P) = δ ((j:ℤ)-i))
    (L : ℝ) (j : ℕ) (T : ℕ → ℕ) (rate : Tendsto (fun n => 1/(T n:ℝ)) atTop (𝓝 0)) :
    let a := fun n ω => (∑ i : Fin (T n), X i ω)/(T n:ℝ)
    let b := fun n ω => (∑ i : Fin (T n), W i ω)/(T n:ℝ)
    let H := fun n (Y Z : ℕ → Ω → ℝ) ω => scoreLag (T n) j (fun i => Y i ω) (fun i => Z i ω)
    Tendsto (fun n => ∫ ω, |H n X W ω - L| ∂P) atTop (𝓝 0) →
    Tendsto (fun n => ∫ ω, |H n (fun i w => X i w - a n w) (fun i w => W i w - b n w) ω - L| ∂P) atTop (𝓝 0) := by
  intro a b H raw
  have hi n (Y Z : ℕ → Ω → ℝ) (hy : ∀ i, MemLp (Y i) 2 P) (hz : ∀ i, MemLp (Z i) 2 P) : Integrable (H n Y Z) P :=
    (integrable_finset_sum (univ : Finset (Fin (T n-j))) fun i _ =>
      (hy (i.val+j)).integrable_mul (hz i.val)).div_const _
  have bound := (rate.mul_const (3*((∑' k, |γ k|)+(∑' k, |δ k|)))).add raw
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ (by simpa using bound)
  intro n
  have ha : MemLp (a n) 2 P := by
    simpa [a, div_eq_mul_inv, mul_comm] using
      (memLp_finset_sum (univ : Finset (Fin (T n))) fun i _ => lp i.val).const_mul (T n:ℝ)⁻¹
  have partialLp (U : ℕ → Ω → ℝ) (lu : ∀ i, MemLp (U i) 2 P) (N shift : ℕ) :
      MemLp (fun ω => (∑ i : Fin N, U (i.val+shift) ω)/(T n:ℝ)) 2 P := by
    simpa [div_eq_mul_inv,mul_comm] using
      (memLp_finset_sum (univ : Finset (Fin N)) fun i _ => lu (i.val+shift)).const_mul (T n:ℝ)⁻¹
  have hb : MemLp (b n) 2 P := by simpa [b] using partialLp W lw (T n) 0
  let K := ((∑' k, |γ k|)+(∑' k, |δ k|))/(T n:ℝ)
  have bx : (∑' k, |γ k|)/(T n:ℝ) ≤ K := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => abs_nonneg _)
  have bw : (∑' k, |δ k|)/(T n:ℝ) ≤ K := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_left (tsum_nonneg fun _ => abs_nonneg _)
  let Y := fun i w => X i w - a n w
  let Z := fun i w => W i w - b n w
  have hc := hi n Y Z (fun i => (lp i).sub ha) (fun i => (lw i).sub hb)
  have hr := hi n X W lp lw
  calc
    _ ≤ ∫ ω, |H n Y Z ω - H n X W ω| + |H n X W ω - L| ∂P := integral_mono
      (hc.sub (integrable_const _)).abs ((hc.sub hr).abs.add (hr.sub (integrable_const _)).abs)
      (fun ω => abs_sub_le _ _ _)
    _ = _ := integral_add (f := fun ω => |H n Y Z ω - H n X W ω|) (g := fun ω => |H n X W ω - L|)
      (hc.sub hr).abs (hr.sub (integrable_const _)).abs
    _ ≤ _ := by
      apply add_le_add_right
      apply (crossLagCenteringBound P (T n) j (fun ω i => X i ω) (fun ω i => W i ω)
        (a n) (b n) K ha hb (partialLp X lp _ j) (by simpa using partialLp W lw (T n-j) 0)
        (by simpa [a] using (stationaryTruncatedMeanSquare P X lp γ summ mom (T n) (T n) 0 le_rfl).trans bx)
        (by simpa [b] using (stationaryTruncatedMeanSquare P W lw δ sd mw (T n) (T n) 0 le_rfl).trans bw)
        ((stationaryTruncatedMeanSquare P X lp γ summ mom (T n) (T n-j) j (Nat.sub_le ..)).trans bx)
        (by simpa using (stationaryTruncatedMeanSquare P W lw δ sd mw (T n) (T n-j) 0 (Nat.sub_le ..)).trans bw)).trans
      exact le_of_eq (by dsimp [K]; ring)
/-- Equation 45 entrywise for two finite-window score coordinates with a
constant lag cross moment and summable stationary marginal second moments. -/
theorem demeanedFixedCrossLagWindowConsistency {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → A) (ind : iIndepFun e P)
    (me : ∀ t, Measurable (e t)) (m : ℕ) (f g : ℕ → (Fin (m+1) → A) → ℝ)
    (mf : ∀ t, Measurable (f t)) (mg : ∀ t, Measurable (g t)) (j : ℕ) (C γ : ℝ) (xx yy : ℤ → ℝ)
    (sx : Summable fun k => |xx k|) (sy : Summable fun k => |yy k|) :
    let X := fun t ω => f t (fun k => e (t+k.val) ω)
    let Y := fun t ω => g t (fun k => e (t+k.val) ω)
    (∀ t, MemLp (Y t) 4 P) → (∀ t, (∫ ω, (Y t ω)^4 ∂P) ≤ C) →
    (∀ t, MemLp (X t) 4 P) → (∀ t, (∫ ω, (X t ω)^4 ∂P) ≤ C) →
    (∀ t, (∫ ω, X t ω*Y (t+j) ω ∂P) = γ) →
    (∀ i l, (∫ ω, X i ω * X l ω ∂P) = xx ((l:ℤ)-i)) →
    (∀ i l, (∫ ω, Y i ω * Y l ω ∂P) = yy ((l:ℤ)-i)) →
    Tendsto (fun n : ℕ => ∫ ω, |scoreLag (n+j) j (fun i => Y i ω - (∑ k : Fin (n+j), Y k ω)/(n+j:ℕ))
      (fun i => X i ω - (∑ k : Fin (n+j), X k ω)/(n+j:ℕ))-γ| ∂P)
      atTop (𝓝 0) := by
  intro X Y ly fy lx fx moment mx my
  apply fixedCrossLagDemeaningConsistency P Y X
    (fun i => (ly i).mono_exponent (by norm_num)) yy sy my
    (fun i => (lx i).mono_exponent (by norm_num)) xx sx mx γ j (fun n => n+j)
  · exact (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat j)
  · exact fixedCrossLagWindowConsistency P e ind me m f g mf mg j C γ ly fy lx fx moment
end EconometricsGuide.HAC

namespace EconometricsGuide.HAC
open MeasureTheory
/-- For vector martingale-difference scores, each cross-time cross moment
vanishes. Contemporaneous cross-coordinate dependence is unrestricted.
The finite-sample covariance of the cumulative score therefore adds only
the contemporaneous entries, even when they vary by date. -/
theorem martingaleScoreSecondMoment {Ω K : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (past : ℕ → MeasurableSpace Ω)
    (sub : ∀ t, past t ≤ m₀) (X : ℕ → K → Ω → ℝ)
    (lp : ∀ t k, MemLp (X t k) 2 P)
    (adapt : ∀ i t k, i < t → StronglyMeasurable[past t] (X i k))
    (center : ∀ t k, P[X t k|past t] =ᵐ[P] 0) (a b : K) (n : ℕ) :
    (∫ ω, (∑ i ∈ range n, X i a ω)*(∑ j ∈ range n, X j b ω) ∂P) =
      ∑ i ∈ range n, ∫ ω, X i a ω*X i b ω ∂P := by
  classical
  have older i j k l (h : i < j) : (∫ ω, X i k ω*X j l ω ∂P) = 0 :=
    Population.weightedError (m₀ := m₀) (sub j) (adapt i j k h)
      ((lp j l).integrable one_le_two) ((lp i k).integrable_mul (lp j l)) (center j l)
  have off i j (h : j ≠ i) : (∫ ω, X i a ω*X j b ω ∂P) = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · simpa only [mul_comm] using older j i b a h
    · exact older i j a b h
  have prodInt i j : Integrable (fun ω => X i a ω*X j b ω) P := (lp i a).integrable_mul (lp j b)
  simp_rw [sum_mul,mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum (range n) fun j _ => prodInt i j)]
  apply sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _ => prodInt i j)]
  exact sum_eq_single_of_mem i hi (fun j _ h => off i j h)
end EconometricsGuide.HAC
