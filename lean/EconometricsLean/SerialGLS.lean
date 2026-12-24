import Mathlib
import EconometricsLean.PWWeights
import EconometricsLean.Covariance

namespace EconometricsGuide.SerialGLS

/-- The first observation is numbered zero. Later rows use quasi-differences. -/
noncomputable def praisWinsten (ρ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (1-ρ^2) * x 0
  | t+1 => x (t+1) - ρ*x t

/-- Stationary error covariance, with innovation variance v. -/
noncomputable def arCov (ρ v : ℝ) (i j : ℕ) : ℝ :=
  (v/(1-ρ^2))*ρ^(Nat.dist i j)

private theorem past (ρ v : ℝ) (i j : ℕ) (h : j ≤ i) :
    arCov ρ v (i+1) j - ρ*arCov ρ v i j = 0 := by
  have step : Nat.dist (i+1) j = Nat.dist i j + 1 := by unfold Nat.dist; omega
  unfold arCov
  rw [step, pow_succ]
  ring

private theorem cross_symm (ρ v : ℝ) (i j : ℕ) : arCov ρ v i j = arCov ρ v j i := by
  simp [arCov, Nat.dist_comm]

/-- Applying the Prais–Winsten transformation in both covariance indices
gives innovation variance on every diagonal entry and zero elsewhere. -/
theorem whitenAR (ρ v : ℝ) (hρ : |ρ| < 1) (i j : ℕ) :
    praisWinsten ρ (fun s => praisWinsten ρ (arCov ρ v s) j) i =
      if i = j then v else 0 := by
  have hz := abs_lt.mp hρ
  have pos : 0 < 1-ρ^2 := by nlinarith [mul_pos (by linarith : 0 < 1-ρ) (by linarith : 0 < 1+ρ)]
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp [praisWinsten, arCov, ← mul_assoc, ← sq, Real.sq_sqrt pos.le, pos.ne']
      <;> field_simp
    | succ j =>
      simp only [praisWinsten, Nat.zero_ne_add_one, if_false]
      rw [cross_symm ρ v 0 (j+1), cross_symm ρ v 0 j, past ρ v j 0 (Nat.zero_le _), mul_zero]
  | succ i =>
    cases j with
    | zero =>
      simp only [praisWinsten, Nat.succ_ne_zero, if_false]
      linear_combination Real.sqrt (1-ρ^2) * past ρ v i 0 (Nat.zero_le _)
    | succ j =>
      simp only [praisWinsten, Nat.succ.injEq]
      rcases lt_trichotomy i j with h | h | h
      · rw [if_neg h.ne]
        simp_rw [cross_symm ρ v (i+1) (j+1), cross_symm ρ v (i+1) j,
          cross_symm ρ v i (j+1), cross_symm ρ v i j]
        rw [past ρ v j (i+1) (by omega), past ρ v j i h.le]; ring
      · subst j
        simp [arCov, Nat.dist, Nat.sub_eq_zero_of_le, pos.ne']
        <;> field_simp <;> ring
      · rw [if_neg h.ne']
        linear_combination past ρ v i (j+1) (by omega) - ρ * past ρ v i j h.le

/-- Relative to Cochrane–Orcutt, Prais–Winsten adds exactly the initial
squared residual times 1-ρ² to the least-squares objective. -/
theorem firstRowSSR (ρ : ℝ) (hρ : 0 ≤ 1-ρ^2) (u : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ Finset.range (n+1), (praisWinsten ρ u t)^2) =
      (1-ρ^2)*(u 0)^2 + ∑ t ∈ Finset.range n, (u (t+1)-ρ*u t)^2 := by
  rw [Finset.sum_range_succ']
  simp [praisWinsten, mul_pow, Real.sq_sqrt hρ, add_comm]

open Filter MeasureTheory RealInnerProductSpace
open scoped Topology

/-- Perturbing both residual columns perturbs the sample cross moment by
two linear terms and a quadratic term. -/
private theorem crossError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b da db : E) :
    |⟪a+da,b+db⟫ - ⟪a,b⟫| ≤ ‖a‖*‖db‖ + ‖da‖*‖b‖ + ‖da‖*‖db‖ := by
  have eqn : ⟪a+da,b+db⟫ - ⟪a,b⟫ = (⟪a,db⟫ + ⟪da,b⟫) + ⟪da,db⟫ := by
    simp only [inner_add_left,inner_add_right]; ring
  rw [eqn]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..))) (abs_real_inner_le_norm ..))

/-- No-intercept residual autoregression. The lagged and current columns
are divided by sqrt(sample size), so their squared norms are empirical
second moments. Vanishing RMS prediction error in both columns suffices;
individual disturbances need not be uniformly bounded. -/
theorem residualARSlope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (lag cur dl dc : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (ρ v : ℝ) (hv : 0 < v)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => ‖lag n ω‖^2) atTop (𝓝 v))
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => ‖cur n ω‖^2) atTop (𝓝 v))
    (hcross : ∀ᵐ ω ∂P, Tendsto (fun n => ⟪lag n ω,cur n ω⟫) atTop (𝓝 (ρ*v)))
    (small : TendstoInMeasure P (fun n ω => ‖dl n ω‖ + ‖dc n ω‖) atTop (fun _ => 0))
    (meas : ∀ n, AEStronglyMeasurable (fun ω =>
      ⟪lag n ω + dl n ω, cur n ω + dc n ω⟫ / ‖lag n ω + dl n ω‖^2) P) :
    TendstoInMeasure P (fun n ω => ⟪lag n ω + dl n ω, cur n ω + dc n ω⟫ /
      ‖lag n ω + dl n ω‖^2) atTop (fun _ => ρ) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro ns hs
  obtain ⟨ms,hms,he⟩ := (small.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hl,hc,hcross,he] with ω L C X H
  let N := ns ∘ ms
  have hn := (hs.comp hms).tendsto_atTop
  have dL : Tendsto (fun i => ‖dl (N i) ω‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_right (norm_nonneg _)) H
  have dC : Tendsto (fun i => ‖dc (N i) ω‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_left (norm_nonneg _)) H
  have l : Tendsto (fun i => ‖lag (N i) ω‖) atTop (𝓝 (Real.sqrt v)) := by
    simpa [N,Function.comp_def] using (Real.continuous_sqrt.tendsto v).comp (L.comp hn)
  have c : Tendsto (fun i => ‖cur (N i) ω‖) atTop (𝓝 (Real.sqrt v)) := by
    simpa [N,Function.comp_def] using (Real.continuous_sqrt.tendsto v).comp (C.comp hn)
  have num : Tendsto (fun i => ⟪lag (N i) ω + dl (N i) ω, cur (N i) ω + dc (N i) ω⟫ - ⟪lag (N i) ω,cur (N i) ω⟫) atTop (𝓝 0) := squeeze_zero_norm' (Eventually.of_forall fun i =>
    crossError (lag (N i) ω) (cur (N i) ω) (dl (N i) ω) (dc (N i) ω))
    (by simpa using ((l.mul dC).add (dL.mul c)).add (dL.mul dC))
  have den : Tendsto (fun i => ⟪lag (N i) ω + dl (N i) ω, lag (N i) ω + dl (N i) ω⟫ - ⟪lag (N i) ω,lag (N i) ω⟫) atTop (𝓝 0) := squeeze_zero_norm' (Eventually.of_forall fun i =>
    crossError (lag (N i) ω) (lag (N i) ω) (dl (N i) ω) (dl (N i) ω))
    (by simpa using ((l.mul dL).add (dL.mul l)).add (dL.mul dL))
  simp only [real_inner_self_eq_norm_sq] at den
  have num' := num.add (X.comp hn)
  have den' := den.add (L.comp hn)
  simpa [N,Function.comp_def,hv.ne'] using num'.div den' (by simpa using hv.ne')

/-- The normalized AR score and its innovation sum have the same pathwise
limit behavior for bounded loadings, even for a nonstationary initial value. -/
theorem innovationScoreApproximation (ρ A : ℝ) (stable : |ρ| < 1) (pos : 0 ≤ A)
    (u ε : ℕ → ℝ) (a w : ℕ → ℕ → ℝ) (ar : ∀ t, u (t+1) = ρ*u t + ε t)
    (bounded : ∀ n t, t < n → |a n t| ≤ A) (terminal : ∀ n, w n n = 0)
    (weights : ∀ n t, t < n → w n t = a n t + ρ*w n (t+1)) :
    Tendsto (fun n : ℕ => ((∑ t ∈ Finset.range n, a n t*u t) -
      ∑ t ∈ Finset.range n, w n (t+1)*ε t)/Real.sqrt n) atTop (nhds 0) := by
  have shrink : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((show Tendsto Real.sqrt atTop atTop by rw [Filter.tendsto_atTop]; intro b; filter_upwards [eventually_ge_atTop (b^2)] with x hx; exact Real.le_sqrt_of_sq_le hx).comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm _ (by simpa using shrink.const_mul ((A/(1 - |ρ|)) * |u 0|))
  intro n
  rw [weightedARScore n ρ u ε (a n) (w n) ar (terminal n) (weights n),
    add_sub_cancel_right, div_eq_mul_inv, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  gcongr
  exact backwardWeightBound n ρ A stable pos _ _ (bounded n) (terminal n) (weights n) 0 (Nat.zero_le _)

/-- Cross-moment of two normalized innovation scores. A row of W contains
the innovation weights for one score component. Off-diagonal innovation
cross-moments vanish and their common variance is v. -/
theorem innovationScoreCovariance {Ω k : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (W : Matrix k (Fin n) ℝ) (ε : Fin n → Ω → ℝ) (v : ℝ)
    (hi : ∀ i j, Integrable (fun ω => ε i ω * ε j ω) P)
    (white : ∀ i j, (∫ ω, ε i ω * ε j ω ∂P) = (v • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    (a b : k) :
    (∫ ω, ((W.mulVec (fun i => ε i ω)) a / Real.sqrt n) *
      ((W.mulVec (fun i => ε i ω)) b / Real.sqrt n) ∂P) =
      v * ((W * W.transpose) a b / n) := by
  simp_rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), integral_div]
  rw [Covariance.sandwichEntry W ε hi a b,
    show (Matrix.of fun i j => ∫ ω, ε i ω * ε j ω ∂P) = v • (1 : Matrix (Fin n) (Fin n) ℝ)
      from Matrix.ext white, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp [div_eq_mul_inv, mul_assoc]

/-- A deterministic normalized Gram limit therefore identifies each entry
of the limiting score covariance, allowing different score loadings. -/
theorem innovationCovarianceLimit {Ω k : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : (n : ℕ) → Matrix k (Fin n) ℝ) (ε : ℕ → Ω → ℝ) (v : ℝ)
    (hi : ∀ i j, Integrable (fun ω => ε i ω * ε j ω) P)
    (white : ∀ i j, (∫ ω, ε i ω * ε j ω ∂P) = if i = j then v else 0)
    (a b : k) (S : ℝ) (gram : Tendsto (fun n => (W n * (W n).transpose) a b / n)
      atTop (nhds S)) :
    Tendsto (fun n => ∫ ω, (((W n).mulVec (fun i => ε i.val ω)) a / Real.sqrt n) *
      (((W n).mulVec (fun i => ε i.val ω)) b / Real.sqrt n) ∂P) atTop (nhds (v*S)) := by
  apply (gram.const_mul v).congr
  intro n
  symm
  apply innovationScoreCovariance P _ _ _ (fun i j => hi i.val j.val)
  intro i j
  rw [white]
  by_cases h : i = j
  · subst j; simp
  · simp [Matrix.one_apply, h, show i.val ≠ j.val from fun e => h (Fin.ext e)]

/-- With n transitions starting at t, this is the coefficient on the
initial disturbance in the quasi-differenced score (excluding the first row).
ρ generates disturbances and r transforms the fitted regression. -/
noncomputable def lagScoreWeight (ρ r : ℝ) (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, t => (ρ-r)*(x (t+1)-r*x t) + ρ*lagScoreWeight ρ r x n (t+1)

/-- The coefficient on each innovation equals its contemporaneous regressor
plus its effect on later transformed disturbances. -/
theorem transformedTransitionScore (ρ r : ℝ) (x u ε : ℕ → ℝ)
    (ar : ∀ t, u (t+1) = ρ*u t + ε t) (n t : ℕ) :
    ∑ j ∈ Finset.range n, (x (t+j+1)-r*x (t+j))*(u (t+j+1)-r*u (t+j)) =
      lagScoreWeight ρ r x n t * u t + ∑ j ∈ Finset.range n,
        (x (t+j+1)-r*x (t+j) + lagScoreWeight ρ r x (n-1-j) (t+j+1))*ε (t+j) := by
  induction n generalizing t with
  | zero => simp [lagScoreWeight]
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun j =>
      (x (t+j+1)-r*x (t+j) + lagScoreWeight ρ r x (n+1-1-j) (t+j+1))*ε (t+j))]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
    have shift (j : ℕ) : t+(j+1) = t+1+j := by omega
    have tail (j : ℕ) : n-(j+1) = n-1-j := by omega
    have lhs := ih (t+1)
    simp only [← shift] at lhs
    rw [lhs, lagScoreWeight, ar t]
    conv_rhs =>
      enter [2, 1, 2, j]
      rw [tail j]
    ring

/-- The retained first row adds its squared scaling factor to the loading
on the initial disturbance. The formula holds for every fitted slope r. -/
theorem praisWinstenInnovationWeights (ρ r : ℝ) (x u ε : ℕ → ℝ)
    (ar : ∀ t, u (t+1) = ρ*u t + ε t) (n : ℕ) :
    ∑ t ∈ Finset.range (n+1), praisWinsten r x t * praisWinsten r u t =
      ((Real.sqrt (1-r^2))^2*x 0 + lagScoreWeight ρ r x n 0)*u 0 +
      ∑ t ∈ Finset.range n,
        (x (t+1)-r*x t + lagScoreWeight ρ r x (n-1-t) (t+1))*ε t := by
  rw [Finset.sum_range_succ']
  simp only [praisWinsten]
  have h := transformedTransitionScore ρ r x u ε ar n 0
  simp only [Nat.zero_add] at h
  rw [h]
  ring


/-- For a stable true AR slope, the loading from future transitions is
uniformly proportional to the slope error under bounded design. -/
theorem lagScoreWeightBound (ρ r B : ℝ) (stable : |ρ| < 1)
    (x : ℕ → ℝ) (bounded : ∀ t, |x t| ≤ B) (n t : ℕ) :
    |lagScoreWeight ρ r x n t| ≤ |ρ-r| *((1+|r|)*B)/(1-|ρ|) := by
  have gap := sub_pos.mpr stable
  have hb := (abs_nonneg (x 0)).trans (bounded 0)
  let D := |ρ-r| *((1+|r|)*B)
  change _ ≤ D/(1-|ρ|)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  induction n generalizing t with
  | zero => simpa [lagScoreWeight] using div_nonneg hd gap.le
  | succ n ih =>
    have hx : |x (t+1)-r*x t| ≤ (1+|r|)*B := by
      calc
        _ ≤ |x (t+1)| + |r| *|x t| := by simpa [abs_mul] using abs_sub (x (t+1)) (r*x t)
        _ ≤ B + |r| *B := add_le_add (bounded _) (mul_le_mul_of_nonneg_left (bounded _) (abs_nonneg _))
        _ = _ := by ring
    rw [lagScoreWeight]
    calc
      _ ≤ |ρ-r| *|x (t+1)-r*x t| + |ρ| *|lagScoreWeight ρ r x n (t+1)| := by
        simpa [abs_mul] using abs_add_le ((ρ-r)*(x (t+1)-r*x t)) (ρ*lagScoreWeight ρ r x n (t+1))
      _ ≤ D + |ρ| *(D/(1-|ρ|)) := add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _))
      _ = _ := by field_simp [gap.ne']; ring

/-- Difference between the fitted innovation loading and its oracle value
at any innovation date and any remaining horizon. -/
theorem innovationLoadingError (ρ r B : ℝ) (stable : |ρ| < 1)
    (x : ℕ → ℝ) (bounded : ∀ t, |x t| ≤ B) (n t : ℕ) :
    |(x (t+1)-r*x t + lagScoreWeight ρ r x n (t+1))-(x (t+1)-ρ*x t)| ≤
      |ρ-r| *(B + (1+|r|)*B/(1-|ρ|)) := by
  rw [show (x (t+1)-r*x t + lagScoreWeight ρ r x n (t+1))-(x (t+1)-ρ*x t) =
    (ρ-r)*x t + lagScoreWeight ρ r x n (t+1) by ring]
  calc
    _ ≤ |ρ-r| *|x t| + |lagScoreWeight ρ r x n (t+1)| := by
      simpa [abs_mul] using abs_add_le ((ρ-r)*x t) (lagScoreWeight ρ r x n (t+1))
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left (bounded t) (abs_nonneg (ρ-r)))
      (lagScoreWeightBound ρ r B stable x bounded n (t+1))).trans_eq (by ring)


end EconometricsGuide.SerialGLS
