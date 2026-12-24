import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace EconometricsGuide.SerialGLS
/-- Pull deterministic score loadings back through the AR(1) recursion.
This expresses any contrast of the stacked score terms as a linear
combination of the initial disturbance and subsequent innovations. -/
theorem innovationContrast (n : ℕ) (ρ : ℝ) (u ε w : ℕ → ℝ)
    (ar : ∀ t, u (t+1) = ρ*u t + ε t) :
    ∑ t ∈ Finset.range n, (w t - ρ*w (t+1))*u t =
      w 0*u 0 - w n*u n + ∑ t ∈ Finset.range n, w (t+1)*ε t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun t => w (t+1)*ε t), ih, ar n]
    ring

/-- If the terminal loading is zero, the weighted AR score is exactly an
innovation sum plus the initial observation. -/
theorem weightedARScore (n : ℕ) (ρ : ℝ) (u ε a w : ℕ → ℝ)
    (ar : ∀ t, u (t+1) = ρ*u t + ε t) (terminal : w n = 0)
    (weights : ∀ t < n, w t = a t + ρ*w (t+1)) :
    ∑ t ∈ Finset.range n, a t*u t =
      w 0*u 0 + ∑ t ∈ Finset.range n, w (t+1)*ε t := by
  have eq := innovationContrast n ρ u ε w ar
  rw [terminal, zero_mul, sub_zero] at eq
  rw [← eq]
  apply Finset.sum_congr rfl
  intro t ht
  rw [weights t (Finset.mem_range.mp ht)]
  ring

/-- Stable AR filtering preserves a uniform score-weight bound for every
sample size and every innovation date. -/
theorem backwardWeightBound (n : ℕ) (ρ A : ℝ) (stable : |ρ| < 1) (pos : 0 ≤ A)
    (a w : ℕ → ℝ) (bounded : ∀ t < n, |a t| ≤ A) (terminal : w n = 0)
    (weights : ∀ t < n, w t = a t + ρ*w (t+1)) :
    ∀ t ≤ n, |w t| ≤ A/(1 - |ρ|) := by
  have gap : 0 < 1 - |ρ| := sub_pos.mpr stable
  have step (d : ℕ) (hd : d ≤ n) : |w (n-d)| ≤ A/(1 - |ρ|) := by
    induction d with
    | zero => simpa [terminal] using div_nonneg pos gap.le
    | succ d ih =>
      have lt : n-(d+1) < n := by omega
      rw [weights _ lt]
      calc
        _ ≤ |a (n-(d+1))| + |ρ| * |w (n-d)| := by
          simpa [abs_mul, show n-(d+1)+1 = n-d by omega] using
            abs_add_le (a (n-(d+1))) (ρ*w (n-(d+1)+1))
        _ ≤ A + |ρ| * (A/(1 - |ρ|)) := add_le_add (bounded _ lt)
          (mul_le_mul_of_nonneg_left (ih (by omega)) (abs_nonneg _))
        _ = _ := by field_simp [gap.ne']; ring
  intro t ht
  simpa [Nat.sub_sub_self ht] using step (n-t) (Nat.sub_le _ _)

/-- Disturbance loadings of the current, mixed, lagged and first-row
cross products for n transitions at dates 0 through n. -/
noncomputable def pwComponentLoad (x : ℕ → ℝ) (n t : ℕ) : Fin 4 → ℝ :=
  ![if t = 0 then 0 else x t,
    (if t = 0 then 0 else x (t-1)) + (if t < n then x (t+1) else 0),
    if t < n then x t else 0, if t = 0 then x 0 else 0]

/-- Backward AR filtering of one disturbance-loading sequence. -/
noncomputable def filteredLoading (ρ : ℝ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, t => a t + ρ * filteredLoading ρ a k (t+1)

/-- With regressors bounded by B, the total squared weights after
normalization by the square root of the observation count are bounded
uniformly, including the column for the initial disturbance. -/
theorem pwComponentEnergy (ρ B : ℝ) (stable : |ρ| < 1) (x : ℕ → ℝ)
    (bounded : ∀ t, |x t| ≤ B) (n : ℕ) :
    ∑ j : Fin 4, ∑ t ∈ Finset.range (n+1),
      (filteredLoading ρ (fun i => pwComponentLoad x n i j) (n+1-t) t /
        Real.sqrt (n+1 : ℕ))^2 ≤ 4*(2*B/(1-|ρ|))^2 := by
  have hb := (abs_nonneg (x 0)).trans (bounded 0)
  have single (t : ℕ) (c : Prop) [Decidable c] : |if c then x t else 0| ≤ B := by
    split <;> simp_all
  have load (j : Fin 4) (t : ℕ) : |pwComponentLoad x n t j| ≤ 2*B := by
    fin_cases j <;> simp [pwComponentLoad]
    · split
      · rw [abs_zero]; linarith
      · linarith [bounded t]
    · apply (abs_add_le _ _).trans
      have h : |if t = 0 then 0 else x (t-1)| ≤ B := by split <;> simp_all
      linarith [single (t+1) (t<n)]
    · linarith [single t (t<n)]
    · linarith [single 0 (t=0)]
  have weight (j : Fin 4) (t : ℕ) (ht : t ≤ n+1) :=
    backwardWeightBound (n+1) ρ (2*B) stable (by positivity)
      (fun i => pwComponentLoad x n i j)
      (fun i => filteredLoading ρ (fun l => pwComponentLoad x n l j) (n+1-i) i)
      (fun i _ => load j i) (by simp [filteredLoading])
      (by intro i hi; (try dsimp only); rw [show n+1-i = (n+1-(i+1))+1 by omega, filteredLoading]) t ht
  have denom : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have one (j : Fin 4) : ∑ t ∈ Finset.range (n+1),
      (filteredLoading ρ (fun i => pwComponentLoad x n i j) (n+1-t) t /
        Real.sqrt (n+1 : ℕ))^2 ≤ (2*B/(1-|ρ|))^2 := by
    calc
      _ ≤ ∑ _t ∈ Finset.range (n+1), (2*B/(1-|ρ|))^2 / (n+1 : ℕ) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [div_pow, Real.sq_sqrt denom.le]
        apply div_le_div_of_nonneg_right _ denom.le
        exact (sq_le_sq.mpr ((weight j t (Finset.mem_range.mp ht).le).trans (le_abs_self _)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rw [mul_comm, div_mul_cancel₀ _ denom.ne']
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => one j)

open Finset

/-- The four raw cross-products in the transformed normal equation, before
multiplication by the slope-dependent coefficients. -/
noncomputable def pwScoreComponents (n : ℕ) (x u : ℕ → ℝ) : Fin 4 → ℝ :=
  ![∑ t ∈ range n, x (t+1)*u (t+1), ∑ t ∈ range n, (x t*u (t+1)+x (t+1)*u t),
    ∑ t ∈ range n, x t*u t, x 0*u 0]

theorem pwScoreComponentLoading (n : ℕ) (x u : ℕ → ℝ) (j : Fin 4) :
    pwScoreComponents n x u j = ∑ t ∈ range (n+1), pwComponentLoad x n t j*u t := by
  have last (f : ℕ → ℝ) :
      ∑ t ∈ range (n+1), (if t < n then f t else 0)*u t = ∑ t ∈ range n, f t*u t := by
    rw [sum_range_succ]
    simp only [lt_irrefl, if_false, zero_mul, add_zero]
    exact sum_congr rfl fun t ht => by rw [if_pos (mem_range.mp ht)]
  fin_cases j <;> simp only [pwScoreComponents, pwComponentLoad, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_succ]
  · rw [sum_range_succ']; simp
  · change (∑ t ∈ range n, (x t*u (t+1)+x (t+1)*u t)) = ∑ t ∈ range (n+1),
        ((if t = 0 then 0 else x (t-1)) + (if t < n then x (t+1) else 0))*u t
    simp only [add_mul, sum_add_distrib]
    rw [last (fun t => x (t+1)), sum_range_succ' (f := fun t =>
      (if t = 0 then 0 else x (t-1))*u t)]
    simp
  · exact (last x).symm
  · rw [sum_range_succ']; simp

/-- Every Prais–Winsten score component has the innovation weights used
in the design bound, with a separate coefficient on the first disturbance. -/
theorem pwScoreComponentInnovations (n : ℕ) (ρ : ℝ) (x u ε : ℕ → ℝ)
    (ar : ∀ t, u (t+1) = ρ*u t + ε t) (j : Fin 4) :
    pwScoreComponents n x u j =
      filteredLoading ρ (fun t => pwComponentLoad x n t j) (n+1) 0*u 0 +
      ∑ t ∈ range n, filteredLoading ρ (fun i => pwComponentLoad x n i j) (n-t) (t+1)*ε t := by
  let a := fun t => pwComponentLoad x n t j
  let w := fun t => filteredLoading ρ a (n+1-t) t
  have terminal : w (n+1) = 0 := by simp [w, filteredLoading]
  have recursion (i : ℕ) (hi : i < n+1) : w i = a i + ρ*w (i+1) := by
    dsimp only [w]
    rw [show n+1-i = (n+1-(i+1))+1 by omega, filteredLoading]
  rw [pwScoreComponentLoading, weightedARScore (n+1) ρ u ε a w ar terminal recursion,
    sum_range_succ]
  simp [w,a,filteredLoading]

end EconometricsGuide.SerialGLS
