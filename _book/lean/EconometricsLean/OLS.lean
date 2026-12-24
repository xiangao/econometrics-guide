import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Matrix
open scoped Matrix

namespace EconometricsGuide.OLS

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Chapter 1, equation 2. Each row is one observation. -/
noncomputable def ssr (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

private theorem dot_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Exact change in SSR on moving any distance along a coefficient direction. -/
theorem ssr_step (X : Matrix n k ℝ) (y : n → ℝ) (b d : k → ℝ) (t : ℝ) :
    ssr X y (b + t • d) = ssr X y b -
      2 * t * ((Xᵀ *ᵥ (y - X *ᵥ b)) ⬝ᵥ d) + t ^ 2 * ((X *ᵥ d) ⬝ᵥ (X *ᵥ d)) := by
  rw [mulVec_transpose, ← dotProduct_mulVec]
  unfold ssr
  rw [mulVec_add, mulVec_smul, ← sub_sub]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (X *ᵥ d) y, dotProduct_comm (X *ᵥ d) (X *ᵥ b)]
  ring

/-- Equations 2–4, including singular designs. -/
theorem minimizesSSR_iff_normal (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ) :
    (∀ c, ssr X y b ≤ ssr X y c) ↔ Xᵀ *ᵥ (X *ᵥ b) = Xᵀ *ᵥ y := by
  classical
  rw [eq_comm (a := Xᵀ *ᵥ (X *ᵥ b)), ← sub_eq_zero, ← mulVec_sub]
  constructor
  · intro h
    ext j
    let d : k → ℝ := Pi.single j 1
    let a := (X *ᵥ d) ⬝ᵥ (X *ᵥ d)
    let z := (Xᵀ *ᵥ (y - X *ᵥ b)) ⬝ᵥ d
    have bound (t : ℝ) : 0 ≤ t^2 * a - 2*t*z := by
      have ht := h (b + t • d)
      rw [ssr_step] at ht
      dsimp [a, z]
      linarith
    have poly (t : ℝ) : 0 ≤ a*(t*t) + (-2*z)*t + 0 := by linarith only [bound t]
    have disc := discrim_le_zero poly
    simp only [discrim, mul_zero, sub_zero] at disc
    have hz : z = 0 := by nlinarith [sq_nonneg z]
    simpa [z, d, dotProduct_single] using hz
  · intro hr c
    have step := ssr_step X y b (c-b) 1
    simp [hr] at step
    linarith [dot_self_nonneg (X *ᵥ (c-b))]

/-- Equation 7. The normal equations eliminate the cross term. -/
theorem uncentered_decomposition (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ)
    (h : ∀ c, ssr X y b ≤ ssr X y c) :
    y ⬝ᵥ y = (X *ᵥ b) ⬝ᵥ (X *ᵥ b) + ssr X y b := by
  have hn := (minimizesSSR_iff_normal X y b).mp h
  have hr : Xᵀ *ᵥ (y - X *ᵥ b) = 0 := by simp [mulVec_sub, hn]
  have step := ssr_step X y b b (-1)
  simpa [ssr, hr, add_comm] using step

/-- Equation 9. Setting the additional regressor's coefficient to zero
recovers each original fit on the same sample. -/
theorem addRegressor_rSquared (X : Matrix n k ℝ) (y z : n → ℝ)
    (old newFit : k → ℝ) (s SST : ℝ) (hSST : 0 < SST)
    (optimal : ∀ (b : k → ℝ) (t : ℝ),
      let loss := fun (c : k → ℝ) (a : ℝ) => (y - (X *ᵥ c + a • z)) ⬝ᵥ (y - (X *ᵥ c + a • z))
      loss newFit s ≤ loss b t) :
    1 - ssr X y old / SST ≤
      1 - ((y - (X *ᵥ newFit + s • z)) ⬝ᵥ (y - (X *ᵥ newFit + s • z))) / SST := by
  apply sub_le_sub_left
  apply (div_le_div_iff_of_pos_right hSST).mpr
  simpa [ssr] using optimal old 0

/-- A least-squares coefficient exists even if the Gram matrix is singular. -/
theorem exists_minimizer (X : Matrix n k ℝ) (y : n → ℝ) :
    ∃ b, ∀ c, ssr X y b ≤ ssr X y c := by
  have ranges : LinearMap.range (Xᵀ * X).mulVecLin = LinearMap.range Xᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change (Xᵀ * X).rank = Xᵀ.rank
      rw [rank_transpose_mul_self, rank_transpose]
  have mem : Xᵀ *ᵥ y ∈ LinearMap.range Xᵀ.mulVecLin := ⟨y, rfl⟩
  rw [← ranges] at mem
  obtain ⟨b, hb⟩ := mem
  exact ⟨b, (minimizesSSR_iff_normal X y b).2 (by rw [mulVec_mulVec]; exact hb)⟩

/-- All solutions give the same fitted vector. -/
theorem fitted_unique (X : Matrix n k ℝ) (y : n → ℝ) {b c : k → ℝ}
    (hb : ∀ a, ssr X y b ≤ ssr X y a) (hc : ∀ a, ssr X y c ≤ ssr X y a) :
    X *ᵥ b = X *ᵥ c := by
  have hg := ((minimizesSSR_iff_normal X y b).1 hb).trans
    ((minimizesSSR_iff_normal X y c).1 hc).symm
  have hk : b-c ∈ LinearMap.ker (Xᵀ * X).mulVecLin := by
    change (Xᵀ * X) *ᵥ (b-c) = 0
    rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_eq_zero.mpr hg
  rw [ker_mulVecLin_transpose_mul_self] at hk
  apply sub_eq_zero.mp
  simpa [LinearMap.mem_ker, mulVec_sub] using hk

/-- The coefficients are unique exactly when the design acts injectively. -/
theorem unique_iff_fullColumnRank (X : Matrix n k ℝ) (y : n → ℝ) :
    (∃! b, ∀ c, ssr X y b ≤ ssr X y c) ↔ Function.Injective X.mulVecLin := by
  constructor
  · rintro ⟨b, hb, only⟩
    intro u v huv
    have hv : X *ᵥ (b + (u-v)) = X *ᵥ b := by
      change X *ᵥ u = X *ᵥ v at huv
      simp [mulVec_add, mulVec_sub, huv]
    have eq := only (b + (u-v)) (by simpa [ssr, hv] using hb)
    exact sub_eq_zero.mp (by simpa using eq)
  · intro hi
    obtain ⟨b, hb⟩ := exists_minimizer X y
    exact ⟨b, hb, fun c hc => hi (fitted_unique X y hc hb)⟩

/-- Chapter 1, equation 10. With the same outcome and sample, adding one
independent regressor raises adjusted R² exactly when the reduction in SSR
exceeds the original residual mean square. Here d is the original residual
degrees of freedom and totalMS is the centered total mean square. -/
theorem adjustedRSquared_increases_iff {oldSSR newSSR d totalMS : ℝ}
    (hd : 1 < d) (ht : 0 < totalMS) :
    1 - oldSSR / d / totalMS < 1 - newSSR / (d - 1) / totalMS ↔
      oldSSR / d < oldSSR - newSSR := by
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right ht,
      div_lt_div_iff₀ (sub_pos.mpr hd) (by linarith : 0 < d),
      div_lt_iff₀ (by linarith : 0 < d)]
  constructor <;> intro h <;> linarith only [h]

/-- Empirical second and cross moments, and cancellation of sample-size
normalization in the plug-in best linear predictor. -/
theorem empiricalMomentFormula {k : Type*} [Fintype k] [DecidableEq k]
    (n : ℕ) (hn : 0 < n) (X : Matrix (Fin n) k ℝ) (y : Fin n → ℝ)
    (rank : IsUnit (Xᵀ * X).det) :
    (∀ j l, (∑ i, X i j * X i l)/(n:ℝ) = (Xᵀ * X) j l / n) ∧
    (∀ j, (∑ i, X i j * y i)/(n:ℝ) = (Xᵀ *ᵥ y) j / n) ∧
    (((n:ℝ)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ ((n:ℝ)⁻¹ • (Xᵀ *ᵥ y))) =
      (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  letI := invertibleOfNonzero (inv_ne_zero nz)
  rw [Matrix.inv_smul _ _ rank, invOf_eq_inv, inv_inv, smul_mulVec_assoc, mulVec_smul, smul_smul, mul_inv_cancel₀ nz, one_smul]
end EconometricsGuide.OLS

namespace EconometricsGuide.OLS
/-- Chapter 1, geometry of least squares. Among vectors orthogonal to
every design column, the fitted residual is the unique vector closest
to y in Euclidean distance, including for a rank-deficient design. -/
theorem residualNearest {n k : Type*} [Fintype n] [Fintype k]
    (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ)
    (fit : ∀ a, ssr X y b ≤ ssr X y a) :
    let e := y-X *ᵥ b
    Xᵀ *ᵥ e = 0 ∧ ∀ z, Xᵀ *ᵥ z = 0 →
      ((y-z) ⬝ᵥ (y-z) = (y-e) ⬝ᵥ (y-e) + (z-e) ⬝ᵥ (z-e)) ∧
      ((y-z) ⬝ᵥ (y-z) ≤ (y-e) ⬝ᵥ (y-e) ↔ z = e) := by
  intro e
  have he : Xᵀ *ᵥ e = 0 := by
    rw [show e = y-X *ᵥ b from rfl, mulVec_sub, (minimizesSSR_iff_normal ..).1 fit, sub_self]
  refine ⟨he, ?_⟩
  intro z hz
  have orth : (z-e) ⬝ᵥ (X *ᵥ b) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, hz, he, sub_self, zero_dotProduct]
  have pred : y-e = X *ᵥ b := sub_sub_cancel y _
  have gap : (y-z) ⬝ᵥ (y-z) = (y-e) ⬝ᵥ (y-e) + (z-e) ⬝ᵥ (z-e) := by
    rw [show y-z = (y-e)-(z-e) by abel, pred, sub_dotProduct, dotProduct_sub,
      dotProduct_sub (z-e) (X *ᵥ b) (z-e), dotProduct_comm (X *ᵥ b) (z-e), orth]
    ring
  refine ⟨gap, ?_⟩
  rw [gap, add_le_iff_nonpos_right]
  constructor
  · intro bound
    have h := le_antisymm bound (dot_self_nonneg (z-e))
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h)
  · rintro rfl
    simp
end EconometricsGuide.OLS
