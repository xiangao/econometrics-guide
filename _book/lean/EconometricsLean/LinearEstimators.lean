import EconometricsLean.OLS
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped Matrix

namespace EconometricsGuide.LinearEstimators
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Chapters 1 and 3. In a whitened design, this is the GLS coefficient map. -/
noncomputable def leftInverse (X : Matrix n k ℝ) := (Xᵀ * X)⁻¹ * Xᵀ

theorem leftInverse_design (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det) :
    leftInverse X * X = 1 := by
  rw [leftInverse, Matrix.mul_assoc, nonsing_inv_mul _ h]

theorem formula_minimizes (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det) (y : n → ℝ) :
    ∀ b, OLS.ssr X y (leftInverse X *ᵥ y) ≤ OLS.ssr X y b := by
  apply (OLS.minimizesSSR_iff_normal ..).2
  rw [mulVec_mulVec, mulVec_mulVec, leftInverse, ← Matrix.mul_assoc,
    mul_nonsing_inv _ h, Matrix.one_mul]

theorem estimationError (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det) (β : k → ℝ) (u : n → ℝ) :
    leftInverse X *ᵥ (X *ᵥ β + u) = β + leftInverse X *ᵥ u := by
  rw [mulVec_add, mulVec_mulVec, leftInverse_design _ h, one_mulVec]

/-- Chapter 2, equation 48. The exact scaled OLS error equals the inverse
sample Gram matrix times the normalized sum of the regression scores. -/
theorem scaledEstimationError [Nonempty n] (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det)
    (β : k → ℝ) (u : n → ℝ) :
    let T : ℝ := Fintype.card n
    Real.sqrt T • (leftInverse X *ᵥ (X *ᵥ β + u) - β) =
      (T⁻¹ • (Xᵀ * X))⁻¹ *ᵥ ((Real.sqrt T)⁻¹ • (Xᵀ *ᵥ u)) := by
  intro T
  have pos : 0 < T := by dsimp [T]; exact_mod_cast Fintype.card_pos (α := n)
  letI : Invertible T⁻¹ := invertibleOfNonzero (inv_ne_zero pos.ne')
  rw [estimationError _ h, add_sub_cancel_left, Matrix.inv_smul _ _ h, invOf_eq_inv,
    inv_inv, smul_mulVec_assoc, mulVec_smul, smul_smul, leftInverse, ← mulVec_mulVec]
  have scalar : T * (Real.sqrt T)⁻¹ = Real.sqrt T := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.2 pos).ne']
    exact (Real.mul_self_sqrt pos.le).symm
  rw [scalar]

theorem hat_idempotent (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det) :
    (X * leftInverse X) * (X * leftInverse X) = X * leftInverse X := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc X, leftInverse_design _ h, Matrix.mul_one]

/-- Chapter 3, Gauss–Markov. In whitened coordinates, every competing
linear unbiased map C has covariance excess D D' in unit-variance scale. -/
theorem gaussMarkov_gap (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det)
    (C : Matrix k n ℝ) (unbiased : C * X = 1) :
    C * Cᵀ - leftInverse X * (leftInverse X)ᵀ =
    (C - leftInverse X) * (C - leftInverse X)ᵀ := by
  let D := C - leftInverse X
  have dx : D * X = 0 := by simp [D, Matrix.sub_mul, unbiased, leftInverse_design _ h]
  have cross : leftInverse X * Dᵀ = 0 := by
    rw [leftInverse, Matrix.mul_assoc, ← transpose_mul, dx, transpose_zero, mul_zero]
  have cross' : D * (leftInverse X)ᵀ = 0 := by simpa using congrArg Matrix.transpose cross
  have expand : C = D + leftInverse X := by simp [D]
  calc
    _ = (D + leftInverse X) * (D + leftInverse X)ᵀ - leftInverse X * (leftInverse X)ᵀ :=
      by nth_rw 1 [expand]; nth_rw 1 [show Cᵀ = (D + leftInverse X)ᵀ from congrArg _ expand]
    _ = _ := by rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, cross, cross']; simp [D]

theorem gaussMarkov_variance (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det)
    (C : Matrix k n ℝ) (unbiased : C * X = 1) (v : k → ℝ) :
    0 ≤ v ⬝ᵥ ((C*Cᵀ - leftInverse X * (leftInverse X)ᵀ) *ᵥ v) := by
  rw [gaussMarkov_gap _ h _ unbiased, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Chapter 1, equations 11–14. The two maps deliver the fitted values and
residual, and applying the residual maker twice gives the same result. -/
theorem projectionPair [DecidableEq n] (X : Matrix n k ℝ) (h : IsUnit (Xᵀ*X).det) (y : n → ℝ) :
    let P := X*leftInverse X
    let M := 1-P
    Pᵀ = P ∧ M*M = M ∧ P *ᵥ y = X *ᵥ (leftInverse X *ᵥ y) ∧ M *ᵥ y = y-P *ᵥ y := by
  intro P M
  constructor
  · simp only [P, leftInverse, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      Matrix.mul_assoc]
  refine ⟨?_, (mulVec_mulVec ..).symm, ?_⟩
  · dsimp only [M]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hat_idempotent _ h]
    simp [P]
  · rw [show M = 1-P from rfl, sub_mulVec, one_mulVec]

/-- The fitted projection fixes precisely the design column space. The
residual projection fixes precisely the vectors orthogonal to every column. -/
theorem projectionFixedSpaces {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] [DecidableEq n] (X : Matrix n k ℝ) (h : IsUnit (Xᵀ*X).det)
    (v : n → ℝ) :
    let P := X * leftInverse X
    (P *ᵥ v = v ↔ ∃ b, X *ᵥ b = v) ∧
      ((1-P) *ᵥ v = v ↔ Xᵀ *ᵥ v = 0) := by
  intro P
  have px : P * X = X := by
    rw [show P = X * leftInverse X from rfl, Matrix.mul_assoc, leftInverse_design _ h, Matrix.mul_one]
  have xp : Xᵀ * P = Xᵀ := by
    have sym : Pᵀ = P := (projectionPair X h v).1
    simpa only [transpose_mul, sym] using congrArg Matrix.transpose px
  constructor
  · constructor
    · intro hv
      exact ⟨leftInverse X *ᵥ v, by simpa only [mulVec_mulVec] using hv⟩
    · rintro ⟨b, rfl⟩
      rw [mulVec_mulVec, px]
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    constructor
    · intro hz
      rw [← xp, ← mulVec_mulVec, hz, mulVec_zero]
    · intro hz
      simp only [P, leftInverse, ← mulVec_mulVec, hz, mulVec_zero]
end EconometricsGuide.LinearEstimators
