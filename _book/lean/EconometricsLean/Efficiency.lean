import Mathlib
import EconometricsLean.LinearEstimators
open Matrix
open scoped Matrix
namespace EconometricsGuide.Efficiency
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- Chapters 3 and 5. S is the error or moment covariance; D is the design
or moment Jacobian. GLS and optimally weighted GMM have the same covariance algebra. -/
noncomputable def optimalMap (D : Matrix n k ℝ) (S : Matrix n n ℝ) :=
  (Dᵀ*S⁻¹*D)⁻¹ * (Dᵀ*S⁻¹)

theorem optimalLeftInverse (D : Matrix n k ℝ) (S : Matrix n n ℝ)
    (hg : IsUnit (Dᵀ*S⁻¹*D).det) :
    optimalMap D S * D = 1 := by
  rw [optimalMap, Matrix.mul_assoc, nonsing_inv_mul _ hg]

private theorem optimalMap_mul_covariance (D : Matrix n k ℝ) (S : Matrix n n ℝ)
    (hs : IsUnit S.det) : optimalMap D S * S = (Dᵀ*S⁻¹*D)⁻¹ * Dᵀ := by
  simp only [optimalMap, Matrix.mul_assoc, nonsing_inv_mul _ hs, Matrix.mul_one]

/-- Equation 17. Applying the efficient GMM coefficient map to moments
with covariance S gives the inverse weighted Jacobian Gram matrix. -/
theorem efficientGmmCovariance (D : Matrix n k ℝ) (S : Matrix n n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) :
    optimalMap D S * S * (optimalMap D S)ᵀ = (Dᵀ*S⁻¹*D)⁻¹ := by
  rw [optimalMap_mul_covariance D S hs, Matrix.mul_assoc, ← transpose_mul,
    optimalLeftInverse D S hg, transpose_one, Matrix.mul_one]

/-- Hausman covariance identity for an efficient linear estimator. With a
common design and error covariance S, the covariance of the difference
equals the difference of the covariance matrices. -/
theorem hausmanCovariance (D : Matrix n k ℝ) (S : Matrix n n ℝ) (C : Matrix k n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (leftInv : C*D = 1) :
    let A := optimalMap D S
    C*S*Cᵀ - A*S*Aᵀ = (C-A)*S*(C-A)ᵀ := by
  intro A
  let E := C-A
  have ed : E*D = 0 := by simp [E,A,Matrix.sub_mul,leftInv,optimalLeftInverse D S hg]
  have aS : A*S = (Dᵀ*S⁻¹*D)⁻¹ * Dᵀ := by
    exact optimalMap_mul_covariance D S hs
  have cross : A*S*Eᵀ = 0 := by
    rw [aS, Matrix.mul_assoc, ← transpose_mul,ed,transpose_zero,Matrix.mul_zero]
  have rev : E*S*Aᵀ = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero,symm,← Matrix.mul_assoc] using
      congrArg Matrix.transpose cross
  have c : E+A = C := sub_add_cancel _ _
  have gap : C*S*Cᵀ - A*S*Aᵀ = E*S*Eᵀ := by
    rw [← c,transpose_add,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,cross,rev]
    abel
  exact gap

/-- The excess sandwich covariance of any other left inverse is positive
semidefinite whenever S is. This is an exact variance comparison for GLS
and a comparison of asymptotic covariance matrices for GMM. -/
theorem sandwichDominance (D : Matrix n k ℝ) (S : Matrix n n ℝ) (C : Matrix k n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (pos : ∀ a, 0 ≤ a ⬝ᵥ (S *ᵥ a)) (leftInv : C*D = 1) (v : k → ℝ) :
    let A := optimalMap D S
    0 ≤ v ⬝ᵥ ((C*S*Cᵀ - A*S*Aᵀ) *ᵥ v) := by
  intro A
  have gap := hausmanCovariance D S C hs hg symm leftInv
  change C*S*Cᵀ - A*S*Aᵀ = (C-A)*S*(C-A)ᵀ at gap
  rw [gap,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact pos _

/-- For positive definite error covariance, equality in the GLS variance
bound for one contrast holds precisely when its observation weights agree. -/
theorem glsContrastVarianceEquality (D : Matrix n k ℝ) (S : Matrix n n ℝ) (C : Matrix k n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (pos : ∀ a : n → ℝ, a ≠ 0 → 0 < a ⬝ᵥ (S *ᵥ a)) (leftInv : C*D = 1) (v : k → ℝ) :
    let A := optimalMap D S
    v ⬝ᵥ ((C*S*Cᵀ - A*S*Aᵀ) *ᵥ v) = 0 ↔ Cᵀ *ᵥ v = Aᵀ *ᵥ v := by
  intro A
  have gap := hausmanCovariance D S C hs hg symm leftInv
  change C*S*Cᵀ - A*S*Aᵀ = (C-A)*S*(C-A)ᵀ at gap
  rw [gap, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_sub, sub_mulVec, ← sub_eq_zero (a := Cᵀ *ᵥ v) (b := Aᵀ *ᵥ v)]
  constructor
  · intro h
    by_contra hn
    exact (pos _ hn).ne' h
  · intro h
    simp [h]

end EconometricsGuide.Efficiency

namespace EconometricsGuide.Efficiency
/-- Chapter 3, equations 2 and 5. A positive definite covariance admits
a full-rank whitening matrix and its transpose product is the precision. -/
theorem existsWhitening {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosDef) :
    ∃ W : Matrix n n ℝ, IsUnit W ∧ Wᵀ * W = S⁻¹ ∧ W * S * Wᵀ = 1 := by
  let A := hS.posSemidef.sqrt
  have sq : A*A = S := hS.posSemidef.sqrt_mul_self
  have symm : Aᵀ = A := by
    simpa [Matrix.IsHermitian] using hS.posSemidef.posSemidef_sqrt.isHermitian
  have det : IsUnit A.det := by
    have h := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    rw [← sq, Matrix.det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (isUnit_iff_ne_zero.mp h))
  refine ⟨A⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr det), ?_, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, symm, ← sq, Matrix.mul_inv_rev]
  · rw [Matrix.transpose_nonsing_inv, symm, ← sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ det,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ det]
end EconometricsGuide.Efficiency

namespace EconometricsGuide.Efficiency
/-- Chapter 3, equation 4. Applying OLS to the transformed data produces
the GLS coefficient map on the original observations. -/
theorem whitenedOLSMap {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (X : Matrix n k ℝ) (W S : Matrix n n ℝ) (precision : Wᵀ * W = S⁻¹) :
    LinearEstimators.leftInverse (W * X) * W = optimalMap X S := by
  have gram : (W*X)ᵀ*(W*X) = Xᵀ*S⁻¹*X := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Wᵀ W, precision]
  rw [LinearEstimators.leftInverse, gram, Matrix.mul_assoc, transpose_mul,
    Matrix.mul_assoc Xᵀ Wᵀ W, precision, optimalMap]

/-- With nonsingular weighted Gram matrix, the coefficient in equation 4
minimizes the whitened sum of squared residuals for every response. -/
theorem glsMinimizesWhitenedSSR {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (X : Matrix n k ℝ) (W S : Matrix n n ℝ) (precision : Wᵀ * W = S⁻¹)
    (rank : IsUnit (Xᵀ*S⁻¹*X).det) (y : n → ℝ) (b : k → ℝ) :
    OLS.ssr (W*X) (W *ᵥ y) (optimalMap X S *ᵥ y) ≤ OLS.ssr (W*X) (W *ᵥ y) b := by
  have gram : (W*X)ᵀ*(W*X) = Xᵀ*S⁻¹*X := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Wᵀ W, precision]
  rw [← whitenedOLSMap X W S precision, ← mulVec_mulVec]
  exact LinearEstimators.formula_minimizes _ (gram ▸ rank) _ _
end EconometricsGuide.Efficiency

namespace EconometricsGuide.Efficiency
/-- Chapter 3, equations 1 and 3. A row transformation acts on the
regression error by the same linear map as on the response. -/
theorem transformedRegression {n k m : Type*} [Fintype n] [Fintype k]
    (W : Matrix m n ℝ) (X : Matrix n k ℝ) (b : k → ℝ) (u y : n → ℝ)
    (model : y = X *ᵥ b + u) :
    W *ᵥ y = (W*X) *ᵥ b + W *ᵥ u := by
  rw [model, mulVec_add, mulVec_mulVec]
end EconometricsGuide.Efficiency

namespace EconometricsGuide.Efficiency
/-- Chapter 11. R selects the differenced moments from a valid stacked
system. The optimal system sandwich weakly improves on the optimal
difference sandwich for every contrast when both identify the parameters. -/
theorem systemVersusDifference {n d k : Type*} [Fintype n] [Fintype d] [Fintype k]
    [DecidableEq n] [DecidableEq d] [DecidableEq k]
    (D : Matrix n k ℝ) (S : Matrix n n ℝ) (R : Matrix d n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (pos : ∀ a, 0 ≤ a ⬝ᵥ (S *ᵥ a)) :
    let F := R*D
    let V := R*S*Rᵀ
    IsUnit V.det → IsUnit (Fᵀ*V⁻¹*F).det → ∀ v : k → ℝ,
      0 ≤ v ⬝ᵥ (((Fᵀ*V⁻¹*F)⁻¹ - (Dᵀ*S⁻¹*D)⁻¹) *ᵥ v) := by
  intro F V hv hf v
  let B := optimalMap F V
  have id : (B*R)*D = 1 := by rw [Matrix.mul_assoc]; exact optimalLeftInverse F V hf
  have h := sandwichDominance D S (B*R) hs hg symm pos id v
  have reduced : (B*R)*S*(B*R)ᵀ = B*V*Bᵀ := by simp only [V, transpose_mul, Matrix.mul_assoc]
  simpa only [reduced,B,efficientGmmCovariance F V hv hf,efficientGmmCovariance D S hs hg] using h
end EconometricsGuide.Efficiency

namespace EconometricsGuide.Efficiency
/-- Chapter 3, covariance misspecification. For two uncorrelated unbiased
measurements with variances v₁,v₂, the weight a on the first gives variance
a²v₁+(1−a)²v₂. Its excess over equal-weight OLS factors around the two
weights that yield the same variance as OLS. -/
theorem twoMeasurementEfficiency (v₁ v₂ a : ℝ) (h₁ : 0 < v₁) (h₂ : 0 < v₂) :
    let V := fun w : ℝ => w^2*v₁+(1-w)^2*v₂
    let best := v₂/(v₁+v₂)
    (V a - V best = (v₁+v₂)*(a-best)^2) ∧
    (V (1/2) < V a ↔ |1/2-best| < |a-best|) := by
  intro V best
  have total : 0 < v₁+v₂ := add_pos h₁ h₂
  have gap (w : ℝ) : V w - V best = (v₁+v₂)*(w-best)^2 := by
    dsimp [V,best]
    field_simp [total.ne']
    <;> ring
  refine ⟨gap a, ?_⟩
  rw [show V (1/2) < V a ↔ V (1/2)-V best < V a-V best by constructor <;> intro h <;> linarith,
    gap, gap, mul_lt_mul_left total]
  exact sq_lt_sq
end EconometricsGuide.Efficiency
