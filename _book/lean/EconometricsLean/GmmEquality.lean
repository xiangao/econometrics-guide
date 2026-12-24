import EconometricsLean.Efficiency

/- Chapter 5, following equation 17. An overidentified IV model in which
the inverse moment covariance and the 2SLS weight induce the same map. -/
open Matrix
namespace EconometricsGuide.GmmEquality
open EconometricsGuide.Efficiency
noncomputable section

/-- With a and b fixed, the independent fair sign of the shock gives two outcomes. -/
def cell (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  let s := Real.sqrt (1 + a*b/2)
  (f s + f (-s))/2

/-- The four instrument cells have equal probability. The last argument of f
is the structural error u in y = α + β x + u. -/
def mean (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (cell 1 1 (f 1 1) + cell 1 (-1) (f 1 (-1)) +
    cell (-1) 1 (f (-1) 1) + cell (-1) (-1) (f (-1) (-1)))/4

def Z (a b : ℝ) : Fin 3 → ℝ := ![1,a,b]
def X (a b u : ℝ) : Fin 2 → ℝ := ![1,a+b+u]
def Q : Matrix (Fin 3) (Fin 3) ℝ := of fun i j =>
  mean fun a b _ => Z a b i * Z a b j
def G : Matrix (Fin 3) (Fin 2) ℝ := of fun i j =>
  mean fun a b u => Z a b i * X a b u j
def S : Matrix (Fin 3) (Fin 3) ℝ := of fun i j =>
  mean fun a b u => u^2 * (Z a b i * Z a b j)

/-- The error is centered in every cell. Its conditional variance varies,
and the nonconstant regressor has a nonzero cross moment with the error. -/
theorem heteroskedasticIV :
    (∀ a b, cell a b id = 0) ∧
    cell 1 1 (fun u => u^2) = 3/2 ∧ cell 1 (-1) (fun u => u^2) = 1/2 ∧
    (∀ i, (mean fun a b u => Z a b i * u) = 0) ∧
    (mean fun a b u => X a b u 1 * u) = 1 := by
  have h (a b : ℝ) (hp : 0 ≤ 1+a*b/2) :
      cell a b (fun u => X a b u 1 * u) = 1 + a*b/2 := by
    simp only [cell, X, Matrix.cons_val_one, Matrix.cons_val_zero]
    convert Real.sq_sqrt hp using 1
    ring
  refine ⟨fun a b => by simp [cell], ?_, ?_, ?_, ?_⟩
  · norm_num [cell, Real.sq_sqrt]
    norm_num [div_pow]
  · norm_num [cell, Real.sq_sqrt]
  · intro i
    simp [mean,cell]
  · unfold mean
    rw [h 1 1 (by norm_num), h 1 (-1) (by norm_num),
      h (-1) 1 (by norm_num), h (-1) (-1) (by norm_num)]
    norm_num

set_option maxHeartbeats 1000000 in
/-- Both excluded instruments predict x. The score covariance has
nonzero off-diagonal entries although the instrument Gram is the identity. -/
theorem instrumentMoments :
    Q = 1 ∧ G = !![1,0; 0,1; 0,1] ∧ S = !![1,0,0; 0,1,1/2; 0,1/2,1] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,mean,cell,Z,Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G,mean,cell,Z,X] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S,mean,cell,Z,Real.sq_sqrt] <;> norm_num [div_pow]

set_option maxHeartbeats 1500000 in
/-- 2SLS uses Q⁻¹. Efficient GMM uses S⁻¹. Both weighted Grams are invertible.
Although the weights differ, the two population coefficient maps coincide. -/
theorem equalIVMaps :
    IsUnit Q.det ∧ IsUnit S.det ∧
    IsUnit (Gᵀ*Q⁻¹*G).det ∧ IsUnit (Gᵀ*S⁻¹*G).det ∧
    Q⁻¹ ≠ S⁻¹ ∧ optimalMap G Q = !![1,0,0; 0,1/2,1/2] ∧
    optimalMap G Q = optimalMap G S := by
  obtain ⟨q,g,s⟩ := instrumentMoments
  let W : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 0,4/3,-2/3; 0,-2/3,4/3]
  have ws : W*S = 1 := by
    rw [s]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have wi := Matrix.inv_eq_left_inv ws
  have qi : Q⁻¹ = 1 := by rw [q, inv_one]
  have lq : !![(1:ℝ),0; 0,1/2] * (Gᵀ*Q⁻¹*G) = 1 := by
    rw [qi,Matrix.mul_one,g]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have ls : !![(1:ℝ),0; 0,3/4] * (Gᵀ*S⁻¹*G) = 1 := by
    rw [wi,g]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  refine ⟨by simp [q], isUnit_det_of_left_inverse ws,
    isUnit_det_of_left_inverse lq, isUnit_det_of_left_inverse ls, ?_, ?_, ?_⟩
  · rw [qi,wi]
    intro h
    have := congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ => m 1 1) h
    norm_num [W, Matrix.one_apply] at this
  · rw [optimalMap, Matrix.inv_eq_left_inv lq, qi, Matrix.mul_one,g]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [optimalMap, optimalMap, Matrix.inv_eq_left_inv lq, Matrix.inv_eq_left_inv ls,
      qi, Matrix.mul_one, wi, g]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Equal asymptotic covariance for this heteroskedastic example.
The score sign convention cancels out of the variance. -/
theorem equalIVSandwich :
    optimalMap G Q * S * (optimalMap G Q)ᵀ = (Gᵀ*S⁻¹*G)⁻¹ := by
  obtain ⟨_,hs,_,hg,_,_,eq⟩ := equalIVMaps
  rw [eq, efficientGmmCovariance G S hs hg]

end
end EconometricsGuide.GmmEquality

namespace EconometricsGuide.Efficiency

/-- Chapter 11. R selects the difference moments. The optimal stacked
and difference fits have the same variance for a contrast exactly when
they put the same weights on the original moments for that contrast. -/
theorem systemContrastVarianceEquality {n d k : Type*} [Fintype n] [Fintype d] [Fintype k]
    [DecidableEq n] [DecidableEq d] [DecidableEq k]
    (D : Matrix n k ℝ) (S : Matrix n n ℝ) (R : Matrix d n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (pos : ∀ a : n → ℝ, a ≠ 0 → 0 < a ⬝ᵥ (S *ᵥ a)) :
    let F := R*D
    let V := R*S*Rᵀ
    IsUnit V.det → IsUnit (Fᵀ*V⁻¹*F).det → ∀ v : k → ℝ,
      v ⬝ᵥ (((Fᵀ*V⁻¹*F)⁻¹ - (Dᵀ*S⁻¹*D)⁻¹) *ᵥ v) = 0 ↔
        (optimalMap F V * R)ᵀ *ᵥ v = (optimalMap D S)ᵀ *ᵥ v := by
  intro F V hv hf v
  let B := optimalMap F V
  have left : (B*R)*D = 1 := by rw [Matrix.mul_assoc]; exact optimalLeftInverse F V hf
  have h := glsContrastVarianceEquality D S (B*R) hs hg symm pos left v
  have reduced : (B*R)*S*(B*R)ᵀ = B*V*Bᵀ := by
    simp only [V, transpose_mul, Matrix.mul_assoc]
  simpa only [reduced,B,efficientGmmCovariance F V hv hf,efficientGmmCovariance D S hs hg] using h

end EconometricsGuide.Efficiency
