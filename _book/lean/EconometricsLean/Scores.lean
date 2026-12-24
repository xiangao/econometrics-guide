import EconometricsLean.OLS
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
open Matrix
open scoped Matrix InnerProductSpace
namespace EconometricsGuide.OLS
variable {n k : Type*} [Fintype n] [Fintype k]

/-- Eq. 3. The derivative of SSR along a coefficient direction. -/
theorem directionalScore (X : Matrix n k ℝ) (y : n → ℝ) (b d : k → ℝ) :
    HasDerivAt (fun t : ℝ => ssr X y (b+t • d))
      (-2*((Xᵀ *ᵥ (y-X *ᵥ b)) ⬝ᵥ d)) 0 := by
  simp_rw [ssr_step]
  have linear := ((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const
    ((Xᵀ *ᵥ (y-X *ᵥ b)) ⬝ᵥ d)
  have quadratic := (hasDerivAt_pow 2 (0:ℝ)).mul_const ((X *ᵥ d) ⬝ᵥ (X *ᵥ d))
  convert ((hasDerivAt_const (0:ℝ) (ssr X y b)).sub linear).add quadratic using 1
  simp

/-- Population version in the real L² geometry. The derivative in the
direction of an individual regressor is minus twice its residual moment. -/
theorem populationScore {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y fit d : H) :
    HasDerivAt (fun t : ℝ => ‖Y-(fit+t • d)‖^2) (-2*inner (Y-fit) d) 0 := by
  have id (t : ℝ) : ‖Y-(fit+t • d)‖^2 =
      ‖Y-fit‖^2 - 2*t*inner (Y-fit) d + t^2*‖d‖^2 := by
    rw [← sub_sub,norm_sub_sq_real,real_inner_smul_right,norm_smul, mul_pow, Real.norm_eq_abs,sq_abs]
    ring
  simp_rw [id]
  have hl := ((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (inner (Y-fit) d : ℝ)
  convert ((hasDerivAt_const (0:ℝ) (‖Y-fit‖^2)).sub hl).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (‖d‖^2)) using 1
  simp

end EconometricsGuide.OLS
