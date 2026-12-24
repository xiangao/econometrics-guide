import Mathlib
namespace EconometricsGuide.OLS
/-- Ch. 1, eq. 20. Take y₀ = 0 and true intercept and slope zero.
The two subsequent observations are independent fair signs, so the four
paths are equiprobable. With two observations and an intercept, the
estimated slope is (y₂-y₁)/y₁. Its exact expectation is -1. -/
theorem twoPeriodBias :
    let shock : Bool → ℚ := fun b => if b then 1 else -1
    let slope := fun (a b : Bool) => (shock b-shock a)/shock a
    ((∑ a : Bool, ∑ b : Bool, slope a b)/4 = -1) ∧
    (∀ a b : Bool, shock a + slope a b * shock a = shock b) := by
  decide +kernel
end EconometricsGuide.OLS
