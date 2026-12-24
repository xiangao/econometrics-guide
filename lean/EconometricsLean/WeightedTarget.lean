import Mathlib

namespace EconometricsGuide.WeightedTarget

private theorem uniformPolynomial (a b c d e : ℝ) :
    (∫ x in (-1:ℝ)..1, a + b*x + c*x^2 + d*x^3 + e*x^4)/2 = a+c/3+e/5 := by
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
  <;> ring

/-- The two population normal equations of the uniform-design example,
for a weight 1+sX and candidate intercept a and slope b. The conditional
mean of Y is X+X²-1/3. -/
theorem normalMoments (s a b : ℝ) :
    (∫ x in (-1:ℝ)..1, (1+s*x)*(x+x^2-1/3-a-b*x))/2 =
      -a+s*(1-b)/3 ∧
    (∫ x in (-1:ℝ)..1, x*(1+s*x)*(x+x^2-1/3-a-b*x))/2 =
      (1-b)/3 + s*(4/45-a/3) := by
  constructor
  · convert uniformPolynomial (-1/3-a) (1-b+s*(-1/3-a)) (1+s*(1-b)) s 0 using 1
    · congr 1; apply intervalIntegral.integral_congr; intro x _; ring
    · ring
  · convert uniformPolynomial 0 (-1/3-a) (1-b+s*(-1/3-a)) (1+s*(1-b)) s using 1
    · congr 1; apply intervalIntegral.integral_congr; intro x _; ring
    · ring

/-- The solutions of both normal equations are unique and differ for the
two weighting schemes in Chapter 3. -/
theorem projectionTargets (a b : ℝ) :
    let normal := fun s : ℝ =>
      (∫ x in (-1:ℝ)..1, (1+s*x)*(x+x^2-1/3-a-b*x))/2 = 0 ∧
      (∫ x in (-1:ℝ)..1, x*(1+s*x)*(x+x^2-1/3-a-b*x))/2 = 0
    (normal 0 ↔ a = 0 ∧ b = 1) ∧
    (normal (1/2) ↔ a = -4/165 ∧ b = 63/55) := by
  dsimp only
  rw [(normalMoments 0 a b).1, (normalMoments 0 a b).2,
    (normalMoments (1/2) a b).1, (normalMoments (1/2) a b).2]
  constructor <;> constructor
  all_goals rintro ⟨h₁,h₂⟩
  all_goals constructor <;> linarith

/-- Weighted covariance and regressor variance used in the chapter's slope
ratio. The weight integrates to one under the uniform design. -/
theorem weightedProjectionMoments :
    let E := fun (f : ℝ → ℝ) => (∫ x in (-1:ℝ)..1, (1+x/2)*f x)/2
    let μ := fun x : ℝ => x+x^2-1/3
    E (fun _ => 1) = 1 ∧ E (fun x => x*μ x) - E id * E μ = 7/20 ∧
      E (fun x => x^2) - (E id)^2 = 11/36 := by
  intro E μ
  have one : E (fun _ => 1) = 1 := by
    dsimp [E, μ]
    convert uniformPolynomial 1 (1/2) 0 0 0 using 1
    · congr 1; apply intervalIntegral.integral_congr; intro x _; ring
    · norm_num
  have mx : E id = 1/6 := by
    dsimp [E, μ]
    convert uniformPolynomial 0 1 (1/2) 0 0 using 1
    · congr 1; apply intervalIntegral.integral_congr; intro x _; ring
    · norm_num
  have xx : E (fun x => x^2) = 1/3 := by
    dsimp [E, μ]
    convert uniformPolynomial 0 0 1 (1/2) 0 using 1
    · congr 1; apply intervalIntegral.integral_congr; intro x _; ring
    · norm_num
  have my : E μ = 1/6 := by
    dsimp [E, μ]
    convert (normalMoments (1/2) 0 0).1 using 1
    · congr 1; apply intervalIntegral.integral_congr; intro x _; ring
    · norm_num
  have xy : E (fun x => x*μ x) = 17/45 := by
    dsimp [E, μ]
    convert (normalMoments (1/2) 0 0).2 using 1
    · congr 1; apply intervalIntegral.integral_congr; intro x _; ring
    · norm_num
  rw [one, mx, xx, my, xy]
  norm_num

end EconometricsGuide.WeightedTarget
