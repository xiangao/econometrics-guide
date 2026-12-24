import Mathlib
open Matrix MeasureTheory Finset
open scoped Matrix
namespace EconometricsGuide.Covariance
variable {Ω k n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype n]

/-- Chs. 2, 3 and 5. Second moments of any deterministic linear map of
a random vector. For centered u these are the covariance entries. -/
theorem sandwichEntry (A : Matrix k n ℝ) (u : n → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun ω => u i ω*u j ω) μ) (s t : k) :
    let S : Matrix n n ℝ := Matrix.of fun i j => ∫ ω, u i ω*u j ω ∂μ
    (∫ ω, (A *ᵥ (fun i => u i ω)) s * (A *ᵥ (fun i => u i ω)) t ∂μ) =
      (A*S*Aᵀ) s t := by
  intro S
  let term := fun i j ω => (A s i * A t j)*(u i ω*u j ω)
  have hi (i j : n) : Integrable (term i j) μ := (hint i j).const_mul _
  have expand (ω : Ω) : (A *ᵥ (fun i => u i ω)) s * (A *ᵥ (fun i => u i ω)) t =
      ∑ i, ∑ j, term i j ω := by
    simp only [mulVec,dotProduct,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [term];ring
  simp_rw [expand]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j), term,integral_const_mul]
  rw [sum_comm]
  simp only [Matrix.mul_apply, sum_mul, transpose_apply, S, Matrix.of_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end EconometricsGuide.Covariance
