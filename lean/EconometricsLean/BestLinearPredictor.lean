import EconometricsLean.Population
import Mathlib.Analysis.InnerProductSpace.Projection

open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace EconometricsGuide.Population
variable {Ω k : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype k]

/-- Population normal equations in L². The L² inner product is the expectation of the product.
The infimum runs over the span of the regressors, including singular designs. -/
theorem blpNormal (Y : Lp ℝ 2 μ) (X : k → Lp ℝ 2 μ) (b : k → ℝ) :
    let S := Submodule.span ℝ (Set.range X)
    let fit := ∑ j, b j • X j
    (‖Y-fit‖ = ⨅ w : S, ‖Y - (w : Lp ℝ 2 μ)‖) ↔
    ∀ i, (∑ j, b j * inner (X j) (X i)) = inner Y (X i) := by
  intro S fit
  have member (i : k) : X i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have feasible : fit ∈ S := S.sum_mem (fun i _ => S.smul_mem _ (member i))
  refine (S.norm_eq_iInf_iff_real_inner_eq_zero (u := Y) feasible).trans ?_
  have coordinate (i : k) : inner (Y-fit) (X i) = (0:ℝ) ↔
      ∑ j, b j * inner (X j) (X i) = inner Y (X i) := by
    rw [inner_sub_left, sub_eq_zero, eq_comm]
    simp [fit, sum_inner, real_inner_smul_left]
  constructor
  · exact fun h i => (coordinate i).mp (h _ (member i))
  · intro h w hw
    refine Submodule.span_induction (p := fun v _ => inner (Y-fit) v = (0:ℝ)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i,rfl⟩
      exact (coordinate i).mpr (h i)
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      simp [inner_add_right, hx, hy]
    · intro r x _ hx
      simp [real_inner_smul_right, hx]

/-- Chapter 1, population coefficient formula. The L² Gram is E[XX']
and the right-hand side is E[XY]. -/
theorem blpCoefficient [DecidableEq k] (Y : Lp ℝ 2 μ) (X : k → Lp ℝ 2 μ)
    (b : k → ℝ) :
    let G : Matrix k k ℝ := Matrix.of fun i j => inner (X j) (X i)
    let q : k → ℝ := fun i => inner Y (X i)
    let S := Submodule.span ℝ (Set.range X)
    IsUnit G.det →
    ((‖Y - ∑ j, b j • X j‖ = ⨅ w : S, ‖Y - (w : Lp ℝ 2 μ)‖) ↔ b = G⁻¹.mulVec q) := by
  intro G q S h
  refine (blpNormal Y X b).trans ?_
  have coordinate : (∀ i, ∑ j, b j * inner (X j) (X i) = inner Y (X i)) ↔ G.mulVec b = q := by
    simp only [funext_iff, Matrix.mulVec, dotProduct, G, q, Matrix.of_apply, mul_comm]
  rw [coordinate]
  constructor
  · intro eq
    rw [← eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ h,Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

end EconometricsGuide.Population
