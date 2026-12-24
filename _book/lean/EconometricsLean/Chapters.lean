import EconometricsLean.OLS
import Mathlib.Analysis.SpecialFunctions.Exp

open Matrix
open scoped Matrix BigOperators

namespace EconometricsGuide
variable {ι B : Type*} [Fintype ι]

/-- Ch. 2, eq. 4. Fix a positive error variance while optimizing the coefficients. -/
theorem gaussianMLE_iff_leastSquares (S : B → ℝ) (b : B) (C v : ℝ) (hv : 0 < v) :
    (∀ c, C - S c / (2*v) ≤ C - S b / (2*v)) ↔ ∀ c, S b ≤ S c := by
  simp only [sub_le_sub_iff_left, div_le_div_iff_of_pos_right (by positivity : 0 < 2*v)]

/-- Ch. 3, eq. 7. Squaring the transformed residual gives inverse-variance weights. -/
theorem weightedSSR (y fit sd : ι → ℝ) (_positiveSD : ∀ i, 0 < sd i) :
    (∑ i, (y i / sd i - fit i / sd i)^2) = ∑ i, (y i-fit i)^2 / sd i^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_div, div_pow]

/-- Ch. 4, eq. 7a. One centered instrument and a nonzero sample first stage. -/
theorem iv_decomposition (x z u : ι → ℝ) (β : ℝ) (h : z ⬝ᵥ x ≠ 0) :
    (z ⬝ᵥ (β • x + u)) / (z ⬝ᵥ x) = β + (z ⬝ᵥ u)/(z ⬝ᵥ x) := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  field_simp

/-- Ch. 5. An exact moment root minimizes the GMM criterion for any PSD weight. -/
theorem exactMoment_minimizes (m : B → ι → ℝ) (W : Matrix ι ι ℝ)
    (psd : ∀ v, 0 ≤ v ⬝ᵥ (W *ᵥ v)) {b : B} (root : m b = 0) (c : B) :
    m b ⬝ᵥ (W *ᵥ m b) ≤ m c ⬝ᵥ (W *ᵥ m c) := by simpa [root] using psd (m c)

/-- Ch. 6, eqs. 5–6. Event identity with the censoring boundary included. -/
theorem tobit_zero (η u σ : ℝ) (h : 0 < σ) :
    max 0 (η + u) = 0 ↔ u/σ ≤ -η/σ := by
  rw [div_le_div_iff_of_pos_right h, max_eq_left_iff]
  constructor <;> intro ht <;> linarith

/-- Ch. 7, IIA. A common positive menu denominator cancels from the odds. -/
theorem multinomial_odds (a b total : ℝ) (ht : 0 < total) :
    (Real.exp a / total) / (Real.exp b / total) = Real.exp (a-b) := by
  rw [Real.exp_sub]
  field_simp [ht.ne', Real.exp_ne_zero]

/-- Ch. 8, eqs. 15–16. Excess zero mass is strict exactly when both factors are positive. -/
theorem zeroInflation (ψ p : ℝ) (hψ : 0 ≤ ψ) (_hp : p ≤ 1) :
    p < ψ + (1-ψ)*p ↔ 0 < ψ ∧ p < 1 := by
  have gap : ψ + (1-ψ)*p - p = ψ*(1-p) := by ring
  rw [← sub_pos, gap]
  rw [mul_pos_iff]
  constructor
  · rintro (⟨h, k⟩ | ⟨h, _⟩)
    · exact ⟨h, by linarith⟩
    · linarith
  · rintro ⟨h, k⟩
    exact Or.inl ⟨h, by linarith⟩

/-- Ch. 9, within transformation. Removing a unit mean eliminates a constant unit effect. -/
theorem within_contrast (x u : ι → ℝ) (α β : ℝ) (i : ι) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    (α + β*x i + u i) - (∑ t, (α + β*x t + u t))/(Fintype.card ι) =
    β*(x i - (∑ t, x t)/(Fintype.card ι)) + (u i - (∑ t, u t)/(Fintype.card ι)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- Ch. 10, proportional hazards. Compare at a time with positive baseline hazard. -/
theorem cox_hazardRatio (base η β : ℝ) (h : 0 < base) :
    (base * Real.exp (η+β))/(base * Real.exp η) = Real.exp β := by
  rw [Real.exp_add]
  field_simp [h.ne', Real.exp_ne_zero]
  ring

/-- Ch. 11, eqs. 5–6. Subtract adjacent dynamic-panel equations. -/
theorem dynamic_firstDifference (α γ β lag prev x xprev u uprev : ℝ) :
    (γ*lag + x*β + α + u) - (γ*prev + xprev*β + α + uprev) =
    γ*(lag-prev) + (x-xprev)*β + (u-uprev) := by ring

/-- Ch. 12, Rubin's scalar pooling rule. Equality with W characterizes B = 0. -/
theorem rubin_noInflation (W between : ℝ) (M : ℕ) (_hM : 1 < M) :
    W + (1 + 1/(M:ℝ))*between = W ↔ between = 0 := by
  have h : 0 < 1 + 1/(M:ℝ) := by positivity
  constructor
  · intro eq
    exact (mul_eq_zero.mp (by linarith : (1 + 1/(M:ℝ))*between = 0)).resolve_left h.ne'
  · rintro rfl
    ring

/-- Ch. 13, eq. square. Orthogonality to the fitted component normalizes effect weights. -/
theorem effectWeight_sum (v d : ι → ℝ) (h : d ⬝ᵥ (v-d) = 0) :
    d ⬝ᵥ v = d ⬝ᵥ d := by rwa [dotProduct_sub, sub_eq_zero] at h

/-- Ch. 14, eq. omega. Individual outcome weights recover the FWL slope. -/
theorem outcomeWeight_slope (d y : ι → ℝ) (_identified : d ⬝ᵥ d ≠ 0) :
    (∑ i, (d i/(d ⬝ᵥ d))*y i) = (d ⬝ᵥ y)/(d ⬝ᵥ d) := by
  change _ = (∑ i, d i*y i)/(d ⬝ᵥ d)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

end EconometricsGuide
