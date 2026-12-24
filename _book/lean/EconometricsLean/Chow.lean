import EconometricsLean.OLS

open Matrix
open scoped Matrix

namespace EconometricsGuide.Chow
open EconometricsGuide.OLS

private theorem changeInSSR {n k : Type*} [Fintype n] [Fintype k]
    (X : Matrix n k ℝ) (y : n → ℝ) (b c : k → ℝ) (fit : ∀ a, ssr X y b ≤ ssr X y a) :
    ssr X y c - ssr X y b = (X *ᵥ (c-b)) ⬝ᵥ (X *ᵥ (c-b)) := by
  have hn := (minimizesSSR_iff_normal X y b).mp fit
  have h := ssr_step X y b (c-b) 1
  simp [hn, mulVec_sub, add_comm b] at h
  simpa [mulVec_sub] using sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

/-- For any common coefficient, in particular the pooled OLS coefficient,
the excess SSR over separate fits is the sum of two squared changes in fit. -/
theorem pooledSSRGap {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
    (X : Matrix n k ℝ) (Z : Matrix m k ℝ) (y : n → ℝ) (v : m → ℝ)
    (a b c : k → ℝ) (ha : ∀ d, ssr X y a ≤ ssr X y d)
    (hb : ∀ d, ssr Z v b ≤ ssr Z v d) :
    (ssr X y c + ssr Z v c) - (ssr X y a + ssr Z v b) =
      (X *ᵥ (c-a)) ⬝ᵥ (X *ᵥ (c-a)) + (Z *ᵥ (c-b)) ⬝ᵥ (Z *ᵥ (c-b)) := by
  linarith only [changeInSSR X y a c ha, changeInSSR Z v b c hb]

/-- Interacting the group indicator with every coefficient, including the
intercept, attains exactly the separate-regression minimum at (a,b-a). -/
theorem interactionFit {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
    (X : Matrix n k ℝ) (Z : Matrix m k ℝ) (y : n → ℝ) (v : m → ℝ)
    (a b : k → ℝ) (ha : ∀ d, ssr X y a ≤ ssr X y d)
    (hb : ∀ d, ssr Z v b ≤ ssr Z v d) (c d : k → ℝ) :
    ssr X y a + ssr Z v (a+(b-a)) ≤ ssr X y c + ssr Z v (c+d) := by
  simpa [add_comm a] using add_le_add (ha c) (hb (c+d))

end EconometricsGuide.Chow
