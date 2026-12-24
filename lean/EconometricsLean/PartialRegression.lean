import EconometricsLean.OLS

open Matrix
open scoped Matrix
namespace EconometricsGuide.PartialRegression
variable {n k : Type*} [Fintype n] [Fintype k]

/-- Chapters 13–14. Residualize treatment on the controls. Both orthogonality
conditions in FWL follow from their respective normal equations. -/
theorem fwl (X : Matrix n k ℝ) (y v : n → ℝ) (π γ : k → ℝ) (b : ℝ)
    (first : ∀ a, OLS.ssr X v π ≤ OLS.ssr X v a)
    (jointX : Xᵀ *ᵥ (y - (b • v + X *ᵥ γ)) = 0)
    (jointV : v ⬝ᵥ (y - (b • v + X *ᵥ γ)) = 0)
    (identified : (v - X *ᵥ π) ⬝ᵥ (v - X *ᵥ π) ≠ 0) :
    b = ((v - X *ᵥ π) ⬝ᵥ y) / ((v - X *ᵥ π) ⬝ᵥ (v - X *ᵥ π)) := by
  let d := v - X *ᵥ π
  let e := y - (b • v + X *ᵥ γ)
  have dn : Xᵀ *ᵥ d = 0 := by
    rw [show d = v - X *ᵥ π from rfl, mulVec_sub, (OLS.minimizesSSR_iff_normal ..).1 first, sub_self]
  have orth (z : n → ℝ) (h : Xᵀ *ᵥ z = 0) (a : k → ℝ) : z ⬝ᵥ (X *ᵥ a) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
  have de : d ⬝ᵥ e = 0 := by
    rw [show d = v - X *ᵥ π from rfl, sub_dotProduct, dotProduct_comm (X *ᵥ π),
      orth e jointX, jointV, sub_zero]
  have dv : d ⬝ᵥ d = d ⬝ᵥ v := by
    change d ⬝ᵥ (v - X *ᵥ π) = _
    rw [dotProduct_sub, orth d dn, sub_zero]
  change b = (d ⬝ᵥ y)/(d ⬝ᵥ d)
  apply (eq_div_iff identified).2
  rw [dv]
  change d ⬝ᵥ (y - (b • v + X *ᵥ γ)) = 0 at de
  rw [dotProduct_sub, dotProduct_add, dotProduct_smul, orth d dn, add_zero, smul_eq_mul] at de
  linarith

/-- Heterogeneous coefficient decomposition (eq-weff), conditional on
the sample; the final term is its realized error contribution. -/
theorem effectDecomposition (v d β controls u : n → ℝ)
    (orth : d ⬝ᵥ controls = 0) (norm : d ⬝ᵥ v = d ⬝ᵥ d) :
    (d ⬝ᵥ (β*v + controls + u))/(d ⬝ᵥ d) =
    (∑ i, (d i*v i)*β i)/(∑ i, d i*v i) + (d ⬝ᵥ u)/(d ⬝ᵥ d) := by
  rw [dotProduct_add, dotProduct_add, orth, add_zero, add_div]
  change _ = _ / (d ⬝ᵥ v) + _
  rw [norm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.mul_apply]; ring

/-- In a binary-treatment stratum with n₁ treated and n₀ untreated,
the residual sum of squares is n p(1-p). -/
theorem overlap (treated untreated : ℝ) (h : treated + untreated ≠ 0) :
    let p := treated/(treated+untreated)
    treated*(1-p)^2 + untreated*(0-p)^2 = (treated+untreated)*p*(1-p) := by
  dsimp
  field_simp
  ring

/-- Outcome weights balance every included control. If X includes the
constant this includes zero total weight. -/
theorem controlBalance (X : Matrix n k ℝ) (v : n → ℝ) (π a : k → ℝ)
    (h : ∀ b, OLS.ssr X v π ≤ OLS.ssr X v b) :
    let d := v - X *ᵥ π
    (d ⬝ᵥ (X *ᵥ a))/(d ⬝ᵥ d) = 0 := by
  dsimp
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, (OLS.minimizesSSR_iff_normal ..).1 h]
  simp

end EconometricsGuide.PartialRegression

namespace EconometricsGuide.PartialRegression
/-- With an intercept in the control space, shifting treatment by c shifts
the fitted value by c. The resulting residual-weight adjustment sums to zero. -/
theorem effectWeightOrigin {n k : Type*} [Fintype n] [Fintype k]
    (X : Matrix n k ℝ) (v : n → ℝ) (π intercept : k → ℝ) (c : ℝ)
    (oneColumn : X *ᵥ intercept = fun _ => 1)
    (normal : Xᵀ *ᵥ (v-X *ᵥ π) = 0) :
    let d := v-X *ᵥ π
    let shifted := fun i => v i+c
    shifted - X *ᵥ (π+c • intercept) = d ∧
      (∀ i, d i*shifted i = d i*v i+c*d i) ∧
      (∑ i, d i*shifted i) = ∑ i, d i*v i := by
  intro d shifted
  have total : ∑ i, d i = 0 := by
    have h : d ⬝ᵥ (X *ᵥ intercept) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show Xᵀ *ᵥ d = 0 from normal, zero_dotProduct]
    simpa [oneColumn,dotProduct] using h
  have point i : d i*shifted i = d i*v i+c*d i := by dsimp [shifted]; ring
  refine ⟨?_, point, ?_⟩
  · rw [mulVec_add, mulVec_smul, oneColumn]
    ext i
    simp [shifted,d]
  · simp_rw [point]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, total, mul_zero, add_zero]
end EconometricsGuide.PartialRegression

namespace EconometricsGuide.PartialRegression
/-- Chapter 13, effect weights. The signed and squared-residual weighted
effects agree when fitted treatment times the effect is in the control
space. The sample may contain negative signed weights. -/
theorem squaredResidualEffectWeights {n k : Type*} [Fintype n] [Fintype k]
    (X : Matrix n k ℝ) (v β : n → ℝ) (π a : k → ℝ)
    (fit : ∀ b, OLS.ssr X v π ≤ OLS.ssr X v b)
    (span : (X *ᵥ π)*β = X *ᵥ a) :
    let d := v - X *ᵥ π
    (∀ i, d i*v i = d i^2 + d i*(X *ᵥ π) i) ∧
      (∑ i, d i*v i*β i) = ∑ i, d i^2*β i ∧
      (∑ i, d i*v i) = ∑ i, d i^2 := by
  intro d
  have orth (b : k → ℝ) : d ⬝ᵥ (X *ᵥ b) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Xᵀ *ᵥ d = 0 by
      dsimp [d]; rw [mulVec_sub, (OLS.minimizesSSR_iff_normal ..).1 fit, sub_self], zero_dotProduct]
  have split i : d i*v i = d i^2 + d i*(X *ᵥ π) i := by simp only [d,Pi.sub_apply]; ring
  have weighted := orth a
  rw [← span] at weighted
  change (∑ i, d i*((X *ᵥ π) i*β i)) = 0 at weighted
  refine ⟨split, ?_, ?_⟩
  · simp_rw [split, add_mul, mul_assoc (d _) ((X *ᵥ π) _) (β _)]
    rw [Finset.sum_add_distrib, weighted, add_zero]
  · simp_rw [split]
    rw [Finset.sum_add_distrib, show (∑ i, d i*(X *ᵥ π) i) = 0 from orth π, add_zero]
end EconometricsGuide.PartialRegression

namespace EconometricsGuide.PartialRegression
open Finset
/-- Equations angrist-w and angrist, with individual outcomes in each arm.
The residualized sample slope is a weighted mean of the within-stratum
contrasts. Empty arms and empty strata contribute zero. -/
theorem saturatedBinarySampleSlope {S : Type*} [Fintype S]
    (n₁ n₀ : S → ℕ) (y₁ : (s : S) → Fin (n₁ s) → ℝ)
    (y₀ : (s : S) → Fin (n₀ s) → ℝ) :
    let p := fun s => (n₁ s : ℝ)/((n₁ s : ℝ)+n₀ s)
    let w := fun s => ((n₁ s : ℝ)+n₀ s)*p s*(1-p s)
    let gap := fun s => (∑ i, y₁ s i)/(n₁ s : ℝ) - (∑ i, y₀ s i)/(n₀ s : ℝ)
    (∑ s, ((∑ i, (1-p s)*y₁ s i) + ∑ i, (-p s)*y₀ s i)) /
      (∑ s, ((n₁ s : ℝ)*(1-p s)^2 + (n₀ s : ℝ)*(0-p s)^2)) =
      (∑ s, w s*gap s)/(∑ s, w s) := by
  intro p w gap
  congr 1
  · apply sum_congr rfl
    intro s _
    rw [← mul_sum, ← mul_sum]
    by_cases a : n₁ s = 0
    · have empty : IsEmpty (Fin (n₁ s)) := a ▸ Fin.isEmpty
      simp [p,w,gap,a]
    by_cases b : n₀ s = 0
    · have empty : IsEmpty (Fin (n₀ s)) := b ▸ Fin.isEmpty
      simp [p,w,gap,b,a]
    have pos : (0:ℝ) < n₁ s := by exact_mod_cast Nat.pos_of_ne_zero a
    have total : (n₁ s : ℝ)+n₀ s ≠ 0 := by positivity
    dsimp [p,w,gap]
    field_simp [total,a,b]
    <;> ring
  · apply sum_congr rfl
    intro s _
    by_cases h : (n₁ s : ℝ)+n₀ s = 0
    · have a : (n₁ s : ℝ) = 0 := by linarith [show (0:ℝ) ≤ n₀ s by positivity, show (0:ℝ) ≤ n₁ s by positivity]
      have b : (n₀ s : ℝ) = 0 := by linarith
      simp [w,p,a,b]
    exact overlap _ _ h
end EconometricsGuide.PartialRegression

namespace EconometricsGuide.PartialRegression
/-- With a treatment column and one intercept per stratum, all least-squares
minimizers have the same treatment slope exactly when some stratum contains
both arms. Unobserved strata do not affect the criterion. -/
theorem saturatedSlopeUnique {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (group : I → S) (treated : I → Bool) (y : I → ℝ) :
    let X : Matrix I (Option S) ℝ := fun i j => match j with
      | none => if treated i then 1 else 0
      | some s => if s = group i then 1 else 0
    (∀ b c, (∀ a, OLS.ssr X y b ≤ OLS.ssr X y a) →
      (∀ a, OLS.ssr X y c ≤ OLS.ssr X y a) → b none = c none) ↔
      ∃ i j, group i = group j ∧ treated i = true ∧ treated j = false := by
  classical
  intro X
  have pred (b : Option S → ℝ) i : (X *ᵥ b) i =
      (if treated i then b none else 0) + b (some (group i)) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,X,ite_mul]
  constructor
  · intro unique
    by_contra! noPair
    obtain ⟨b,hb⟩ := OLS.exists_minimizer X y
    let c : Option S → ℝ := fun j => match j with
      | none => b none + 1
      | some s => b (some s) - (if ∃ i, group i = s ∧ treated i = true then 1 else 0)
    have same : X *ᵥ c = X *ᵥ b := by
      funext i
      rw [pred,pred]
      cases h : treated i with
      | true =>
        have hit : ∃ j, group j = group i ∧ treated j = true := ⟨i,rfl,h⟩
        simp [c,hit]
      | false =>
        have miss : ¬ ∃ j, group j = group i ∧ treated j = true := by
          rintro ⟨j,g,t⟩
          simpa [h] using noPair j i g t
        simp [c,miss]
    have hc : ∀ a, OLS.ssr X y c ≤ OLS.ssr X y a := by simpa only [OLS.ssr,same] using hb
    have bad := unique b c hb hc
    change b none = b none + 1 at bad
    linarith
  · rintro ⟨i,j,g,hi,hj⟩ b c hb hc
    have eqn := OLS.fitted_unique X y hb hc
    have h₁ := congrFun eqn i
    have h₀ := congrFun eqn j
    simp only [pred,hi,hj,ite_true,ite_false,zero_add,g] at h₁ h₀
    simp at h₀
    linarith
end EconometricsGuide.PartialRegression
