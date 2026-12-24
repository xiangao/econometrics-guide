import Mathlib.Analysis.Calculus.LocalExtr.Basic
import EconometricsLean.LinearEstimators
import EconometricsLean.Linearization

open Matrix
open scoped Matrix
namespace EconometricsGuide.Moments
variable {n k l : Type*} [Fintype n] [Fintype k] [Fintype l]

/-- Chapters 3–5. If precision is W'W, the GLS or linear GMM
criterion is Euclidean least squares on the transformed equations. -/
theorem transformedCriterion (W : Matrix l n ℝ) (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ) :
    let e := y - X *ᵥ b
    e ⬝ᵥ ((Wᵀ * W) *ᵥ e) = OLS.ssr (W*X) (W *ᵥ y) b := by
  dsimp only
  simp only [OLS.ssr, ← mulVec_mulVec, ← mulVec_sub]
  rw [dotProduct_mulVec, vecMul_transpose]

/-- Ch. 3. A nonsingular transformed Gram identifies the GLS solution. -/
theorem glsSolution [DecidableEq k] (W : Matrix l n ℝ) (X : Matrix n k ℝ) (y : n → ℝ)
    (h : IsUnit ((W*X)ᵀ * (W*X)).det) (b : k → ℝ) :
    let estimate := LinearEstimators.leftInverse (W*X) *ᵥ (W *ᵥ y)
    let loss := fun c => (y-X *ᵥ c) ⬝ᵥ ((Wᵀ*W) *ᵥ (y-X *ᵥ c))
    loss estimate ≤ loss b := by
  dsimp only
  rw [transformedCriterion, transformedCriterion]
  exact LinearEstimators.formula_minimizes _ h _ _

/-- Chs. 4–5. With as many instruments as regressors, the IV estimator
sets all sample moments to zero. -/
theorem exactlyIdentifiedIV [DecidableEq k] (Z X : Matrix n k ℝ) (y : n → ℝ)
    (h : IsUnit (Zᵀ*X).det) :
    Zᵀ *ᵥ (y - X *ᵥ ((Zᵀ*X)⁻¹ *ᵥ (Zᵀ *ᵥ y))) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec, sub_self]

/-- Ch. 5. Estimated linear moments yield the GMM normal equations, with
the weight expressed by its square-root factor. -/
theorem linearGMM (W : Matrix l l ℝ) (Z : Matrix n l ℝ) (X : Matrix n k ℝ)
    (y : n → ℝ) (b : k → ℝ) :
    let A := W * Zᵀ * X
    let z := (W * Zᵀ) *ᵥ y
    (∀ c, OLS.ssr A z b ≤ OLS.ssr A z c) ↔ Aᵀ *ᵥ (z - A *ᵥ b) = 0 := by
  dsimp only
  rw [OLS.minimizesSSR_iff_normal, mulVec_sub, sub_eq_zero, eq_comm]

/-- Chapter 5. Changing the weight acts on the moments left over from
the first fit. Both weights may depend on the same sample. -/
theorem twoStepUpdate (D : Matrix l k ℝ) (m : l → ℝ) (W V : Matrix l l ℝ)
    (a b : k → ℝ) (ha : (Dᵀ*W) *ᵥ (m-D *ᵥ a) = 0)
    (hb : (Dᵀ*V) *ᵥ (m-D *ᵥ b) = 0) :
    (Dᵀ*V*D) *ᵥ (b-a) = (Dᵀ*(V-W)) *ᵥ (m-D *ᵥ a) := by
  have eq := sub_eq_zero.mp (by simpa only [mulVec_sub] using hb :
    (Dᵀ*V) *ᵥ m - (Dᵀ*V) *ᵥ (D *ᵥ b) = 0)
  rw [Matrix.mul_sub, sub_mulVec, ha, sub_zero, mulVec_sub, ← mulVec_mulVec,
    mulVec_sub, eq, ← mulVec_mulVec]
  simp only [← mulVec_mulVec]

/-- Explicit second-step coefficient change under an invertible updated
Gram matrix, including the case of a zero first-step moment residual. -/
theorem twoStepCoefficient [DecidableEq k] (D : Matrix l k ℝ) (m : l → ℝ)
    (W V : Matrix l l ℝ) (a b : k → ℝ) (hg : IsUnit (Dᵀ*V*D).det)
    (ha : (Dᵀ*W) *ᵥ (m-D *ᵥ a) = 0) (hb : (Dᵀ*V) *ᵥ (m-D *ᵥ b) = 0) :
    b = a + (Dᵀ*V*D)⁻¹ *ᵥ ((Dᵀ*(V-W)) *ᵥ (m-D *ᵥ a)) := by
  rw [← twoStepUpdate D m W V a b ha hb, mulVec_mulVec, nonsing_inv_mul _ hg,
    one_mulVec]
  abel

/-- For a differentiable parameter path, let m be the moment vector
after applying a fixed square-root weight. At an interior local minimum
its directional derivative is orthogonal to the transformed moments. -/
theorem nonlinearScore (m : l → ℝ → ℝ) (g : l → ℝ) (t : ℝ)
    (diff : ∀ i, HasDerivAt (m i) (g i) t)
    (opt : IsLocalMin (fun s => ∑ i, m i s * m i s) t) :
    ∑ i, m i t * g i = 0 := by
  have der := HasDerivAt.sum (u := Finset.univ) (fun i _ => (diff i).mul (diff i))
  have zero := opt.hasDerivAt_eq_zero der
  simp only [Finset.sum_add_distrib, mul_comm (g _) (m _ t)] at zero
  linarith

/-- A local minimizer of the weighted criterion satisfies the vector normal
equations when the transformed moments have the indicated coordinate derivatives. -/
theorem nonlinearNormalEquations (m : (k → ℝ) → l → ℝ) (b : k → ℝ)
    (C : Matrix n l ℝ) (J : Matrix l k ℝ)
    (path : k → ℝ → (k → ℝ)) (base : ∀ j, path j 0 = b)
    (cont : ∀ j, ContinuousAt (path j) 0)
    (diff : ∀ j i, HasDerivAt (fun t => (C *ᵥ m (path j t)) i) ((C * J) i j) 0)
    (opt : IsLocalMin (fun x => ∑ i, (C *ᵥ m x) i * (C *ᵥ m x) i) b) :
    (Jᵀ * (Cᵀ * C)) *ᵥ m b = 0 := by
  have score : (C * J)ᵀ *ᵥ (C *ᵥ m b) = 0 := by
    funext j
    have minimum := opt
    rw [← base j] at minimum
    have h := nonlinearScore (fun i t => (C *ᵥ m (path j t)) i) _ 0
      (diff j) (minimum.comp_continuous (cont j))
    simpa [mulVec, dotProduct, base, mul_comm] using h
  simpa only [transpose_mul, mulVec_mulVec, Matrix.mul_assoc] using score

/-- The chapter's scalar example classifies the whole minimizer set even
for a negative sample mean, where the moment equation has no solution. -/
theorem squareMomentMinimizers (y θ w : ℝ) (hw : 0 < w) :
    (∀ b : ℝ, w*(y-θ^2)^2 ≤ w*(y-b^2)^2) ↔ θ^2 = max y 0 := by
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy]
    constructor
    · intro opt
      have h := (le_of_mul_le_mul_left (opt (Real.sqrt y)) hw)
      rw [Real.sq_sqrt hy, sub_self] at h
      nlinarith [sq_nonneg (y-θ^2)]
    · intro eq b
      rw [eq, sub_self]
      simpa using mul_nonneg hw.le (sq_nonneg (y-b^2))
  · rw [max_eq_right (le_of_not_ge hy)]
    constructor
    · intro opt
      have h := le_of_mul_le_mul_left (opt 0) hw
      apply le_antisymm _ (sq_nonneg θ)
      by_contra! hp
      nlinarith [mul_pos (neg_pos.mpr (lt_of_not_ge hy)) hp, sq_nonneg (θ^2)]
    · intro eq b
      apply mul_le_mul_of_nonneg_left _ hw.le
      rw [eq, sub_zero]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) (sq_nonneg b), sq_nonneg (b^2)]

/-- Exact nonlinear GMM coefficient representation. The fitted moment
Jacobian J enters the first-order condition, while B is the integrated
Jacobian in the moment expansion between target and estimate. -/
theorem nonlinearGmmExpansion [DecidableEq k] (J B : Matrix l k ℝ) (W : Matrix l l ℝ)
    (atTarget atFit : l → ℝ) (error : k → ℝ)
    (expand : atFit = atTarget + B *ᵥ error)
    (stationary : (Jᵀ * W) *ᵥ atFit = 0)
    (rank : IsUnit (Jᵀ * W * B).det) :
    error = -((Jᵀ * W * B)⁻¹ *ᵥ ((Jᵀ * W) *ᵥ atTarget)) := by
  rw [expand, mulVec_add, mulVec_mulVec] at stationary
  have eq : (Jᵀ * W * B) *ᵥ error = -((Jᵀ * W) *ᵥ atTarget) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact stationary
  have lhs := congrArg (fun v => (Jᵀ * W * B)⁻¹ *ᵥ v) eq
  simpa only [mulVec_mulVec, nonsing_inv_mul _ rank, one_mulVec, mulVec_neg] using lhs

/-- Chapter 5. Exact coefficient representation at a local minimum with fixed
square-root weight C. The moment Jacobian may be rectangular. -/
theorem localGmmRepresentation [DecidableEq k] (m : (k → ℝ) → l → ℝ)
    (a b : k → ℝ) (C : Matrix n l ℝ) (J : ℝ → Matrix l k ℝ)
    (segment : ∀ i t, t ∈ Set.uIcc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ => m (a + s • (b-a)) i) ((J t *ᵥ (b-a)) i) t)
    (smooth : ∀ i j, ContinuousOn (fun t => J t i j) (Set.uIcc (0 : ℝ) 1))
    (path : k → ℝ → (k → ℝ)) (base : ∀ j, path j 0 = b)
    (cont : ∀ j, ContinuousAt (path j) 0)
    (diff : ∀ j i, HasDerivAt (fun t => (C *ᵥ m (path j t)) i) ((C * J 1) i j) 0)
    (opt : IsLocalMin (fun x => ∑ i, (C *ᵥ m x) i * (C *ᵥ m x) i) b) :
    let A := (J 1)ᵀ * (Cᵀ * C)
    let B := Matrix.of fun i j => ∫ t in (0 : ℝ)..1, J t i j
    IsUnit (A * B).det → b-a = -((A * B)⁻¹ *ᵥ (A *ᵥ m a)) := by
  intro A B rank
  apply nonlinearGmmExpansion (J 1) B (Cᵀ * C) (m a) (m b) (b-a) _ _ rank
  · have h := Linearization.integratedScore m a b J segment smooth
    rw [← h, add_comm, sub_add_cancel]
  · exact nonlinearNormalEquations m b C (J 1) path base cont diff opt

/-- Chapter 5. The fitted linear moment residual is unchanged by a shared
violation exactly when the shift can be absorbed by changing coefficients.
Any J statistic using the same quadratic weight is then unchanged. -/
theorem sharedViolation (D : Matrix l k ℝ) (A : Matrix k l ℝ) [DecidableEq k]
    (leftInv : A * D = 1) (m shift : l → ℝ) :
    let residual := fun v => v - D *ᵥ (A *ᵥ v)
    residual (m + shift) = residual m ↔ ∃ b, shift = D *ᵥ b := by
  intro residual
  constructor
  · intro same
    refine ⟨A *ᵥ shift, ?_⟩
    dsimp only [residual] at same
    rw [mulVec_add, mulVec_add] at same
    exact sub_eq_zero.mp (by calc
      shift - D *ᵥ (A *ᵥ shift) =
        (m + shift - (D *ᵥ (A *ᵥ m) + D *ᵥ (A *ᵥ shift))) - (m - D *ᵥ (A *ᵥ m)) := by abel
      _ = 0 := sub_eq_zero.mpr same)
  · rintro ⟨b, rfl⟩
    dsimp only [residual]
    rw [mulVec_add, mulVec_mulVec b A D, leftInv, one_mulVec, mulVec_add]
    abel

end EconometricsGuide.Moments

namespace EconometricsGuide.Moments
/-- If an exact moment root exists, a positive definite weight selects
precisely the roots, even when there are multiple roots or extra moments. -/
theorem minimizesGMM_iff_root {Θ I : Type*} [Fintype I] (m : Θ → I → ℝ)
    (W : Matrix I I ℝ) (strict : ∀ v : I → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (W *ᵥ v))
    (existsRoot : ∃ θ, m θ = 0) (θ : Θ) :
    (∀ t, m θ ⬝ᵥ (W *ᵥ m θ) ≤ m t ⬝ᵥ (W *ᵥ m t)) ↔ m θ = 0 := by
  obtain ⟨t, ht⟩ := existsRoot
  constructor
  · intro best
    by_contra nonzero
    have bound := best t
    exact (not_le_of_gt (strict _ nonzero)) (by simpa [ht] using bound)
  · intro root t
    by_cases ht : m t = 0
    · simp [ht,root]
    · simpa [root] using (strict _ ht).le
end EconometricsGuide.Moments

namespace EconometricsGuide.Moments
/-- Equation 13. With the instrument Gram inverse as moment weight, the
GMM quadratic equals the 2SLS projection quadratic for every residual. -/
theorem instrumentProjectionCriterion {n l : Type*} [Fintype n] [Fintype l] [DecidableEq l]
    (Z : Matrix n l ℝ) (u : n → ℝ) :
    (Zᵀ *ᵥ u) ⬝ᵥ ((Zᵀ*Z)⁻¹ *ᵥ (Zᵀ *ᵥ u)) =
    u ⬝ᵥ ((Z*(Zᵀ*Z)⁻¹*Zᵀ) *ᵥ u) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Z, mulVec_transpose]
end EconometricsGuide.Moments
open Matrix Finset
open scoped Matrix
namespace EconometricsGuide.Moments
/-- Equations 31–32 characterize the entire OLS solution set, including
samples in which the intercept and regressor are collinear. -/
theorem sampleRegressionMoments {n : Type*} [Fintype n] [Nonempty n]
    (x y : n → ℝ) (a b : ℝ) :
    let X : Matrix n (Fin 2) ℝ := fun i => ![1,x i]
    let e := fun i => y i-a-b*x i
    (∀ c, OLS.ssr X y ![a,b] ≤ OLS.ssr X y c) ↔
      (∑ i, e i)/(Fintype.card n:ℝ) = 0 ∧ (∑ i, x i*e i)/(Fintype.card n:ℝ) = 0 := by
  intro X e
  rw [OLS.minimizesSSR_iff_normal]
  have den : (Fintype.card n:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [div_eq_zero_iff, den, or_false]
  have resid : y-X *ᵥ ![a,b] = e := by
    ext i
    simp [X,e,mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [eq_comm, ← sub_eq_zero, ← mulVec_sub, resid]
  have eq0 : (Xᵀ *ᵥ e) 0 = ∑ i, e i := by simp [X,mulVec,dotProduct]
  have eq1 : (Xᵀ *ᵥ e) 1 = ∑ i, x i*e i := by simp [X,mulVec,dotProduct]
  constructor
  · intro h
    exact ⟨eq0.symm.trans (congrFun h 0),eq1.symm.trans (congrFun h 1)⟩
  · rintro ⟨h₀,h₁⟩
    ext j
    fin_cases j
    · exact eq0.trans h₀
    · exact eq1.trans h₁
end EconometricsGuide.Moments

namespace EconometricsGuide.Moments
/-- Chapter 5's nonlinear moment y−θ². For every real sample mean and
positive scalar weight the GMM minimizers have θ² = max(y,0).
A negative mean gives a unique minimizer with nonzero moment. -/
theorem quadraticMomentMinimizers (y w θ : ℝ) (hw : 0 < w) :
    (∀ t : ℝ, w*(y-θ^2)^2 ≤ w*(y-t^2)^2) ↔ θ^2 = max y 0 := by
  simp only [mul_le_mul_left hw]
  by_cases pos : 0 ≤ y
  · rw [max_eq_left pos]
    constructor
    · intro best
      have h := best (Real.sqrt y)
      rw [Real.sq_sqrt pos, sub_self, zero_pow (by decide : 2 ≠ 0)] at h
      have z := le_antisymm h (sq_nonneg _)
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp z)).symm
    · intro h t
      rw [h,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  · rw [max_eq_right (le_of_not_ge pos)]
    constructor
    · intro best
      have h := best 0
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at h
      by_contra ne
      have strict := mul_neg_of_neg_of_pos (lt_of_not_ge pos) (lt_of_le_of_ne (sq_nonneg θ) (Ne.symm ne))
      nlinarith [sq_nonneg (θ^2)]
    · intro h t
      rw [h, sub_zero]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) (sq_nonneg t), sq_nonneg (t^2)]
end EconometricsGuide.Moments

namespace EconometricsGuide.Moments
/-- If an exact root exists, a factored positive-semidefinite criterion
selects precisely those parameters whose moment lies in the factor's
kernel. An injective factor therefore preserves all and only exact roots. -/
theorem exactGmmMinimizers {Θ K L : Type*} [Fintype K] [Fintype L]
    (m : Θ → K → ℝ) (A : Matrix L K ℝ) (root θ : Θ) (zero : m root = 0) :
    let loss := fun t => (A *ᵥ m t) ⬝ᵥ (A *ᵥ m t)
    (∀ t, loss θ ≤ loss t) ↔ A *ᵥ m θ = 0 := by
  intro loss
  constructor
  · intro best
    have bound := best root
    simp only [loss,zero,mulVec_zero,zero_dotProduct] at bound
    exact dotProduct_self_eq_zero.mp (le_antisymm bound (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  · intro h t
    simp only [loss,h,zero_dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
end EconometricsGuide.Moments
