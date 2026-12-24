import Mathlib
import EconometricsLean.OLS
import EconometricsLean.Population
import EconometricsLean.SerialGLS
open Matrix Finset
open scoped Matrix
namespace EconometricsGuide.OutcomeWeights
variable {n t : Type*} [Fintype n] [DecidableEq n] [Fintype t]

/-- If weighted treated and control masses each sum to one, their
signed contrast sums to zero and integrates the treatment indicator to one.
The same identity applies to the post and pre period weights. -/
theorem syntheticDiDMarginNormalization {I : Type*} [Fintype I] (w : I → ℝ)
    (treated : I → Bool) (treatedMass : (∑ i, if treated i then w i else 0) = 1)
    (controlMass : (∑ i, if treated i then 0 else w i) = 1) :
    let d := fun i => if treated i then (1:ℝ) else 0
    let u := fun i => w i * (2*d i-1)
    (∑ i, u i) = 0 ∧ (∑ i, u i*d i) = 1 := by
  intro d u
  have signed (i : I) : u i = (if treated i then w i else 0) -
      (if treated i then 0 else w i) := by cases h : treated i <;> norm_num [u,d,h]
  have exposure (i : I) : u i*d i = if treated i then w i else 0 := by
    cases h : treated i <;> norm_num [u,d,h]
  constructor
  · simp_rw [signed, Finset.sum_sub_distrib, treatedMass, controlMass, sub_self]
  · simpa only [exposure] using treatedMass

/-- Equations 12–13. At a weighted least-squares minimum for the block
treatment dᵢ pₜ with unit and time effects, the treatment coefficient is
the rank-one outcome contrast. The signed margins have zero total and
unit exposure to their respective treatment indicators. -/
theorem syntheticDiDLeastSquares {I T : Type*} [Fintype I] [Fintype T]
    (Y : I → T → ℝ) (w d α : I → ℝ) (l p β : T → ℝ) (τ : ℝ) :
    let u := fun i => w i * (2*d i-1)
    let v := fun t => l t * (2*p t-1)
    let loss := fun (a : I → ℝ) (b : T → ℝ) (z : ℝ) =>
      ∑ i, ∑ t, w i*l t*(Y i t-a i-b t-z*d i*p t)^2
    (∑ i, u i) = 0 → (∑ t, v t) = 0 →
    (∑ i, u i*d i) = 1 → (∑ t, v t*p t) = 1 →
    (∀ a b z, loss α β τ ≤ loss a b z) →
    τ = ∑ i, ∑ t, u i*v t*Y i t := by
  intro u v loss hu hv hd hp best
  let r := fun i t => Y i t-α i-β t-τ*d i*p t
  let q := fun i t => (2*d i-1)*(2*p t-1)
  let curve := fun s : ℝ => ∑ i, ∑ t, w i*l t*(r i t-s*q i t)^2
  have opt : IsLocalMin curve 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (by simp)
    intro s _
    change curve 0 ≤ curve s
    have h := best (fun i => α i+s*(1-2*d i)) (fun t => β t-2*s*p t) (τ+4*s)
    convert h using 1
    · simp [curve, loss, r]
    · dsimp [curve, loss, r, q]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      ring
  have der : HasDerivAt curve (∑ i, ∑ t, (-2)*(u i*v t*r i t)) 0 := by
    apply HasDerivAt.sum
    intro i _
    apply HasDerivAt.sum
    intro t _
    have h := (((hasDerivAt_const (0:ℝ) (r i t)).sub
      ((hasDerivAt_id (0:ℝ)).mul_const (q i t))).pow 2).const_mul (w i*l t)
    convert h using 1
    dsimp [u,v,q]
    ring
  have normal := opt.hasDerivAt_eq_zero der
  simp_rw [← Finset.mul_sum] at normal
  have zero : (∑ i, ∑ t, u i*v t*r i t) = 0 := by linarith
  have row (i : I) (t : T) : u i*v t*r i t =
      u i*v t*Y i t - (u i*α i)*v t - u i*(v t*β t) - (τ*(u i*d i))*(v t*p t) := by
    dsimp [r]; ring
  simp_rw [row, Finset.sum_sub_distrib, ← Finset.mul_sum] at zero
  simp only [hv, hp, mul_zero, mul_one, Finset.sum_const_zero, sub_zero,
    ← Finset.sum_mul, hu, zero_mul, ← Finset.mul_sum, hd] at zero
  linarith

/-- Ch. 14. Linear outcome smoothers turn the AIPW score into T times Y.
The diagonal matrices are the inverse-propensity multipliers. -/
theorem aipw (S₁ S₀ : Matrix n n ℝ) (a b y : n → ℝ) :
    let T := S₁ - S₀ + diagonal a * (1-S₁) - diagonal b * (1-S₀)
    T *ᵥ y = S₁ *ᵥ y - S₀ *ᵥ y + a*(y-S₁ *ᵥ y) - b*(y-S₀ *ᵥ y) := by
  intro T
  simp only [T, sub_mulVec, add_mulVec, ← mulVec_mulVec,one_mulVec]
  funext i
  simp [mulVec_diagonal]

/-- Ch. 14. PLR normalization holds when the outcome smoother reproduces
the propensity fit on D. No idempotence is needed. -/
theorem plrNormalization (S : Matrix n n ℝ) (D e : n → ℝ)
    (matchFit : S *ᵥ D = e) (variation : (D-e) ⬝ᵥ (D-e) ≠ 0) :
    ((D-e) ⬝ᵥ ((1-S) *ᵥ D))/((D-e) ⬝ᵥ (D-e)) = 1 := by
  rw [sub_mulVec,one_mulVec,matchFit,div_self variation]

omit [DecidableEq n] in
/-- Ch. 14. The interaction in a block DiD is the product of the two
signed contrasts. Pure unit and time components cancel, leaving the factor imbalance. -/
theorem blockBias (u α f : n → ℝ) (v β g : t → ℝ)
    (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) :
    (∑ i, ∑ j, (u i*v j)*(α i+β j+f i*g j)) = (u ⬝ᵥ f)*(v ⬝ᵥ g) := by
  have term (i : n) (j : t) :
      (u i*v j)*(α i+β j+f i*g j) =
      (u i*α i)*v j + u i*(v j*β j) + (u i*f i)*(v j*g j) := by ring
  simp only [term, sum_add_distrib, ← mul_sum,hv,mul_zero,sum_const_zero,zero_add,
    ← sum_mul,hu,zero_mul,dotProduct]

omit [Fintype n] [DecidableEq n] in
/-- Negative or positive margins do not change the rank bound on block weights. -/
theorem blockRank [DecidableEq t] (u : n → ℝ) (v : t → ℝ) :
    Module.finrank ℝ (LinearMap.range (vecMulVec u v).mulVecLin) ≤ 1 := by
  classical
  have inc : LinearMap.range (vecMulVec u v).mulVecLin ≤ Submodule.span ℝ {u} := by
    rintro _ ⟨b,rfl⟩
    have eq : (vecMulVec u v).mulVecLin b = (v ⬝ᵥ b) • u := by
      ext i
      simp only [mulVecLin_apply, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm _ (u i), Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  exact (Submodule.finrank_mono inc).trans (by simpa using (finrank_span_le_card (R := ℝ) ({u} : Set (n → ℝ))))

omit [DecidableEq n] in
/-- Balanced-panel TWFE rank bound. Factor adoption into the unit-cohort
membership matrix and the cohort-time paths. Demeaning on both margins and
normalizing by the residual sum of squares cannot increase cohort rank. -/
theorem cohortRank {g : Type*} [Fintype g] (units : Matrix n g ℝ)
    (paths : Matrix g t ℝ) (left : Matrix n n ℝ) (right : Matrix t t ℝ) (a : ℝ) :
    (a • (left * (units*paths) * right)).rank ≤ Fintype.card g := by
  have eq : a • (left * (units*paths) * right) = (a • (left*units)) * (paths*right) := by
    simp [Matrix.mul_assoc]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Double-centred staggered treatment has exactly one rank per represented
adoption date if a never-treated unit is observed and the observed dates
bracket each adoption separately. Unit and time contrasts eliminate the
centering constants and recover the identity on cohorts. -/
theorem exactCohortRank {n t g : Type*} [Fintype n] [Fintype t] [Fintype g]
    [DecidableEq g] (U : Matrix n g ℝ) (S : Matrix g t ℝ)
    (rep : g → n) (never : n) (pre post : g → t)
    (member : ∀ i j, U (rep i) j = (1 : Matrix g g ℝ) i j)
    (untreated : ∀ j, U never j = 0)
    (jump : ∀ i j, S i (post j)-S i (pre j) = (1 : Matrix g g ℝ) i j)
    (meansU meansS : g → ℝ) (a : ℝ) (ha : a ≠ 0) :
    let A : Matrix n g ℝ := fun i j => U i j-meansU j
    let B : Matrix g t ℝ := fun j s => S j s-meansS j
    (a • (A*B)).rank = Fintype.card g := by
  classical
  intro A B
  let L : Matrix g n ℝ := fun j i => (if i = rep j then 1 else 0)-(if i = never then 1 else 0)
  let R : Matrix t g ℝ := fun s j => (if s = post j then 1 else 0)-(if s = pre j then 1 else 0)
  have left : L*A = 1 := by
    ext i j
    simp [Matrix.mul_apply,L,sub_mul,Finset.sum_sub_distrib,ite_mul,A,member,untreated]
  have right : B*R = 1 := by
    ext i j
    simpa [Matrix.mul_apply,R,mul_sub,Finset.sum_sub_distrib,mul_ite,B] using jump i j
  let W := a • (A*B)
  have recover : (a⁻¹ • L)*W*R = 1 := by
    simp [W,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ha,← Matrix.mul_assoc,left,right]
  have lo := (Matrix.rank_mul_le_left ((a⁻¹ • L)*W) R).trans (Matrix.rank_mul_le_right _ _)
  rw [recover, Matrix.rank_one] at lo
  apply le_antisymm _ lo
  change (a • (A*B)).rank ≤ _
  rw [← Matrix.smul_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Exact rank for an actual balanced panel of binary absorbing treatments.
Dates run from 0 through T. Cohort j starts at date 1 + date j, and none
of the represented dates coincide. Both centering matrices use sample means. -/
theorem staggeredAdoptionRank {n g : Type*} [Fintype n] [DecidableEq n] [Fintype g]
    [DecidableEq g] {T : ℕ} (group : n → Option g) (date : g → Fin T)
    (distinct : Function.Injective date) (rep : g → n) (never : n)
    (represented : ∀ j, group (rep j) = some j) (control : group never = none)
    (a : ℝ) (ha : a ≠ 0) :
    let U : Matrix n g ℝ := fun i j => if group i = some j then 1 else 0
    let S : Matrix g (Fin (T+1)) ℝ := fun j s => if (date j).val < s.val then 1 else 0
    let left : Matrix n n ℝ := (1 : Matrix n n ℝ) - Matrix.of (fun _ _ => 1/(Fintype.card n : ℝ))
    let right : Matrix (Fin (T+1)) (Fin (T+1)) ℝ := (1 : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) - Matrix.of (fun _ _ => (1:ℝ)/(T+1:ℕ))
    (a • (left*(U*S)*right)).rank = Fintype.card g := by
  intro U S left right
  have member (i j) : U (rep i) j = (1 : Matrix g g ℝ) i j := by
    simp [U,represented,Matrix.one_apply]
  have untreated (j) : U never j = 0 := by simp [U,control]
  have jump (i j) : S i (date j).succ-S i (date j).castSucc = (1 : Matrix g g ℝ) i j := by
    simp only [S,Fin.val_succ,Fin.coe_castSucc,Matrix.one_apply]
    by_cases h : i = j
    · subst j; simp
    have neq : (date i).val ≠ (date j).val := fun eqn => h (distinct (Fin.ext eqn))
    rcases lt_or_gt_of_ne neq with lt | gt
    · simp [h,lt,Nat.lt_succ_of_lt lt]
    · simp [h,not_lt_of_ge gt.le,show ¬ (date i).val < (date j).val+1 by omega]
  let mu := fun j => ∑ i, (1/(Fintype.card n : ℝ))*U i j
  let ms := fun j => ∑ s, S j s*((1:ℝ)/(T+1:ℕ))
  have l : left*U = fun i j => U i j-mu j := by
    dsimp only [left]
    rw [Matrix.sub_mul,Matrix.one_mul]
    rfl
  have r : S*right = fun j s => S j s-ms j := by
    dsimp only [right]
    rw [Matrix.mul_sub,Matrix.mul_one]
    rfl
  rw [← Matrix.mul_assoc left U S,Matrix.mul_assoc,l,r]
  exact exactCohortRank U S rep never _ _ member untreated jump mu ms a ha

/-- Positive residual sum of squares and exact rank for the normalized TWFE
outcome weights when at least one cohort adopts. -/
theorem normalizedStaggeredWeightRank {n g : Type*} [Fintype n] [DecidableEq n] [Fintype g]
    [DecidableEq g] [Nonempty g] {T : ℕ} (group : n → Option g) (date : g → Fin T)
    (distinct : Function.Injective date) (rep : g → n) (never : n)
    (represented : ∀ j, group (rep j) = some j) (control : group never = none) :
    let U : Matrix n g ℝ := fun i j => if group i = some j then 1 else 0
    let S : Matrix g (Fin (T+1)) ℝ := fun j s => if (date j).val < s.val then 1 else 0
    let left : Matrix n n ℝ := (1 : Matrix n n ℝ) - Matrix.of (fun _ _ => 1/(Fintype.card n : ℝ))
    let right : Matrix (Fin (T+1)) (Fin (T+1)) ℝ := (1 : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) - Matrix.of (fun _ _ => (1:ℝ)/(T+1:ℕ))
    let resid := left*(U*S)*right
    let ss := ∑ i, ∑ s, (resid i s)^2
    0 < ss ∧ (ss⁻¹ • resid).rank = Fintype.card g := by
  intro U S left right resid ss
  have rank (a : ℝ) (ha : a ≠ 0) : (a • resid).rank = Fintype.card g :=
    staggeredAdoptionRank group date distinct rep never represented control a ha
  have nz : resid ≠ 0 := by
    intro eqn
    have H := rank 1 one_ne_zero
    simp [eqn] at H
    exact (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card g)) H.symm
  have entry : ∃ i s, resid i s ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext h)
  obtain ⟨i,s,hs⟩ := entry
  have pos : 0 < ss := Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨s,Finset.mem_univ _,sq_pos_of_ne_zero hs⟩⟩
  exact ⟨pos,rank _ (inv_ne_zero pos.ne')⟩

/-- The observed synthetic DiD contrast splits into the block ATT, a sum
of products of factor imbalances, and the realized weighted noise. -/
theorem syntheticDiDContrast {N T K : Type*} [Fintype N] [Fintype T] [Fintype K]
    [DecidableEq N] [DecidableEq T] (treated : Finset N) (post : Finset T)
    (u α : N → ℝ) (v β : T → ℝ) (F : K → N → ℝ) (G : K → T → ℝ)
    (τ ε : N → T → ℝ) (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0)
    (ut : ∀ i ∈ treated, u i = (treated.card : ℝ)⁻¹)
    (vt : ∀ j ∈ post, v j = (post.card : ℝ)⁻¹) :
    let Y := fun i j => α i+β j+(∑ k, F k i*G k j)+ε i j+
      (if i ∈ treated ∧ j ∈ post then τ i j else 0)
    (∑ i, ∑ j, (u i*v j)*Y i j) =
      (∑ i ∈ treated, ∑ j ∈ post, τ i j)/((treated.card : ℝ)*post.card) +
      (∑ k, (u ⬝ᵥ F k)*(v ⬝ᵥ G k)) + ∑ i, ∑ j, (u i*v j)*ε i j := by
  intro Y
  have trend : (∑ i, ∑ j, (u i*v j)*(α i+β j)) = 0 := by
    simpa [dotProduct] using blockBias u α (fun _ => 0) v β (fun _ => 0) hu hv
  have fac (k) : (∑ i, ∑ j, (u i*v j)*(F k i*G k j)) = (u ⬝ᵥ F k)*(v ⬝ᵥ G k) := by
    simpa using blockBias u (fun _ => 0) (F k) v (fun _ => 0) (G k) hu hv
  have factors : (∑ i, ∑ j, (u i*v j)*(∑ k, F k i*G k j)) = ∑ k, (u ⬝ᵥ F k)*(v ⬝ᵥ G k) := by
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [fac]
  have effect : (∑ i, ∑ j, (u i*v j)*(if i ∈ treated ∧ j ∈ post then τ i j else 0)) =
      (∑ i ∈ treated, ∑ j ∈ post, τ i j)/((treated.card : ℝ)*post.card) := by
    have term i j : (u i*v j)*(if i ∈ treated ∧ j ∈ post then τ i j else 0) =
        if i ∈ treated then (if j ∈ post then τ i j/((treated.card : ℝ)*post.card) else 0) else 0 := by
      by_cases hi : i ∈ treated <;> by_cases hj : j ∈ post <;>
        simp [hi,hj,ut,vt,div_eq_mul_inv,mul_comm,mul_left_comm]
    simp_rw [term]
    simp [← Finset.sum_div]
  simp only [mul_add,Finset.sum_add_distrib] at trend
  simp only [Y,mul_add,Finset.sum_add_distrib,trend,zero_add,factors,effect]
  ring

open MeasureTheory

/-- With fitted margins measurable given g, exact factor balance and zero
conditional cell-error means identify the treated-post average in conditional
expectation. Serial dependence is allowed. -/
theorem syntheticDiDConditionalATT {N T K Ω : Type*} [Fintype N] [Fintype T] [Fintype K]
    [DecidableEq N] [DecidableEq T] [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (treated : Finset N) (post : Finset T) (u : Ω → N → ℝ) (v : Ω → T → ℝ)
    (α : N → ℝ) (β : T → ℝ) (F : K → N → ℝ) (G : K → T → ℝ)
    (τ : N → T → ℝ) (ε : N → T → Ω → ℝ)
    (hu : ∀ ω, ∑ i, u ω i = 0) (hv : ∀ ω, ∑ j, v ω j = 0)
    (ut : ∀ ω i, i ∈ treated → u ω i = (treated.card : ℝ)⁻¹)
    (vt : ∀ ω j, j ∈ post → v ω j = (post.card : ℝ)⁻¹)
    (balance : ∀ᵐ ω ∂P, ∑ k, (u ω ⬝ᵥ F k)*(v ω ⬝ᵥ G k) = 0)
    (mw : ∀ i j, StronglyMeasurable[g] (fun ω => u ω i*v ω j))
    (hi : ∀ i j, Integrable (ε i j) P)
    (hp : ∀ i j, Integrable (fun ω => (u ω i*v ω j)*ε i j ω) P)
    (hz : ∀ i j, P[ε i j|g] =ᵐ[P] 0) :
    let Y := fun i j ω => α i+β j+(∑ k, F k i*G k j)+ε i j ω+
      (if i ∈ treated ∧ j ∈ post then τ i j else 0)
    P[fun ω => ∑ i, ∑ j, (u ω i*v ω j)*Y i j ω|g] =ᵐ[P]
      fun _ => (∑ i ∈ treated, ∑ j ∈ post, τ i j)/((treated.card : ℝ)*post.card) := by
  intro Y
  let att := (∑ i ∈ treated, ∑ j ∈ post, τ i j)/((treated.card : ℝ)*post.card)
  let w := fun (k : N × T) ω => u ω k.1*v ω k.2
  let e := fun k : N × T => ε k.1 k.2
  apply (condExp_congr_ae (m := g) _).trans
    (Population.unbiased_linearEstimate (m₀ := m₀) hg att w e (fun k => mw k.1 k.2)
      (fun k => hi k.1 k.2) (fun k => hp k.1 k.2) (fun k => hz k.1 k.2))
  filter_upwards [balance] with ω hb
  have decomp := syntheticDiDContrast treated post (u ω) α (v ω) β F G τ
    (fun i j => ε i j ω) (hu ω) (hv ω) (ut ω) (vt ω)
  simpa only [Y,att,hb,add_zero,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Fintype.sum_prod_type,w,e]
    using decomp

open ProbabilityTheory

/-- For fixed margins and independent homoskedastic cell errors, the noise
variance equals the common variance times both margins' squared norms. -/
theorem syntheticDiDNoiseVariance {N T Ω : Type*} [Fintype N] [Fintype T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (u : N → ℝ) (v : T → ℝ)
    (ε : N × T → Ω → ℝ) (m : ∀ k, MemLp (ε k) 2 P)
    (ind : ∀ i j, i ≠ j → IndepFun (ε i) (ε j) P)
    (V : ℝ) (hom : ∀ k, variance (ε k) P = V) :
    variance (fun ω => ∑ i, ∑ j, (u i*v j)*ε (i,j) ω) P =
      V*(∑ i, (u i)^2)*(∑ j, (v j)^2) := by
  let a := fun k : N × T => u k.1*v k.2
  let X := fun k ω => a k*ε k ω
  have eqn (k) : variance (X k) P = (a k)^2*V := by
    rw [← hom k]
    exact variance_mul _ _ _
  have vs := IndepFun.variance_sum (s := Finset.univ) (X := X) (μ := P)
    (fun k _ => (m k).const_mul (a k))
    (fun i _ j _ h => (ind i j h).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id))
  have expand : (∑ k, X k) = fun ω => ∑ i, ∑ j, (u i*v j)*ε (i,j) ω := by
    funext ω; simp [Finset.sum_apply,Fintype.sum_prod_type,X,a]
  rw [expand] at vs
  rw [vs]
  simp only [eqn,a,Fintype.sum_prod_type,mul_pow,← Finset.sum_mul,← Finset.mul_sum]
  ring

/-- Fixed synthetic DiD margins with a common within-unit covariance
matrix. Units are pairwise independent, while shocks over time within one
unit may be correlated. -/
theorem syntheticDiDSerialVariance {N T Ω : Type*} [Fintype N] [Fintype T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (u : N → ℝ) (v : T → ℝ)
    (ε : N → Ω → T → ℝ) (m : ∀ i t, MemLp (fun ω => ε i ω t) 2 P)
    (center : ∀ i t, (∫ ω, ε i ω t ∂P) = 0)
    (ind : ∀ i j, i ≠ j → IndepFun (ε i) (ε j) P)
    (C : Matrix T T ℝ) (cov : ∀ i s t, (∫ ω, ε i ω s*ε i ω t ∂P) = C s t) :
    variance (fun ω => ∑ i, ∑ t, (u i*v t)*ε i ω t) P =
      (∑ i, (u i)^2)*(∑ s, ∑ t, v s*v t*C s t) := by
  let score := fun i ω => ∑ t, v t*ε i ω t
  have lp (i) : MemLp (score i) 2 P := memLp_finset_sum Finset.univ fun t _ => (m i t).const_mul _
  have mean (i) : (∫ ω, score i ω ∂P) = 0 := by
    dsimp [score]
    rw [integral_finset_sum _ (fun t _ => ((m i t).integrable one_le_two).const_mul _)]
    simp [integral_const_mul,center]
  have var (i) : variance (score i) P = ∑ s, ∑ t, v s*v t*C s t := by
    rw [variance_def' (lp i),mean]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
    have expan (ω) : (score i ω)^2 = ∑ s, ∑ t, (v s*v t)*(ε i ω s*ε i ω t) := by
      dsimp [score]
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum,mul_mul_mul_comm]
      rw [Finset.sum_comm]
    simp only [Pi.pow_apply,expan]
    have terms s t : Integrable (fun ω => (v s*v t)*(ε i ω s*ε i ω t)) P :=
      ((m i s).integrable_mul (m i t)).const_mul _
    rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ fun t _ => terms s t)]
    simp_rw [integral_finset_sum _ (fun t _ => terms _ t),integral_const_mul,cov]
  let X := fun i ω => u i*score i ω
  have mf (i : N) : Measurable (fun z : T → ℝ => u i*(∑ t, v t*z t)) := by fun_prop
  have h := IndepFun.variance_sum (μ := P) (s := Finset.univ) (X := X)
    (fun i _ => (lp i).const_mul _) (fun i _ j _ hij => (ind i j hij).comp (mf i) (mf j))
  have eqn : (∑ i, X i) = fun ω => ∑ i, ∑ t, (u i*v t)*ε i ω t := by
    funext ω; simp [X,score,Finset.mul_sum,mul_assoc]
  rw [eqn] at h
  rw [h]
  simp only [X,variance_mul,var,Finset.sum_mul]

/-- The stationary AR(1) covariance follows from the recursion, stationary
initial second moment and innovation orthogonality to past errors. -/
theorem stationaryARSecondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ V : ℝ) (stable : |ρ| < 1) (x e : ℕ → Ω → ℝ)
    (mx : ∀ t, MemLp (x t) 2 P) (me : ∀ t, MemLp (e t) 2 P)
    (ar : ∀ t ω, x (t+1) ω = ρ*x t ω+e t ω)
    (init : (∫ ω, (x 0 ω)^2 ∂P) = V/(1-ρ^2))
    (innov : ∀ t, (∫ ω, (e t ω)^2 ∂P) = V)
    (past : ∀ s t, s ≤ t → (∫ ω, x s ω*e t ω ∂P) = 0) (i j : ℕ) :
    (∫ ω, x i ω*x j ω ∂P) = SerialGLS.arCov ρ V i j := by
  have nz : 1-ρ^2 ≠ 0 := by
    have h := abs_lt.mp stable
    nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+ρ by linarith)]
  have diag (t) : (∫ ω, (x t ω)^2 ∂P) = V/(1-ρ^2) := by
    induction t with
    | zero => exact init
    | succ t ih =>
      have expan ω : (x (t+1) ω)^2 = ρ^2*(x t ω)^2+(2*ρ)*(x t ω*e t ω)+(e t ω)^2 := by
        rw [ar]; ring
      have a := (mx t).integrable_sq.const_mul (ρ^2)
      have b : Integrable (fun ω => (2*ρ)*(x t ω*e t ω)) P := ((mx t).integrable_mul (me t)).const_mul (2*ρ)
      simp_rw [expan]
      have ab : Integrable (fun ω => ρ^2*(x t ω)^2+(2*ρ)*(x t ω*e t ω)) P := a.add b
      rw [integral_add ab (me t).integrable_sq,integral_add a b]
      rw [integral_const_mul,integral_const_mul,ih,past t t le_rfl,innov]
      field_simp
      ring
  have lag (s k : ℕ) : (∫ ω, x s ω*x (s+k) ω ∂P) = (V/(1-ρ^2))*ρ^k := by
    induction k with
    | zero => simpa [pow_two] using diag s
    | succ k ih =>
      have expan ω : x s ω*x (s+(k+1)) ω = ρ*(x s ω*x (s+k) ω)+x s ω*e (s+k) ω := by
        rw [show s+(k+1) = (s+k)+1 by omega,ar]; ring
      simp_rw [expan]
      have h₁ : Integrable (fun ω => ρ*(x s ω*x (s+k) ω)) P := ((mx s).integrable_mul (mx (s+k))).const_mul ρ
      have h₂ : Integrable (fun ω => x s ω*e (s+k) ω) P := (mx s).integrable_mul (me _)
      rw [integral_add h₁ h₂,
        integral_const_mul,ih,past s (s+k) (by omega),pow_succ]
      ring
  rcases le_total i j with h | h
  · simpa [SerialGLS.arCov,Nat.dist,Nat.sub_eq_zero_of_le h,Nat.add_sub_of_le h] using lag i (j-i)
  · rw [show (fun ω => x i ω*x j ω) = fun ω => x j ω*x i ω by funext ω; ring]
    simpa [SerialGLS.arCov,Nat.dist,Nat.sub_eq_zero_of_le h,Nat.add_sub_of_le h] using lag j (i-j)

/-- Synthetic DiD noise variance under the chapter's stationary AR(1)
model with pairwise independent units and deterministic margins. -/
theorem syntheticDiDARVariance {N Ω : Type*} [Fintype N] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : ℕ} (u : N → ℝ) (v : Fin T → ℝ)
    (ρ V : ℝ) (stable : |ρ| < 1) (x e : N → ℕ → Ω → ℝ)
    (mx : ∀ i t, MemLp (x i t) 2 P) (me : ∀ i t, MemLp (e i t) 2 P)
    (ind : ∀ i j, i ≠ j → IndepFun (fun ω (t : Fin T) => x i t ω) (fun ω (t : Fin T) => x j t ω) P)
    (ar : ∀ i t ω, x i (t+1) ω = ρ*x i t ω+e i t ω)
    (center : ∀ i, (∫ ω, x i 0 ω ∂P) = 0) (cz : ∀ i t, (∫ ω, e i t ω ∂P) = 0)
    (init : ∀ i, (∫ ω, (x i 0 ω)^2 ∂P) = V/(1-ρ^2))
    (innov : ∀ i t, (∫ ω, (e i t ω)^2 ∂P) = V)
    (past : ∀ i s t, s ≤ t → (∫ ω, x i s ω*e i t ω ∂P) = 0) :
    variance (fun ω => ∑ i, ∑ t : Fin T, (u i*v t)*x i t ω) P =
      (∑ i, (u i)^2)*(∑ s, ∑ t, v s*v t*(V/(1-ρ^2)*ρ^(Nat.dist s.val t.val))) := by
  have mean i t : (∫ ω, x i t ω ∂P) = 0 := by
    induction t with
    | zero => exact center i
    | succ t ih =>
      simp_rw [ar]
      rw [integral_add (((mx i t).integrable one_le_two).const_mul _) ((me i t).integrable one_le_two),
        integral_const_mul,ih,cz,mul_zero,add_zero]
  exact syntheticDiDSerialVariance P u v _ (fun i t => mx i t) (fun i t => mean i t) ind
    (fun s t => SerialGLS.arCov ρ V s.val t.val)
    (fun i s t => stationaryARSecondMoment P ρ V stable (x i) (e i) (mx i) (me i) (ar i)
      (init i) (innov i) (past i) s t)

/-- Conditional variance of a weighted panel noise sum when the cell
weights are fitted from information g. Indexing k by a unit-period pair
allows any dependence between cells and between weights and errors. -/
theorem fittedWeightConditionalVariance {I Ω : Type*} [Fintype I]
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : MeasurableSpace Ω} (hg : g ≤ m₀) (w e : I → Ω → ℝ)
    (mw : ∀ i, StronglyMeasurable[g] (w i)) (he : ∀ i, MemLp (e i) 2 P)
    (hp : ∀ i, MemLp (w i*e i) 2 P) :
    let Z := ∑ i, w i*e i
    let m := fun i => P[e i|g]
    let C := fun i j ω => P[e i*e j|g] ω-m i ω*m j ω
    condVar g Z P =ᵐ[P] fun ω => ∑ i, ∑ j, w i ω*w j ω*C i j ω := by
  intro Z m C
  have hZ : MemLp Z 2 P := memLp_finset_sum' _ fun i _ => hp i
  have hm := Population.conditionalMean_linearEstimate (μ := P) (m₀ := m₀) hg 0 w e mw
    (fun i => (he i).integrable one_le_two) (fun i => (hp i).integrable one_le_two)
  have mean : P[Z|g] =ᵐ[P] ∑ i, w i*m i := by simpa only [← Pi.zero_def,zero_add,Z,m] using hm
  let W := fun k : I × I => w k.1*w k.2
  let E := fun k : I × I => e k.1*e k.2
  have expand : Z^2 = ∑ k, W k*E k := by
    funext ω
    simp only [Z,W,E,Pi.pow_apply,Finset.sum_apply,Pi.mul_apply,Fintype.sum_prod_type,
      pow_two,Finset.sum_mul,Finset.mul_sum,mul_mul_mul_comm]
    rw [Finset.sum_comm]
  have weighted (k : I × I) : Integrable (W k*E k) P := by
    have eqn : W k*E k = (w k.1*e k.1)*(w k.2*e k.2) := by dsimp [W,E]; ring
    rw [eqn]; exact (hp _).integrable_mul (hp _)
  have h2 := Population.conditionalMean_linearEstimate (μ := P) (m₀ := m₀) hg 0 W E
    (fun k => (mw _).mul (mw _)) (fun k => (he _).integrable_mul (he _)) weighted
  have second : P[Z^2|g] =ᵐ[P] ∑ k, W k*P[E k|g] := by
    rw [expand]; simpa only [← Pi.zero_def,zero_add] using h2
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hg hZ,mean,second] with ω hv hmω hs
  simp only [Pi.sub_apply,Pi.pow_apply,hmω,hs,Finset.sum_apply,Pi.mul_apply,
    Fintype.sum_prod_type,W,E] at hv
  rw [hv]
  simp only [C,mul_sub,Finset.sum_sub_distrib]
  congr 1
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum,mul_mul_mul_comm]
  rw [Finset.sum_comm]

/-- Unconditional variance of the same-panel synthetic DiD contrast. Its
two components are the expected conditional covariance quadratic form and
the variance of the weighted conditional outcome means. -/
theorem fittedSyntheticDiDVariance {N T Ω : Type*} [Fintype N] [Fintype T]
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (u : N → Ω → ℝ) (v : T → Ω → ℝ) (Y : N × T → Ω → ℝ)
    (mw : ∀ i j, StronglyMeasurable[g] (u i*v j)) (hy : ∀ k, MemLp (Y k) 2 P)
    (hp : ∀ k : N × T, MemLp ((u k.1*v k.2)*Y k) 2 P) :
    let w := fun k : N × T => u k.1*v k.2
    let m := fun k => P[Y k|g]
    let C := fun k l ω => P[Y k*Y l|g] ω-m k ω*m l ω
    variance (fun ω => ∑ i, ∑ j, u i ω*v j ω*Y (i,j) ω) P =
      (∫ ω, ∑ k, ∑ l, w k ω*w l ω*C k l ω ∂P) + variance (∑ k, w k*m k) P := by
  intro w m C
  let Z := ∑ k, w k*Y k
  have hZ : MemLp Z 2 P := memLp_finset_sum' _ fun k _ => hp k
  have mean := Population.conditionalMean_linearEstimate (μ := P) (m₀ := m₀) hg 0 w Y
    (fun k => mw _ _) (fun k => (hy k).integrable one_le_two)
    (fun k => (hp k).integrable one_le_two)
  have hm : P[Z|g] =ᵐ[P] ∑ k, w k*m k := by simpa only [← Pi.zero_def,zero_add,Z,m] using mean
  have cov := fittedWeightConditionalVariance (m₀ := m₀) P hg w Y (fun k => mw _ _) hy hp
  have eqn : Z = fun ω => ∑ i, ∑ j, u i ω*v j ω*Y (i,j) ω := by
    funext ω; simp [Z,w,Fintype.sum_prod_type,Finset.sum_apply]
  rw [← eqn,← integral_condVar_add_variance_condExp hg hZ,integral_congr_ae cov]
  congr 1
  have h₁ := hZ.condExp (m := g)
  rw [variance_def' h₁,variance_def' (h₁.ae_eq hm),integral_congr_ae hm,integral_congr_ae (show (P[Z|g])^2 =ᵐ[P] (∑ k, w k*m k)^2 from hm.mono (fun ω h => congrArg (fun t : ℝ => t^2) h))]

/-- Mean squared error of a fitted-weight contrast around a fixed ATT.
The conditional mean term includes selection on the same outcomes used to
fit the weights. The covariance term allows serial correlation. -/
theorem fittedWeightRisk {I Ω : Type*} [Fintype I] [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (w Y : I → Ω → ℝ) (att : ℝ) (mw : ∀ i, StronglyMeasurable[g] (w i))
    (hy : ∀ i, MemLp (Y i) 2 P) (hp : ∀ i, MemLp (w i*Y i) 2 P) :
    let Z := ∑ i, w i*Y i
    let m := fun i => P[Y i|g]
    let C := fun i j ω => P[Y i*Y j|g] ω-m i ω*m j ω
    (∫ ω, (Z ω-att)^2 ∂P) =
      (∫ ω, ∑ i, ∑ j, w i ω*w j ω*C i j ω ∂P) +
      ∫ ω, ((∑ i, w i ω*m i ω)-att)^2 ∂P := by
  intro Z m C
  have hZ : MemLp Z 2 P := memLp_finset_sum' _ fun i _ => hp i
  have risk := Population.cefRisk (m₀ := m₀) hg hZ (memLp_const att) stronglyMeasurable_const
  have cv := fittedWeightConditionalVariance (m₀ := m₀) P hg w Y mw hy hp
  have mean := Population.conditionalMean_linearEstimate (m₀ := m₀) (μ := P) hg 0 w Y mw
    (fun i => (hy i).integrable one_le_two) (fun i => (hp i).integrable one_le_two)
  have hm : P[Z|g] =ᵐ[P] ∑ i, w i*m i := by simpa only [← Pi.zero_def,zero_add,Z,m] using mean
  rw [risk,← integral_congr_ae cv]
  congr 1
  · exact (integral_condExp hg (f := (Z-P[Z|g])^2) (μ := P)).symm
  · apply integral_congr_ae
    filter_upwards [hm] with ω h
    simp only [Finset.sum_apply,Pi.mul_apply] at h
    rw [h]

/-- Comparing optimizers at two different penalty strengths in the chapter's
pre-period matching objective. Increasing the squared-norm penalty decreases
concentration and weakly increases the unpenalized fitting loss. -/
theorem syntheticDiDPenaltyComparison {I : Type*} [Fintype I]
    (fit : (I → ℝ) → ℝ) (w₁ w₂ : I → ℝ) (r₁ r₂ : ℝ) (hn : 0 ≤ r₁) (hl : r₁ < r₂) :
    let Q := fun w : I → ℝ => ∑ i, (w i)^2
    fit w₁+r₁*Q w₁ ≤ fit w₂+r₁*Q w₂ →
    fit w₂+r₂*Q w₂ ≤ fit w₁+r₂*Q w₁ →
    Q w₂ ≤ Q w₁ ∧ fit w₁ ≤ fit w₂ := by
  intro Q low high
  have comp : Q w₂ ≤ Q w₁ := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr h)]
  exact ⟨comp,by nlinarith [mul_nonneg hn (sub_nonneg.mpr comp)]⟩

/-- PLR outcome weights entry by entry for any realized smoother and
propensity fit. The residual denominator is shared by all observations. -/
theorem plrOutcomeWeights {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (D e Y : I → ℝ) :
    let d := D-e
    d ⬝ᵥ (Y-S *ᵥ Y)/(d ⬝ᵥ d) =
      ∑ i, ((d i-∑ j, S j i*d j)/(d ⬝ᵥ d))*Y i := by
  intro d
  rw [dotProduct_sub,dotProduct_mulVec]
  simp only [dotProduct,vecMul,← Finset.sum_sub_distrib,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_mul]
  simp only [dotProduct,mul_comm]

/-- Averaging score rows gives the column sums divided by sample size. -/
theorem meanScoreColumnWeights {I : Type*} [Fintype I] (A : Matrix I I ℝ) (Y : I → ℝ) :
    (∑ i, (A *ᵥ Y) i)/(Fintype.card I : ℝ) =
      ∑ j, ((∑ i, A i j)/(Fintype.card I : ℝ))*Y j := by
  simp only [mulVec,dotProduct,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- AIPW outcome weights have treated mass one and control mass minus one
when each arm smoother reproduces constants on its own arm. -/
theorem aipwArmMasses {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S₁ S₀ : Matrix I I ℝ) (D p : I → ℝ)
    (binary : ∀ i, D i = 0 ∨ D i = 1)
    (arm₁ : S₁ *ᵥ D = 1) (arm₀ : S₀ *ᵥ D = 0)
    (constant₁ : S₁ *ᵥ (1 : I → ℝ) = 1) (constant₀ : S₀ *ᵥ (1 : I → ℝ) = 1) :
    let a := fun i => D i/p i
    let b := fun i => (1-D i)/(1-p i)
    let A := S₁-S₀+diagonal a*(1-S₁)-diagonal b*(1-S₀)
    let w := fun j => (∑ i, A i j)/(Fintype.card I : ℝ)
    (∑ i, w i*D i) = 1 ∧ (∑ i, w i*(1-D i)) = -1 := by
  intro a b A w
  have tr : A *ᵥ D = 1 := by
    rw [show A *ᵥ D = _ from aipw S₁ S₀ a b D,arm₁,arm₀]
    ext i
    rcases binary i with h | h <;> simp [a,b,h]
  have cons : A *ᵥ (1 : I → ℝ) = 0 := by
    rw [show A *ᵥ (1 : I → ℝ) = _ from aipw S₁ S₀ a b 1,constant₁,constant₀]
    simp
  have pos : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · rw [← meanScoreColumnWeights A D,tr]; simp [pos]
  · change (∑ i, w i*((1 : I → ℝ)-D) i) = -1
    rw [← meanScoreColumnWeights A _,mulVec_sub,cons,tr]
    simp [pos]

/-- Population PLR with binary treatment and heterogeneous effects. The
orthogonality condition is on the residualized treatment times the structural
error. The identifying denominator is expected propensity variance. -/
theorem plrPopulationOverlap {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (D Y τ ε : Ω → ℝ) (hd : MemLp D 2 P) (binary : ∀ᵐ ω ∂P, D ω = 0 ∨ D ω = 1)
    (mt : StronglyMeasurable[g] τ) :
    let p := P[D|g]
    let d := D-p
    let y := Y-P[Y|g]
    (∀ᵐ ω ∂P, y ω = τ ω*d ω+ε ω) →
    Integrable (τ*d^2) P → Integrable (d*ε) P → (∫ ω, d ω*ε ω ∂P) = 0 →
    (∫ ω, d ω*y ω ∂P)/(∫ ω, (d ω)^2 ∂P) =
      (∫ ω, p ω*(1-p ω)*τ ω ∂P)/(∫ ω, p ω*(1-p ω) ∂P) := by
  intro p d y model it ie orth
  have idemp : D^2 =ᵐ[P] D := binary.mono fun ω h => by
    change D ω^2 = D ω
    rcases h with h | h <;> simp [h]
  have v := condVar_ae_eq_condExp_sq_sub_sq_condExp hg hd
  have var : P[d^2|g] =ᵐ[P] fun ω => p ω*(1-p ω) := by
    filter_upwards [v,condExp_congr_ae (m := g) idemp] with ω h hsq
    change P[d^2|g] ω = _ at h
    simp only [Pi.sub_apply,Pi.pow_apply,hsq] at h
    rw [h]; dsimp [p]; ring
  have den := (integral_condExp hg (μ := P) (f := d^2)).symm.trans (integral_congr_ae var)
  have pull := condExp_mul_of_stronglyMeasurable_left mt it (hd.sub hd.condExp).integrable_sq
  have num : (∫ ω, (τ*d^2) ω ∂P) = ∫ ω, p ω*(1-p ω)*τ ω ∂P := by
    rw [← integral_condExp hg (f := τ*d^2)]
    apply integral_congr_ae
    filter_upwards [pull,var] with ω h hvar
    change P[τ*d^2|g] ω = τ ω*P[d^2|g] ω at h
    rw [h,hvar,mul_comm]
  have terms : (fun ω => d ω*y ω) =ᵐ[P] fun ω => (τ*d^2) ω+(d*ε) ω := by
    filter_upwards [model] with ω h
    rw [h]; simp only [Pi.mul_apply,Pi.pow_apply]; ring
  rw [integral_congr_ae terms,integral_add it ie,num]
  change (_+(∫ ω, d ω*ε ω ∂P))/(∫ ω, (d^2) ω ∂P) = _
  rw [orth,add_zero,den]

/-- Conditional bias identity for one augmented inverse-probability arm.
Consistency identifies the observed outcome on that arm. Conditional mean
exchangeability factors the arm indicator times its potential outcome. -/
theorem aipwArmConditionalBias {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (T Y A f q : Ω → ℝ) (mf : StronglyMeasurable[g] f) (mq : StronglyMeasurable[g] q)
    (ht : Integrable T P) (hf : Integrable f P) (hta : Integrable (T*A) P)
    (htf : Integrable (T*f) P) (hi : Integrable (q⁻¹*(T*A-T*f)) P)
    (nz : ∀ᵐ ω ∂P, q ω ≠ 0)
    (cons : ∀ᵐ ω ∂P, T ω*Y ω = T ω*A ω)
    (ex : P[T*A|g] =ᵐ[P] P[T|g]*P[A|g]) :
    let ψ := fun ω => f ω+T ω/q ω*(Y ω-f ω)
    P[ψ|g] =ᵐ[P] fun ω => P[A|g] ω+
      (q ω-P[T|g] ω)/q ω*(f ω-P[A|g] ω) := by
  intro ψ
  have eqn : ψ =ᵐ[P] f+q⁻¹*(T*A-T*f) := by
    filter_upwards [cons] with ω h
    change f ω+T ω/q ω*(Y ω-f ω) = f ω+(q ω)⁻¹*(T ω*A ω-T ω*f ω)
    rw [← h]; ring
  have pull := condExp_mul_of_stronglyMeasurable_left (m := g) (measurable_inv.comp mq.measurable).stronglyMeasurable hi (hta.sub htf)
  have fit := condExp_mul_of_stronglyMeasurable_right (m := g) mf htf ht
  have add := condExp_add (m := g) hf hi
  rw [condExp_of_stronglyMeasurable hg mf hf] at add
  filter_upwards [condExp_congr_ae (m := g) eqn,add,pull,condExp_sub (m := g) hta htf,
    ex,fit,nz] with ω he ha hp hs hx hfω hn
  change P[q⁻¹*(T*A-T*f)|g] ω = (q ω)⁻¹*P[T*A-T*f|g] ω at hp
  rw [he,ha]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,hp,hs,hx,hfω]
  field_simp
  ring

/-- Double robustness for the two-arm AIPW score on a general probability
space. Under consistency and conditional mean exchangeability the population
score identifies the ATE if either the propensity or both outcome fits are correct. -/
theorem aipwPopulationATE {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (D Y p : Ω → ℝ) (A f : Bool → Ω → ℝ) (mf : ∀ b, StronglyMeasurable[g] (f b))
    (mp : StronglyMeasurable[g] p) (hd : Integrable D P) (ha : ∀ b, Integrable (A b) P)
    (hf : ∀ b, Integrable (f b) P) (overlap : ∀ᵐ ω ∂P, 0 < p ω ∧ p ω < 1) :
    let T := fun b : Bool => if b then D else 1-D
    let q := fun b : Bool => if b then p else 1-p
    let ψ := fun b ω => f b ω+T b ω/q b ω*(Y ω-f b ω)
    (∀ b, Integrable (T b*A b) P) → (∀ b, Integrable (T b*f b) P) →
    (∀ b, Integrable ((q b)⁻¹*(T b*A b-T b*f b)) P) →
    (∀ b, ∀ᵐ ω ∂P, T b ω*Y ω = T b ω*A b ω) →
    (∀ b, P[T b*A b|g] =ᵐ[P] P[T b|g]*P[A b|g]) →
    (p =ᵐ[P] P[D|g] ∨ ∀ b, f b =ᵐ[P] P[A b|g]) →
    (∫ ω, ψ true ω-ψ false ω ∂P) = ∫ ω, A true ω-A false ω ∂P := by
  intro T q ψ ita itf hi cons ex correct
  have one : Integrable (1 : Ω → ℝ) P := integrable_const 1
  have ht (b) : Integrable (T b) P := by cases b <;> first | exact hd | exact one.sub hd
  have mq (b) : StronglyMeasurable[g] (q b) := by
    cases b <;> first | exact mp | exact stronglyMeasurable_const.sub mp
  have nz (b) : ∀ᵐ ω ∂P, q b ω ≠ 0 := by
    filter_upwards [overlap] with ω h
    cases b <;> first | exact h.1.ne' | exact (sub_pos.mpr h.2).ne'
  have target (b) : P[ψ b|g] =ᵐ[P] P[A b|g] := by
    have bias := aipwArmConditionalBias (m₀ := m₀) P hg (T b) Y (A b) (f b) (q b)
      (mf b) (mq b) (ht b) (hf b) (ita b) (itf b) (hi b) (nz b) (cons b) (ex b)
    rcases correct with prop | fit
    · have ok : q b =ᵐ[P] P[T b|g] := by
        cases b
        · have h := condExp_sub (m := g) one hd
          rw [show (1 : Ω → ℝ) = fun _ => (1:ℝ) from rfl,condExp_const hg] at h
          exact (Filter.EventuallyEq.sub (Filter.EventuallyEq.rfl) prop).trans h.symm
        · exact prop
      filter_upwards [bias,ok] with ω h eqn
      simpa only [← eqn,sub_self,zero_div,zero_mul,add_zero] using h
    · filter_upwards [bias,fit b] with ω h eqn
      simpa only [eqn,sub_self,mul_zero,add_zero] using h
  have mean b := (integral_condExp hg (f := ψ b) (μ := P)).symm.trans
    ((integral_congr_ae (target b)).trans (integral_condExp hg))
  have integ b : Integrable (ψ b) P := by
    apply ((hf b).add (hi b)).congr
    filter_upwards [cons b] with ω h
    change f b ω+(q b ω)⁻¹*(T b ω*A b ω-T b ω*f b ω) = f b ω+T b ω/q b ω*(Y ω-f b ω)
    rw [← h]; ring
  rw [integral_sub (integ true) (integ false),mean,mean,integral_sub (ha true) (ha false)]

/-- Held-out arm bias averaged over observations. The two empirical RMS
nuisance-error bounds enter multiplicatively. Clipping bounds the inverse
propensity. Each observation may use a different training fold. -/
theorem aipwAverageRemainderBound {n : ℕ} (hn : 0 < n) (q p f m : Fin n → ℝ)
    (δ A B : ℝ) (hd : 0 < δ) (ha : 0 ≤ A) (hb : 0 ≤ B) (clip : ∀ i, δ ≤ q i)
    (prop : ∑ i, (q i-p i)^2 ≤ (n:ℝ)*A^2)
    (out : ∑ i, (f i-m i)^2 ≤ (n:ℝ)*B^2) :
    |(∑ i, (q i-p i)/q i*(f i-m i))/(n:ℝ)| ≤ A*B/δ := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := fun i => |q i-p i|
  let b := fun i => |f i-m i|
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp only [a,b,sq_abs] at cs
  have bd := mul_le_mul prop out (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have lin : (∑ i, a i*b i) ≤ (n:ℝ)*A*B := by
    have sqb : (∑ i, a i*b i)^2 ≤ ((n:ℝ)*A*B)^2 := by
      calc
        _ ≤ _ := cs.trans bd
        _ = _ := by ring
    exact le_of_not_gt (fun h => (not_lt_of_ge sqb) (sq_lt_sq' (by
      have hpos : 0 ≤ (n:ℝ)*A*B := by positivity
      linarith) h))
  have each (i) : |(q i-p i)/q i*(f i-m i)| ≤ a i*b i/δ := by
    rw [abs_mul,abs_div,abs_of_pos (hd.trans_le (clip i)),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd (clip i)
  rw [abs_div,abs_of_pos np]
  apply (div_le_iff₀ np).2
  calc
    _ ≤ ∑ i, |(q i-p i)/q i*(f i-m i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, a i*b i/δ := Finset.sum_le_sum fun i _ => each i
    _ = (∑ i, a i*b i)/δ := (Finset.sum_div ..).symm
    _ ≤ ((n:ℝ)*A*B)/δ := div_le_div_of_nonneg_right lin hd.le
    _ = _ := by ring

/-- The bound applies to the conditional drift of the actual augmented
scores. The conditioning information can differ by held-out observation;
no joint independence across training folds is used in this bias bound. -/
theorem aipwHeldOutArmBias {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (g : Fin n → MeasurableSpace Ω)
    (hg : ∀ i, g i ≤ m₀) (T Y X f q : Fin n → Ω → ℝ)
    (mf : ∀ i, StronglyMeasurable[g i] (f i)) (mq : ∀ i, StronglyMeasurable[g i] (q i))
    (ht : ∀ i, Integrable (T i) P) (hf : ∀ i, Integrable (f i) P)
    (hta : ∀ i, Integrable (T i*X i) P) (htf : ∀ i, Integrable (T i*f i) P)
    (hi : ∀ i, Integrable ((q i)⁻¹*(T i*X i-T i*f i)) P)
    (cons : ∀ i, ∀ᵐ ω ∂P, T i ω*Y i ω = T i ω*X i ω)
    (ex : ∀ i, P[T i*X i|g i] =ᵐ[P] P[T i|g i]*P[X i|g i])
    (δ : ℝ) (hd : 0 < δ) (clip : ∀ i, ∀ᵐ ω ∂P, δ ≤ q i ω)
    (A B : Ω → ℝ) (ha : ∀ ω, 0 ≤ A ω) (hb : ∀ ω, 0 ≤ B ω) :
    let ψ := fun i ω => f i ω+T i ω/q i ω*(Y i ω-f i ω)
    let p := fun i => P[T i|g i]
    let m := fun i => P[X i|g i]
    (∀ᵐ ω ∂P, ∑ i, (q i ω-p i ω)^2 ≤ (n:ℝ)*(A ω)^2) →
    (∀ᵐ ω ∂P, ∑ i, (f i ω-m i ω)^2 ≤ (n:ℝ)*(B ω)^2) →
    ∀ᵐ ω ∂P, |(∑ i, (P[ψ i|g i] ω-m i ω))/(n:ℝ)| ≤ A ω*B ω/δ := by
  intro ψ p m prop out
  have each (i) := aipwArmConditionalBias (m₀ := m₀) P (hg i) (T i) (Y i) (X i)
    (f i) (q i) (mf i) (mq i) (ht i) (hf i) (hta i) (htf i) (hi i)
    ((clip i).mono fun ω h => (hd.trans_le h).ne') (cons i) (ex i)
  filter_upwards [Filter.eventually_all.mpr each,Filter.eventually_all.mpr clip,prop,out]
    with ω h hc hp ho
  have terms (i) : P[ψ i|g i] ω-m i ω = (q i ω-p i ω)/q i ω*(f i ω-m i ω) := by
    rw [show P[ψ i|g i] ω = m i ω + _ from h i]; ring
  simp_rw [terms]
  exact aipwAverageRemainderBound hn _ _ _ _ δ (A ω) (B ω) hd (ha ω) (hb ω) hc hp ho

/-- Sampling error of a cross-fitted mean with K equally sized validation
folds of size n. Scores centered at their conditional means have vanishing
mean square if they are orthogonal within each fold with bounded second
moments. Different folds can depend on one another. -/
theorem heldOutMeanSquare {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K n : ℕ} (hk : 0 < K) (hn : 0 < n)
    (e : Fin K → Fin n → Ω → ℝ) (lp : ∀ k i, MemLp (e k i) 2 P)
    (orth : ∀ k i j, i ≠ j → (∫ ω, e k i ω*e k j ω ∂P) = 0)
    (V : ℝ) (second : ∀ k i, (∫ ω, (e k i ω)^2 ∂P) ≤ V) :
    (∫ ω, ((∑ k, (∑ i, e k i ω)/(n:ℝ))/(K:ℝ))^2 ∂P) ≤ V/n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have kp : 0 < (K:ℝ) := by exact_mod_cast hk
  let M := fun k ω => (∑ i, e k i ω)/(n:ℝ)
  have lm (k) : MemLp (M k) 2 P := by
    simp only [M,div_eq_inv_mul]
    exact (memLp_finset_sum Finset.univ fun i _ => lp k i).const_mul _
  have fold (k) : (∫ ω, (M k ω)^2 ∂P) ≤ V/n := by
    have term (i j : Fin n) : Integrable (fun ω => e k i ω*e k j ω) P :=
      (lp k i).integrable_mul (lp k j)
    have cross (i j) : (∫ ω, e k i ω*e k j ω ∂P) =
        if j = i then (∫ ω, (e k i ω)^2 ∂P) else 0 := by
      split_ifs with h
      · subst j; simp [pow_two]
      · exact orth k i j (Ne.symm h)
    have sq (ω) : (M k ω)^2 = (∑ i, ∑ j, e k i ω*e k j ω)/(n:ℝ)^2 := by
      dsimp only [M]
      rw [div_pow]
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [sq,integral_div,integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => term i j),
      integral_finset_sum _ (fun j _ => term _ j),cross]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => second k i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    apply (div_le_div_iff₀ (sq_pos_of_pos np) np).2
    nlinarith only [mul_le_mul_of_nonneg_right h np.le]
  have point (ω) : ((∑ k, M k ω)/(K:ℝ))^2 ≤ (∑ k, (M k ω)^2)/(K:ℝ) := by
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos kp) kp).2
    have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => M k ω)
    simp only [Finset.card_univ,Fintype.card_fin] at cs
    nlinarith only [mul_le_mul_of_nonneg_right cs kp.le]
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_finset_sum _ fun k _ => (lm k).integrable_sq).div_const _) (ae_of_all _ point)).trans
  simp_rw [integral_div,integral_finset_sum _ (fun k _ => (lm k).integrable_sq)]
  apply (div_le_iff₀ kp).2
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun k _ => fold k

open Filter

/-- Mean-square bound for a cross-fitted ATE with equal validation folds.
The corrected score subtracts the two conditional nuisance-bias products.
Its centered observations need only be orthogonal within each fold. -/
theorem crossFittedATERisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K n : ℕ} (hk : 0 < K) (hn : 0 < n)
    (D Y : Fin K → Fin n → Ω → ℝ)
    (p q m f : Bool → Fin K → Fin n → Ω → ℝ) (ate δ A B V : ℝ)
    (hd : 0 < δ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let T := fun b k i ω => if b = true then D k i ω else 1-D k i ω
    let ψ := fun b k i ω => f b k i ω + T b k i ω/q b k i ω*(Y k i ω-f b k i ω)
    let r := fun b k i ω => (q b k i ω-p b k i ω)/q b k i ω*(f b k i ω-m b k i ω)
    let e := fun k i ω => ψ true k i ω-ψ false k i ω-(r true k i ω-r false k i ω)-ate
    let avg := fun (z : Fin K → Fin n → Ω → ℝ) ω => (∑ k, (∑ i, z k i ω)/(n:ℝ))/(K:ℝ)
    (∀ᵐ ω ∂P, ∀ b k i, δ ≤ q b k i ω) →
    (∀ᵐ ω ∂P, ∀ b k, ∑ i, (q b k i ω-p b k i ω)^2 ≤ (n:ℝ)*A^2) →
    (∀ᵐ ω ∂P, ∀ b k, ∑ i, (f b k i ω-m b k i ω)^2 ≤ (n:ℝ)*B^2) →
    (∀ k i, MemLp (e k i) 2 P) →
    (∀ k i j, i ≠ j → (∫ ω, e k i ω*e k j ω ∂P) = 0) →
    (∀ k i, (∫ ω, (e k i ω)^2 ∂P) ≤ V) →
    (∫ ω, (avg (fun k i ω => ψ true k i ω-ψ false k i ω) ω-ate)^2 ∂P)
      ≤ 2*(V/n)+2*(2*(A*B/δ))^2 := by
  intro T ψ r e avg clip prop out lp orth second
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have kp : (K:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have lm : MemLp (avg e) 2 P := by
    dsimp only [avg]
    simp only [div_eq_inv_mul]
    exact (memLp_finset_sum Finset.univ fun k _ => (memLp_finset_sum Finset.univ
      fun i _ => lp k i).const_mul _).const_mul _
  have hvar := heldOutMeanSquare P hk hn e lp orth V second
  have bound : ∀ᵐ ω ∂P, ∀ b, |avg (r b) ω| ≤ A*B/δ := by
    filter_upwards [clip,prop,out] with ω hc hp ho b
    have each (k) := aipwAverageRemainderBound hn (fun i => q b k i ω) (fun i => p b k i ω)
      (fun i => f b k i ω) (fun i => m b k i ω) δ A B hd ha hb (hc b k) (hp b k) (ho b k)
    dsimp only [avg]
    rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hk : 0 < (K:ℝ))]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hk)).2
    have sums := Finset.sum_le_sum (s := Finset.univ) fun k _ => each k
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (K:ℝ)] using sums
  have point := bound.mono fun ω h => show
      (avg (fun k i ω => ψ true k i ω-ψ false k i ω) ω-ate)^2 ≤
        2*(avg e ω)^2+2*(2*(A*B/δ))^2 by
    have id : avg (fun k i ω => ψ true k i ω-ψ false k i ω) ω-ate =
        avg e ω+(avg (r true) ω-avg (r false) ω) := by
      simp [avg,e,Finset.sum_sub_distrib,sub_div,np,kp,← Finset.sum_div,mul_div_cancel_left₀]
      field_simp [np,kp]
      ring
    have drift := (abs_sub (avg (r true) ω) (avg (r false) ω)).trans (add_le_add (h true) (h false))
    have ds : |avg (r true) ω-avg (r false) ω| ≤ 2*(A*B/δ) := by linarith
    have sq := sq_le_sq.mpr (ds.trans (le_abs_self _))
    rw [id]
    nlinarith [sq_nonneg (avg e ω-(avg (r true) ω-avg (r false) ω))]
  have integ : Integrable (fun ω => 2*(avg e ω)^2+2*(2*(A*B/δ))^2) P :=
    (lm.integrable_sq.const_mul 2).add (integrable_const _)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) integ point).trans
  rw [integral_add (lm.integrable_sq.const_mul 2) (integrable_const _),integral_const_mul]
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  linarith

/-- The two-arm risk rate gives consistency in probability for square-
integrable estimation errors whenever the product of nuisance bounds vanishes. -/
theorem crossFittedATEConsistency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (est : ℕ → Ω → ℝ) (ate V δ : ℝ) (A B : ℕ → ℝ)
    (err : ∀ n, MemLp (fun ω => est n ω-ate) 2 P)
    (rate : ∀ᶠ n in atTop, (∫ ω, (est n ω-ate)^2 ∂P) ≤
      2*(V/(n:ℝ))+2*(2*(A n*B n/δ))^2)
    (prod : Tendsto (fun n => A n*B n) atTop (nhds 0)) :
    TendstoInMeasure P est atTop (fun _ => ate) := by
  have limit : Tendsto (fun n : ℕ => 2*(V/(n:ℝ))+2*(2*(A n*B n/δ))^2) atTop (nhds 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat V).const_mul 2).add
      ((((prod.div_const δ).const_mul 2).pow 2).const_mul 2)
  intro ε he
  let S := fun n => {ω | ε ≤ dist (est n ω) ate}
  have realLimit : Tendsto (fun n => P.real (S n)) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) _ (by simpa using limit.div_const (ε^2))
    filter_upwards [rate] with n hn
    apply (le_div_iff₀ (sq_pos_of_pos he)).2
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω => (est n ω-ate)^2) (ae_of_all _ fun _ => sq_nonneg _) (err n).integrable_sq (ε^2)
    have sets : S n = {ω | ε^2 ≤ (est n ω-ate)^2} := by
      ext ω
      change ε ≤ dist (est n ω) ate ↔ _
      rw [Real.dist_eq]
      change ε ≤ |est n ω-ate| ↔ ε^2 ≤ (est n ω-ate)^2
      rw [sq_le_sq,abs_of_pos he]
    rw [sets,mul_comm]
    exact h.trans hn
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp realLimit
  simpa [Function.comp_def,MeasureTheory.measureReal_def,ENNReal.ofReal_toReal,measure_ne_top] using h

/-- Two validation scores may share the same fitted nuisance functions.
Independence of the training data from the validation pair and independence
within that pair factor the score product after holding the training draw fixed. -/
theorem trainingValidationOrthogonality {Ω H X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (train : Ω → H) (x y : Ω → X) (mt : Measurable train) (mx : Measurable x)
    (my : Measurable y) (split : IndepFun train (fun ω => (x ω,y ω)) P)
    (pair : IndepFun x y P) (f h : H × X → ℝ) (mf : Measurable f) (mh : Measurable h)
    (lp : MemLp (fun ω => f (train ω,x ω)) 2 P) (lq : MemLp (fun ω => h (train ω,y ω)) 2 P)
    (center : ∀ᵐ a ∂P.map train, (∫ z, f (a,z) ∂P.map x) = 0) :
    (∫ ω, f (train ω,x ω)*h (train ω,y ω) ∂P) = 0 := by
  let pairData := fun ω => (x ω,y ω)
  let data := fun ω => (train ω,pairData ω)
  let prod := fun z : H × (X × X) => f (z.1,z.2.1)*h (z.1,z.2.2)
  have mp : Measurable pairData := mx.prodMk my
  have md : Measurable data := mt.prodMk mp
  have law : P.map data = (P.map train).prod ((P.map x).prod (P.map y)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mt.aemeasurable mp.aemeasurable).mp split,
      (indepFun_iff_map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable).mp pair]
  have meas : Measurable prod := by dsimp [prod]; fun_prop
  have integ : Integrable prod (P.map data) :=
    (integrable_map_measure meas.aestronglyMeasurable md.aemeasurable).2 (lp.integrable_mul lq)
  change (∫ ω, prod (data ω) ∂P) = 0
  rw [← integral_map md.aemeasurable meas.aestronglyMeasurable]
  rw [law] at integ ⊢
  rw [integral_prod prod integ]
  apply integral_eq_zero_of_ae
  filter_upwards [center] with a ha
  change (∫ xy : X × X, f (a,xy.1)*h (a,xy.2) ∂(P.map x).prod (P.map y)) = 0
  rw [integral_prod_mul (fun z => f (a,z)) (fun z => h (a,z)),ha,zero_mul]

/-- A learner trained on any finite subset of independent observations is
independent of the pair of validation observations excluded from that subset. -/
theorem disjointTrainingPair {I Ω X H : Type*} [DecidableEq I] [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace H] (P : Measure Ω)
    (z : I → Ω → X) (mz : ∀ i, Measurable (z i)) (ind : iIndepFun z P)
    (S : Finset I) (learn : (S → X) → H) (ml : Measurable learn)
    (i j : I) (hi : i ∉ S) (hj : j ∉ S) :
    IndepFun (fun ω => learn (fun k => z k ω)) (fun ω => (z i ω,z j ω)) P := by
  let V : Finset I := {i,j}
  have dis : Disjoint S V := by
    apply Finset.disjoint_left.mpr
    intro k hk hv
    rcases (show k = i ∨ k = j by simpa [V] using hv) with rfl | rfl
    · exact hi hk
    · exact hj hk
  let select := fun v : V → X => (v ⟨i,by simp [V]⟩,v ⟨j,by simp [V]⟩)
  have ms : Measurable select := by dsimp [select]; fun_prop
  exact (ind.indepFun_finset S V dis mz).comp ml ms

/-- Sampling-error bound with overlapping training sets. Each fold trains
on a measurable function of its own data subset and evaluates on distinct
observations outside that subset. The held-out score has zero population
mean for almost every training fit. -/
theorem independentValidationRisk {I Ω X H : Type*} [DecidableEq I] [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : I → Ω → X) (mz : ∀ i, Measurable (z i)) (ind : iIndepFun z P)
    {K n : ℕ} (hk : 0 < K) (hn : 0 < n) (S : Fin K → Finset I)
    (learn : (k : Fin K) → (S k → X) → H) (ml : ∀ k, Measurable (learn k))
    (row : Fin K → Fin n → I) (distinct : ∀ k, Function.Injective (row k))
    (outside : ∀ k i, row k i ∉ S k) (score : Fin K → Fin n → H × X → ℝ)
    (ms : ∀ k i, Measurable (score k i)) (V : ℝ) :
    let fit := fun k ω => learn k (fun s => z s ω)
    let e := fun k i ω => score k i (fit k ω,z (row k i) ω)
    (∀ k i, ∀ᵐ a ∂P.map (fit k), (∫ x, score k i (a,x) ∂P.map (z (row k i))) = 0) →
    (∀ k i, MemLp (e k i) 2 P) → (∀ k i, (∫ ω, (e k i ω)^2 ∂P) ≤ V) →
    (∫ ω, ((∑ k, (∑ i, e k i ω)/(n:ℝ))/(K:ℝ))^2 ∂P) ≤ V/n := by
  intro fit e mean lp second
  apply heldOutMeanSquare P hk hn e lp _ V second
  intro k i j hij
  have mt : Measurable (fit k) := (ml k).comp (measurable_pi_lambda _ fun s => mz s)
  exact trainingValidationOrthogonality P (fit k) (z (row k i)) (z (row k j)) mt
    (mz _) (mz _) (disjointTrainingPair P z mz ind (S k) (learn k) (ml k) _ _
      (outside k i) (outside k j)) (ind.indepFun (fun h => hij (distinct k h)))
    (score k i) (score k j) (ms k i) (ms k j) (lp k i) (lp k j) (mean k i)

/-- For a fixed training fit, subtracting the conditional nuisance-bias
product and the arm's population mean gives a centered validation score. -/
theorem correctedAIPWArmMean {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (T Y A f q : Ω → ℝ) (mf : StronglyMeasurable[g] f) (mq : StronglyMeasurable[g] q)
    (ht : Integrable T P) (hf : Integrable f P) (hta : Integrable (T*A) P)
    (htf : Integrable (T*f) P) (hi : Integrable (q⁻¹*(T*A-T*f)) P)
    (nz : ∀ᵐ ω ∂P, q ω ≠ 0)
    (cons : ∀ᵐ ω ∂P, T ω*Y ω = T ω*A ω)
    (ex : P[T*A|g] =ᵐ[P] P[T|g]*P[A|g]) :
    let ψ := fun ω => f ω+T ω/q ω*(Y ω-f ω)
    let drift := fun ω => (q ω-P[T|g] ω)/q ω*(f ω-P[A|g] ω)
    (∫ ω, ψ ω-drift ω-(∫ x, A x ∂P) ∂P) = 0 := by
  intro ψ drift
  have bias := aipwArmConditionalBias (m₀ := m₀) P hg T Y A f q mf mq ht hf hta htf hi nz cons ex
  have ip : Integrable ψ P := by
    apply (hf.add hi).congr
    filter_upwards [cons] with ω h
    change f ω+(q ω)⁻¹*(T ω*A ω-T ω*f ω) = f ω+T ω/q ω*(Y ω-f ω)
    rw [← h]; ring
  have idrift : Integrable drift P := by
    apply ((integrable_condExp (m := g) (f := ψ) (μ := P)).sub
      (integrable_condExp (m := g) (f := A) (μ := P))).congr
    filter_upwards [bias] with ω h
    change P[ψ|g] ω-P[A|g] ω = drift ω
    rw [h]; dsimp [drift]; ring
  have scoreMean := (integral_condExp hg (f := ψ) (μ := P)).symm.trans (integral_congr_ae bias)
  change (∫ ω, ψ ω ∂P) = ∫ ω, P[A|g] ω+drift ω ∂P at scoreMean
  rw [integral_add integrable_condExp idrift,integral_condExp hg] at scoreMean
  have sub : Integrable (fun ω => ψ ω-drift ω) P := ip.sub idrift
  rw [integral_sub sub (integrable_const _),integral_sub ip idrift,scoreMean]
  simp

end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- Chapter 14 simulation. Relative to one period's marginal variance, the
variance of the equally weighted twelve-period pre-treatment average is the
mean of the 144 AR(1) correlations. Its reciprocal gives the independent
period count with the same precision. -/
theorem twelvePeriodARPrecision :
    let fraction := (∑ i : Fin 12, ∑ j : Fin 12,
      (1/2 : ℚ) ^ Nat.dist i.val j.val) / 12^2
    fraction = 3641/16384 ∧ 1/fraction = 16384/3641 := by
  decide +kernel
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- For the pre-period least-squares fit with a squared-norm penalty, a
gradient lower bound attained on every active donor certifies optimality.
X and y may be time-demeaned to profile out the matching intercept. -/
theorem syntheticDiDSimplexCertificate {T I : Type*} [Fintype T] [Fintype I]
    (X : Matrix T I ℝ) (y : T → ℝ) (w q : I → ℝ) (r level : ℝ) (hr : 0 ≤ r)
    (sw : ∑ i, w i = 1) (sq : ∑ i, q i = 1) (hq : ∀ i, 0 ≤ q i)
    (lower : ∀ i, level ≤ r*w i - (Xᵀ *ᵥ (y-X *ᵥ w)) i)
    (active : ∀ i, w i * (r*w i - (Xᵀ *ᵥ (y-X *ᵥ w)) i - level) = 0) :
    OLS.ssr X y w + r*(w ⬝ᵥ w) + r*((q-w) ⬝ᵥ (q-w)) ≤
      OLS.ssr X y q + r*(q ⬝ᵥ q) := by
  let g := Xᵀ *ᵥ (y-X *ᵥ w)
  have one i : level*(q i-w i) ≤ (r*w i-g i)*(q i-w i) := by
    dsimp only [g]
    nlinarith [mul_nonneg (hq i) (sub_nonneg.mpr (lower i)), active i]
  have lin := sum_le_sum (s := univ) (fun i _ => one i)
  simp only [mul_sub, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, sw, sq] at lin
  have cancel : w + (q-w) = q := by abel
  have step := OLS.ssr_step X y w (q-w) 1
  simp only [one_smul, cancel, add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, two_mul, mul_one, one_pow, one_mul] at step
  have norm : 0 ≤ (X *ᵥ (q-w)) ⬝ᵥ (X *ᵥ (q-w)) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm q w]
  simp only [dotProduct_sub] at step
  unfold dotProduct at *
  dsimp only [g] at *
  nlinarith
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
open MeasureTheory ProbabilityTheory
/-- With conditionally spherical next-period innovations, donor weights
fitted on the pre-period panel incur exactly the squared distance from
uniform times innovation variance in extra conditional variance. -/
theorem fittedDonorInnovationVariance {I Ω : Type*} [Fintype I] [Nonempty I]
    [DecidableEq I] [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : MeasurableSpace Ω} (hg : g ≤ m₀) (w e : I → Ω → ℝ) (V : ℝ)
    (mw : ∀ i, StronglyMeasurable[g] (w i)) (he : ∀ i, MemLp (e i) 2 P)
    (hp : ∀ i, MemLp (w i*e i) 2 P)
    (mass : ∀ᵐ ω ∂P, ∑ i, w i ω = 1)
    (innov : ∀ᵐ ω ∂P, ∀ i j, P[e i*e j|g] ω-P[e i|g] ω*P[e j|g] ω =
      if i = j then V else 0) :
    condVar g (∑ i, w i*e i) P =ᵐ[P] fun ω =>
      V / Fintype.card I + V * ∑ i, (w i ω - 1 / Fintype.card I)^2 := by
  filter_upwards [fittedWeightConditionalVariance (m₀ := m₀) P hg w e mw he hp, mass, innov]
    with ω hv hm hc
  rw [hv]
  simp_rw [hc, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  have pos : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let u : ℝ := 1 / Fintype.card I
  have expand i : (w i ω-u)^2 = (w i ω*w i ω - (2*u)*w i ω) + u*u := by ring
  change _ = V / Fintype.card I + V * ∑ i, (w i ω-u)^2
  simp_rw [expand]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, sum_const, card_univ,
    nsmul_eq_mul, ← sum_mul]
  dsimp [u]
  field_simp
  <;> ring
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
open MeasureTheory ProbabilityTheory
/-- The six-period post-treatment mean at persistence 1/2, conditional on
the last pre-period state x 0. Innovations are indexed from zero. -/
 
theorem sixPeriodARMean (x e : ℕ → ℝ) (ar : ∀ t, x (t+1) = x t / 2 + e t) :
    (∑ t ∈ range 6, x (t+1))/6 = 21/128*x 0 +
      21/64*e 0 + 31/96*e 1 + 5/16*e 2 + 7/24*e 3 + 1/4*e 4 + 1/6*e 5 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num at *
  linarith [ar 0, ar 1, ar 2, ar 3, ar 4, ar 5]

/-- For conditionally orthogonal centered post-period shocks with the same
innovation variance V, the six-period post-average innovation has variance
(5959/12288)V given the pre-period panel. -/
theorem sixPeriodARInnovationVariance {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {g : MeasurableSpace Ω} (hg : g ≤ m₀) (e : Fin 6 → Ω → ℝ) (V : ℝ)
    (he : ∀ i, MeasureTheory.MemLp (e i) 2 P)
    (cov : ∀ᵐ ω ∂P, ∀ i j, P[e i*e j|g] ω-P[e i|g] ω*P[e j|g] ω =
      if i = j then V else 0) :
    let a : Fin 6 → ℝ := ![21/64,31/96,5/16,7/24,1/4,1/6]
    ProbabilityTheory.condVar g (∑ i, (fun _ : Ω => a i)*e i) P =ᵐ[P]
      fun _ => (5959/12288)*V := by
  intro a
  have h := fittedWeightConditionalVariance (m₀ := m₀) P hg (fun i _ => a i) e
    (fun _ => stronglyMeasurable_const) he (fun i => (he i).const_mul _)
  filter_upwards [h,cov] with ω hv hc
  rw [hv]
  simp_rw [hc, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  simp [Fin.sum_univ_succ, a]
  <;> ring
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
open MeasureTheory
/-- Counterfactual treated post mean from donor post means plus the fitted
pre-period average of treated-minus-donor gaps. Either margin may be fitted. -/
noncomputable def sdidPrediction {I T Ω : Type*} [Fintype I] [Fintype T]
    (w : I → Ω → ℝ) (l : T → Ω → ℝ) (post : I → Ω → ℝ)
    (treated : T → Ω → ℝ) (pre : I → T → Ω → ℝ) : Ω → ℝ :=
  fun ω => (∑ i, w i ω * post i ω) +
    ∑ t, l t ω * (treated t ω - ∑ i, w i ω * pre i t ω)

/-- With the same treated post observations, two SDID margin choices differ
in ATT risk exactly by their prediction risks for the conditional untreated
treated-group post mean. The fitting information can include donor post
outcomes as well as the whole pre-period panel. -/
theorem sdidMarginRiskDifference {I T Ω : Type*} [Fintype I] [Fintype T]
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : MeasurableSpace Ω} (hg : g ≤ m₀) (Y : Ω → ℝ) (att : ℝ)
    (w₁ w₂ : I → Ω → ℝ) (l₁ l₂ : T → Ω → ℝ) (post : I → Ω → ℝ)
    (treated : T → Ω → ℝ) (pre : I → T → Ω → ℝ) (hy : MemLp Y 2 P) :
    let A := sdidPrediction w₁ l₁ post treated pre
    let B := sdidPrediction w₂ l₂ post treated pre
    MemLp A 2 P → MemLp B 2 P → StronglyMeasurable[g] A → StronglyMeasurable[g] B →
    (∫ ω, (Y ω + att - A ω - att)^2 ∂P) - (∫ ω, (Y ω + att - B ω - att)^2 ∂P) =
      (∫ ω, (P[Y|g] ω - A ω)^2 ∂P) - ∫ ω, (P[Y|g] ω - B ω)^2 ∂P := by
  intro A B ha hb ma mb
  simp_rw [show ∀ y a : ℝ, y + att - a - att = y-a by intros; ring]
  rw [Population.cefRisk (m₀ := m₀) hg hy ha ma, Population.cefRisk (m₀ := m₀) hg hy hb mb]
  ring
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- Under uniform margins the chapter's mean slope imbalance (0.12)
accumulates across nine periods between the pre and post centroids. -/
theorem uniformSlopeDesignBias :
    (12/100 : ℚ) * ((∑ t : Fin 6, (13 + (t.val : ℚ)))/6 -
      (∑ t : Fin 12, (1 + (t.val : ℚ)))/12) = 27/25 := by decide +kernel

/-- The slope component with arbitrary simplex weights on dates 1–12.
Even putting all mass on date 12 leaves 3.5 periods to the post centroid.
This is a bound on the structural component conditional on the realized
slope gap, allowing weights chosen on the observed panel. -/
theorem fittedTimeSlopeBounds (w : Fin 12 → ℝ) (hw : ∀ t, 0 ≤ w t)
    (mass : ∑ t, w t = 1) (gap : ℝ) (hg : 0 ≤ gap) :
    let pre := ∑ t, w t * (1 + (t.val : ℝ))
    7/2*gap ≤ gap*(31/2-pre) ∧ gap*(31/2-pre) ≤ 29/2*gap := by
  intro pre
  have lo : ∑ t, w t * 1 ≤ pre := sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hw t)
  have hi : pre ≤ ∑ t, w t * 12 := sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (by have h : (t.val : ℝ) < 12 := by exact_mod_cast t.isLt
                                  have h' : t.val ≤ 11 := by omega
                                  have : (t.val : ℝ) ≤ 11 := by exact_mod_cast h'
                                  linarith) (hw t)
  rw [← sum_mul, mass] at lo hi
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi hg]
  · nlinarith [mul_le_mul_of_nonneg_left lo hg]
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- Exact overlap for scalar donor trends. The target is attainable with
simplex weights exactly on the interval between the two extreme slopes,
including the case of identical donor slopes. -/
theorem donorSlopeOverlap {I : Type*} [Fintype I] (s : I → ℝ) (lo hi : I)
    (low : ∀ i, s lo ≤ s i) (high : ∀ i, s i ≤ s hi) (target : ℝ) :
    (∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i*s i = target) ↔
      s lo ≤ target ∧ target ≤ s hi := by
  classical
  constructor
  · rintro ⟨w, hw, hm, htarget⟩
    subst target
    have bound (c : ℝ) : ∑ i, w i*c = c := by rw [← sum_mul, hm, one_mul]
    exact ⟨(bound _).symm.le.trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (low i) (hw i)), (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (high i) (hw i)).trans (bound _).le⟩
  · rintro ⟨hl, hh⟩
    by_cases same : s hi = s lo
    · refine ⟨fun i => if i = lo then 1 else 0, fun i => by by_cases h : i = lo <;> simp [h], by simp, ?_⟩
      simp [ite_mul]
      linarith
    · have pos : 0 < s hi - s lo := by have := low hi; exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm same))
      let a := (target-s lo)/(s hi-s lo)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) pos.le
      have hb : a ≤ 1 := (div_le_one pos).mpr (by linarith)
      refine ⟨fun i => (if i = lo then 1-a else 0) + (if i = hi then a else 0),
        fun i => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith), ?_, ?_⟩
      · simp [sum_add_distrib]
      · simp [add_mul, ite_mul, sum_add_distrib]
        dsimp [a]
        field_simp [pos.ne']
        <;> ring
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- A data-dependent simplex match on measured slopes transfers to true
slopes with a loss bounded by the treated measurement error and the
weighted donor measurement errors. This holds on each realized panel. -/
theorem measuredSlopeBalance {I : Type*} [Fintype I] (w s measured : I → ℝ)
    (target observed : ℝ) (hw : ∀ i, 0 ≤ w i) :
    |target - ∑ i, w i*s i| ≤ |observed - ∑ i, w i*measured i| +
      |target-observed| + ∑ i, w i*|measured i-s i| := by
  have split : target - ∑ i, w i*s i =
      (observed - ∑ i, w i*measured i) + (target-observed) +
      ∑ i, w i*(measured i-s i) := by
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  rw [split]
  apply (abs_add_le ..).trans
  apply add_le_add (abs_add_le ..)
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]

/-- When all slope estimates are accurate to δ and the observed gap is at
most η, the underlying gap is at most η + 2δ, including for fitted weights. -/
theorem fittedSlopeBalance {I : Type*} [Fintype I] (w s measured : I → ℝ)
    (target observed δ η : ℝ) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (donors : ∀ i, |measured i-s i| ≤ δ) (treated : |target-observed| ≤ δ)
    (fit : |observed - ∑ i, w i*measured i| ≤ η) :
    |target - ∑ i, w i*s i| ≤ η + 2*δ := by
  have noise := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (donors i) (hw i)
  rw [← sum_mul, mass, one_mul] at noise
  exact (measuredSlopeBalance w s measured target observed hw).trans (by linarith)
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- Exact covariance calculation for a single unit's OLS slope on the
twelve pre-period dates. The innovation SD is 2/5, persistence is 1/2,
and the stationary marginal variance is 16/75. The weights annihilate
the intercept and reproduce the unit time trend. -/
theorem prePeriodSlopeNoise :
    let w := fun i : Fin 12 => ((i.val : ℚ)-11/2)/143
    (∑ i, w i) = 0 ∧ (∑ i, w i*((i.val : ℚ)+1)) = 1 ∧
    (∑ i, ∑ j, w i*w j*(16/75)*(1/2)^Nat.dist i.val j.val) =
      401333/130873600 := by
  decide +kernel
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- In the chapter's 12-pre, 6-post slope design, a treated slope exceeding
every donor slope by at least d leaves at least 3.5d of trend bias for
every realized pair of simplex margins, including outcome-fitted margins. -/
theorem slopeBiasOutsideDonorRange {I : Type*} [Fintype I]
    (s w : I → ℝ) (target d : ℝ) (hd : 0 ≤ d) (outside : ∀ i, d ≤ target - s i)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (l : Fin 12 → ℝ) (hl : ∀ t, 0 ≤ l t) (timeMass : ∑ t, l t = 1) :
    7/2*d ≤ (target - ∑ i, w i*s i)*(31/2 - ∑ t, l t*(1 + (t.val : ℝ))) := by
  have bound := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (outside i) (hw i)
  simp_rw [mul_sub] at bound
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, mass, one_mul, one_mul] at bound
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 7/2)).trans
    (fittedTimeSlopeBounds l hl timeMass _ (hd.trans bound)).1
end EconometricsGuide.OutcomeWeights

namespace EconometricsGuide.OutcomeWeights
/-- For the chapter's 400 simulation replications, the reported sample SD
uses denominator 399. Squared RMSE is squared bias plus 399/400 times
sample variance, even when the weights are fitted anew on every panel. -/
theorem simulationMarginMSE (err : Fin 400 → ℝ) (bias variance : ℝ)
    (meanError : ∑ r, err r = 400*bias)
    (sampleVariance : ∑ r, (err r-bias)^2 = 399*variance) :
    (∑ r, (err r)^2)/400 = bias^2 + 399/400*variance := by
  have expand (r : Fin 400) : (err r-bias)^2 =
      (err r)^2 - (2*bias)*err r + bias^2 := by ring
  simp_rw [expand] at sampleVariance
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, meanError] at sampleVariance
  simp at sampleVariance
  linarith

/-- Strict order of four positive RMSEs when their three-decimal rounded
values have successive gaps exceeding one unit in the last place. -/
private theorem roundedRMSEOrder (a b c d A B C D : ℝ)
    (ha : |a-A| ≤ 1/2000) (hb : |b-B| ≤ 1/2000)
    (hc : |c-C| ≤ 1/2000) (hd : |d-D| ≤ 1/2000)
    (ab : A+1/1000 < B) (bc : B+1/1000 < C) (cd : C+1/1000 < D) :
    a < b ∧ b < c ∧ c < d := by
  rw [abs_le] at ha hb hc hd
  exact ⟨by linarith, by linarith, by linarith⟩

/-- RMSE ordering for the two realized simulation tables. The arguments
are the unrounded values and only their displayed precision is used. -/
theorem simulationMarginRanks (fTime fBoth fUnit fDiD sTime sBoth sUnit sDiD : ℝ)
    (ft : |fTime-0.296| ≤ 1/2000) (fb : |fBoth-0.302| ≤ 1/2000)
    (fu : |fUnit-0.379| ≤ 1/2000) (fd : |fDiD-0.833| ≤ 1/2000)
    (st : |sTime-0.573| ≤ 1/2000) (sb : |sBoth-0.453| ≤ 1/2000)
    (su : |sUnit-0.645| ≤ 1/2000) (sd : |sDiD-1.120| ≤ 1/2000) :
    (fTime < fBoth ∧ fBoth < fUnit ∧ fUnit < fDiD) ∧
    (sBoth < sTime ∧ sTime < sUnit ∧ sUnit < sDiD) :=
  ⟨roundedRMSEOrder _ _ _ _ _ _ _ _ ft fb fu fd (by norm_num) (by norm_num) (by norm_num),
   roundedRMSEOrder _ _ _ _ _ _ _ _ sb st su sd (by norm_num) (by norm_num) (by norm_num)⟩
end EconometricsGuide.OutcomeWeights
