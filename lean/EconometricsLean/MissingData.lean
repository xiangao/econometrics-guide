import Mathlib
import EconometricsLean.Consistency
import EconometricsLean.Panel
open Finset Real
namespace EconometricsGuide.MissingData
variable {M I J : Type*} [Fintype M] [Fintype J]

/-- Mean imputation preserves the observed mean and centered cross-product.
The completed sample covariance therefore uses the observed cross-product
with the larger completed-sample denominator, even if the companion
variable has a different mean among the missing cases. -/
theorem meanImputationCovariance {ι : Type*} [DecidableEq ι]
    (sample observed : Finset ι) (subset : observed ⊆ sample)
    (nonempty : observed.Nonempty) (x y : ι → ℝ) :
    let mx := (∑ i ∈ observed, x i) / observed.card
    let my := (∑ i ∈ observed, y i) / observed.card
    let fullY := (∑ i ∈ sample, y i) / sample.card
    let fill := fun i => if i ∈ observed then x i else mx
    (∑ i ∈ sample, fill i) / sample.card = mx ∧
    (∑ i ∈ sample, (fill i-mx)*(y i-fullY)) =
      ∑ i ∈ observed, (x i-mx)*(y i-my) := by
  intro mx my fullY fill
  have nh : (observed.card : ℝ) ≠ 0 := by exact_mod_cast nonempty.card_ne_zero
  have ns : (sample.card : ℝ) ≠ 0 := by exact_mod_cast (nonempty.mono subset).card_ne_zero
  have centered : (∑ i ∈ observed, (x i-mx)) = 0 := by
    simp [Finset.sum_sub_distrib, mx, nh, mul_div_cancel₀, mul_div_assoc']
  have filled : (∑ i ∈ sample, (fill i-mx)) = 0 := by
    rw [← centered]
    apply (Finset.sum_subset subset (fun i _ h => by simp [fill,h])).symm.trans
    apply Finset.sum_congr rfl
    intro i hi
    simp [fill, hi]
  constructor
  · rw [Finset.sum_sub_distrib] at filled
    simp only [Finset.sum_const, nsmul_eq_mul] at filled
    apply (div_eq_iff ns).mpr
    linarith [mul_comm mx (sample.card : ℝ)]
  · rw [← Finset.sum_subset subset (f := fun i => (fill i-mx)*(y i-fullY))
      (fun i _ h => by simp [fill,h])]
    calc
      _ = ∑ i ∈ observed, ((x i-mx)*(y i-my) + (x i-mx)*(my-fullY)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [fill, if_pos hi]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, centered]; ring

/-- Ch. 12. On a finite outcome space, MAR makes the missingness factor
constant over the possible completions of each observed record.
With distinct model parameters, a positive factor preserves likelihood ordering. -/
theorem marLikelihood (joint : M → J → ℝ) (response : M → ℝ) :
    (∏ i, ∑ j, joint i j * response i) =
      (∏ i, response i) * ∏ i, ∑ j, joint i j := by
  simp only [← Finset.sum_mul, Finset.prod_mul_distrib]
  exact mul_comm _ _

theorem marOrdering (p q : M → J → ℝ) (response : M → ℝ) (hr : ∀ i, 0 < response i) :
    (∏ i, ∑ j, p i j * response i) ≤ (∏ i, ∑ j, q i j * response i) ↔
    (∏ i, ∑ j, p i j) ≤ ∏ i, ∑ j, q i j := by
  rw [marLikelihood, marLikelihood, mul_le_mul_iff_of_pos_left (Finset.prod_pos fun i _ => hr i)]

/-- The covariance form of Rubin's pooling rule reduces in any contrast
to its within- and between-imputation scalar variances. -/
theorem pooledContrast [Fintype I] (W B : Matrix I I ℝ) (c : I → ℝ) (m : ℕ) :
    dotProduct c ((W + (1+1/(m:ℝ)) • B).mulVec c) =
      dotProduct c (W.mulVec c) + (1+1/(m:ℝ))*dotProduct c (B.mulVec c) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]

open MeasureTheory
open scoped ENNReal

/-- The observed law is the marginal obtained by integrating the joint
density over the missing coordinates. The base measures may be continuous. -/
theorem observedMarginalDensity {O U : Type*} [MeasurableSpace O] [MeasurableSpace U]
    (μ : Measure O) (ν : Measure U) [SFinite μ] [SFinite ν]
    (f : O × U → ℝ≥0∞) (mf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (fun o => ∫⁻ u, f (o,u) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),withDensity_apply _ hs]
  rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set U) by ext; simp]
  rw [setLIntegral_prod _ mf.aemeasurable]
  simp

/-- At each observed record, MAR gives the same response factor for almost
every completion. Records may have different missing-coordinate spaces. -/
theorem continuousMARLikelihood {R Θ : Type*} [Fintype R] {U : R → Type*}
    [∀ i, MeasurableSpace (U i)] (ν : ∀ i, Measure (U i))
    (f : Θ → (i : R) → U i → ℝ) (r : (i : R) → U i → ℝ)
    (response : R → ℝ) (mar : ∀ i, r i =ᵐ[ν i] fun _ => response i) (θ : Θ) :
    (∏ i, ∫ u, f θ i u*r i u ∂ν i) =
      (∏ i, response i)*(∏ i, ∫ u, f θ i u ∂ν i) := by
  have term i : (∫ u, f θ i u*r i u ∂ν i) = (∫ u, f θ i u ∂ν i)*response i := by
    rw [← integral_mul_const]
    exact integral_congr_ae ((mar i).mono fun u h => congrArg (f θ i u * ·) h)
  simp only [term,Finset.prod_mul_distrib,mul_comm]

/-- With separate response parameters, positive MAR factors preserve every
global maximizer of the observed-data likelihood at fixed response parameters. -/
theorem continuousMARMaximizers {R Θ : Type*} [Fintype R] {U : R → Type*}
    [∀ i, MeasurableSpace (U i)] (ν : ∀ i, Measure (U i))
    (f : Θ → (i : R) → U i → ℝ) (r : (i : R) → U i → ℝ)
    (response : R → ℝ) (mar : ∀ i, r i =ᵐ[ν i] fun _ => response i)
    (pos : ∀ i, 0 < response i) (θ : Θ) :
    (∀ θ', (∏ i, ∫ u, f θ' i u*r i u ∂ν i) ≤ ∏ i, ∫ u, f θ i u*r i u ∂ν i) ↔
    (∀ θ', (∏ i, ∫ u, f θ' i u ∂ν i) ≤ ∏ i, ∫ u, f θ i u ∂ν i) := by
  simp_rw [continuousMARLikelihood ν f r response mar]
  simp only [mul_le_mul_iff_of_pos_left (Finset.prod_pos fun i _ => pos i)]

/-- With a factored prior and a separate response parameter, marginalizing
that parameter cancels its contribution from posterior event probabilities.
L is the outcome likelihood times its prior density. R is the response
likelihood times its own prior density. -/
theorem ignorablePosterior {Θ H : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
    (μ : Measure Θ) (ν : Measure H) [SFinite μ] [SFinite ν]
    (L : Θ → ℝ) (R : H → ℝ) (event : Set Θ) (nonnull : (∫ h, R h ∂ν) ≠ 0) :
    (∫ z : Θ × H, event.indicator L z.1*R z.2 ∂μ.prod ν)/
      (∫ z : Θ × H, L z.1*R z.2 ∂μ.prod ν) =
      (∫ θ, event.indicator L θ ∂μ)/(∫ θ, L θ ∂μ) := by
  rw [integral_prod_mul (event.indicator L) R,integral_prod_mul L R]
  exact mul_div_mul_right _ _ nonnull

/-- Updating X from its conditional model retains the current Y marginal. -/
def updateFirst {X Y : Type*} [Fintype X] (p : X → Y → ℝ)
    (q : Y → X → ℝ) : X → Y → ℝ := fun x y => (∑ z, p z y)*q y x

/-- Updating Y from its conditional model retains the current X marginal. -/
def updateSecond {X Y : Type*} [Fintype Y] (p : X → Y → ℝ)
    (q : X → Y → ℝ) : X → Y → ℝ := fun x y => (∑ z, p x z)*q x y

/-- A compatible joint distribution is invariant under either order of
a two-variable imputation sweep. Zero marginal cells are allowed. -/
theorem compatibleImputationSweeps {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → Y → ℝ) (qx : Y → X → ℝ) (qy : X → Y → ℝ)
    (hx : ∀ x y, (∑ z, p z y)*qx y x = p x y)
    (hy : ∀ x y, (∑ z, p x z)*qy x y = p x y) :
    updateSecond (updateFirst p qx) qy = p ∧ updateFirst (updateSecond p qy) qx = p := by
  have a : updateFirst p qx = p := funext fun x => funext (hx x)
  have b : updateSecond p qy = p := funext fun x => funext (hy x)
  exact ⟨by rw [a,b],by rw [b,a]⟩

/-- Counterexample for chained imputation. X is redrawn as a fair coin,
and Y copies X with probability 3/4. After at most two sweeps the joint
laws are different for the two scan orders, for any initial probability table. -/
theorem incompatibleScanOrder (p : Bool → Bool → ℝ)
    (total : ∑ x, ∑ y, p x y = 1) :
    let qx := fun (_ _ : Bool) => (1/2 : ℝ)
    let qy := fun x y : Bool => if x = y then (3/4 : ℝ) else 1/4
    let xy := fun t => updateSecond (updateFirst t qx) qy
    let yx := fun t => updateFirst (updateSecond t qy) qx
    let correlated := fun x y : Bool => if x = y then (3/8 : ℝ) else 1/8
    let uniform := fun (_ _ : Bool) => (1/4 : ℝ)
    xy p = correlated ∧ yx (yx p) = uniform ∧
      xy correlated = correlated ∧ yx uniform = uniform ∧ correlated ≠ uniform := by
  intro qx qy xy yx correlated uniform
  simp only [Fintype.sum_bool] at total
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try
    funext x y
    cases x <;> cases y <;>
      norm_num [xy,yx,updateFirst,updateSecond,Fintype.sum_bool,qx,qy,correlated,uniform] <;> linarith
  intro eqn
  have h := congrFun (congrFun eqn true) true
  norm_num [correlated,uniform] at h

/-- No normalized joint probability table has the two conditional models
in the scan-order example. -/
theorem incompatibleConditionals (p : Bool → Bool → ℝ) (total : ∑ x, ∑ y, p x y = 1) :
    ¬ ((∀ x y, (∑ z, p z y)*(1/2 : ℝ) = p x y) ∧
       (∀ x y, (∑ z, p x z)*(if x = y then (3/4 : ℝ) else 1/4) = p x y)) := by
  rintro ⟨hx,hy⟩
  have fixed := compatibleImputationSweeps p (fun _ _ => (1/2 : ℝ))
    (fun x y => if x = y then (3/4 : ℝ) else 1/4) hx hy
  obtain ⟨forward,reverse,_,_,ne⟩ := incompatibleScanOrder p total
  dsimp only at forward reverse
  rw [fixed.1] at forward
  rw [fixed.2,fixed.2] at reverse
  exact ne (forward.symm.trans reverse)

/-- With no covariates, the observed binary-outcome law can agree for a MAR
model and a non-MAR model. The parameter a is the hidden mass at Y=true.
The two observed outcomes have mass 1/4 each and missingness has mass 1/2. -/
theorem binaryMissingnessUnidentified (a : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1/2) :
    let joint := fun (seen y : Bool) => if seen then (1/4 : ℝ) else if y then a else 1/2-a
    let marginal := fun y => ∑ seen, joint seen y
    let response := fun y => joint true y / marginal y
    (∀ seen y, 0 ≤ joint seen y) ∧ (∑ seen, ∑ y, joint seen y) = 1 ∧
      (∀ y, joint true y = 1/4) ∧ (∑ y, joint false y) = 1/2 ∧
      marginal true = 1/4+a ∧ (response true = response false ↔ a = 1/4) := by
  intro joint marginal response
  refine ⟨?_,?_,fun _ => rfl,?_,?_,?_⟩
  · intro seen y
    cases seen <;> cases y <;> simp [joint] <;> linarith
  · simp [Fintype.sum_bool,joint]; ring
  · simp [Fintype.sum_bool,joint]
  · simp [marginal,Fintype.sum_bool,joint]
  · have t : 0 < (1/4 : ℝ)+a := by linarith
    have f : 0 < (1/4 : ℝ)+(1/2-a) := by linarith
    simp only [response,marginal,Fintype.sum_bool,joint,ite_true,ite_false]
    constructor
    · intro eqn
      change (1/4 : ℝ)/(1/4+a) = (1/4)/(1/4+(1/2-a)) at eqn
      have h := (div_eq_div_iff t.ne' f.ne').mp eqn
      linarith
    · rintro rfl
      norm_num

open MeasureTheory

/-- Repeated-sampling mean squared error of the pooled scalar estimate.
The errors share a diagonal second moment d and an off-diagonal moment c
because all imputations use the same observed sample. -/
theorem pooledImputationRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (hm : 0 < M) (e : Fin M → Ω → ℝ) (lp : ∀ i, MemLp (e i) 2 P)
    (d c : ℝ) (mom : ∀ i j, (∫ ω, e i ω*e j ω ∂P) = if i=j then d else c) :
    (∫ ω, ((∑ i, e i ω)/(M:ℝ))^2 ∂P) = c+(d-c)/M := by
  have nz : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have term (i j : Fin M) : Integrable (fun ω => e i ω*e j ω) P := (lp i).integrable_mul (lp j)
  have expand (ω) : ((∑ i, e i ω)/(M:ℝ))^2 = (∑ i, ∑ j, e i ω*e j ω)/(M:ℝ)^2 := by
    rw [div_pow]
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  have piece (i j : Fin M) : (if i=j then d else c) = (if j=i then d-c else 0)+c := by
    by_cases h : i=j <;> simp [h,eq_comm]
  simp_rw [expand,integral_div,integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => term i j),
    integral_finset_sum _ (fun j _ => term _ j),mom,piece,Finset.sum_add_distrib]
  simp
  field_simp
  ring

/-- The usual M−1 denominator estimates the excess of the diagonal second
moment over the common cross-imputation moment. -/
theorem betweenImputationExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (hm : 1 < M) (e : Fin M → Ω → ℝ) (lp : ∀ i, MemLp (e i) 2 P)
    (d c : ℝ) (mom : ∀ i j, (∫ ω, e i ω*e j ω ∂P) = if i=j then d else c) :
    let avg := fun ω => (∑ i, e i ω)/(M:ℝ)
    (∫ ω, (∑ i, (e i ω-avg ω)^2)/((M:ℝ)-1) ∂P) = d-c := by
  intro avg
  have pos : 0 < M := by omega
  have nz : (M:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have den : (M:ℝ)-1 ≠ 0 := by exact_mod_cast (show (M:ℤ)-1 ≠ 0 by omega)
  have mean := pooledImputationRisk P pos e lp d c mom
  have lm : MemLp avg 2 P := by
    dsimp [avg]; simp only [div_eq_inv_mul]
    exact (memLp_finset_sum Finset.univ fun i _ => lp i).const_mul _
  have split ω : ∑ i, (e i ω-avg ω)^2 = (∑ i, (e i ω)^2)-(M:ℝ)*(avg ω)^2 := by
    have h := EconometricsGuide.Panel.collapseSSR (fun i => e i ω) 0 (by simpa using nz)
    simp only [Fintype.card_fin,sub_zero] at h
    change (∑ i, (e i ω)^2) = _+(M:ℝ)*(avg ω)^2 at h
    linarith
  have diag i : (∫ ω, (e i ω)^2 ∂P) = d := by simpa [pow_two] using mom i i
  simp_rw [split,integral_div]
  rw [integral_sub (integrable_finset_sum _ fun i _ => (lp i).integrable_sq) (lm.integrable_sq.const_mul _),
    integral_const_mul,integral_finset_sum _ (fun i _ => (lp i).integrable_sq)]
  simp only [diag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (∫ ω, (avg ω)^2 ∂P) = _ from mean]
  field_simp
  ring

/-- For scalar imputation errors with common second moments, Rubin's total
variance estimates pooled MSE without bias exactly when the mean reported
within variance plus the expected between variance equals the cross moment. -/
theorem rubinVarianceCalibration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (hm : 1 < M) (e : Fin M → Ω → ℝ) (lp : ∀ i, MemLp (e i) 2 P)
    (d c : ℝ) (mom : ∀ i j, (∫ ω, e i ω * e j ω ∂P) = if i=j then d else c)
    (W : Ω → ℝ) (hw : Integrable W P) :
    let avg := fun ω => (∑ i, e i ω)/(M:ℝ)
    let B := fun ω => (∑ i, (e i ω-avg ω)^2)/((M:ℝ)-1)
    (∫ ω, W ω + (1 + 1/(M:ℝ))*B ω ∂P) = (∫ ω, (avg ω)^2 ∂P) ↔
      (∫ ω, W ω ∂P) + (d-c) = c := by
  intro avg B
  have lm : MemLp avg 2 P := by
    dsimp [avg]; simp only [div_eq_inv_mul]
    exact (memLp_finset_sum Finset.univ fun i _ => lp i).const_mul _
  have hb : Integrable B P :=
    (integrable_finset_sum Finset.univ fun i _ => ((lp i).sub lm).integrable_sq).div_const _
  rw [integral_add hw (hb.const_mul _), integral_const_mul,
    show (∫ ω, B ω ∂P) = d-c from betweenImputationExpectation P hm e lp d c mom,
    show (∫ ω, (avg ω)^2 ∂P) = c+(d-c)/M from pooledImputationRisk P (by omega) e lp d c mom]
  constructor <;> intro h <;> linarith [show (1/(M:ℝ))*(d-c) = (d-c)/M by ring]

/-- Known-variance intercept model, conditional on the observed outcomes.
With r observed and k missing, the completed mean differs from the observed
mean by (k A + R)/(r+k), where A is the parameter draw's deviation and R
is the sum of the missing residual draws. Their cross moment vanishes.
The second moment below equals the observed minus complete information variance. -/
theorem interceptImputationIncrement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r k v : ℝ) (hr : 0 < r) (hk : 0 ≤ k) (A R : Ω → ℝ)
    (ha : MemLp A 2 P) (hb : MemLp R 2 P)
    (haa : (∫ ω, (A ω)^2 ∂P) = v/r) (hrr : (∫ ω, (R ω)^2 ∂P) = k*v)
    (har : (∫ ω, A ω*R ω ∂P) = 0) :
    (∫ ω, ((k*A ω + R ω)/(r+k))^2 ∂P) = v/r - v/(r+k) := by
  have hn : r+k ≠ 0 := by linarith
  have expand ω : ((k*A ω + R ω)/(r+k))^2 =
      ((k^2*(A ω)^2 + (2*k)*(A ω*R ω)) + (R ω)^2)/(r+k)^2 := by rw [div_pow]; congr 1; ring
  simp_rw [expand, integral_div]
  have h1 := ha.integrable_sq.const_mul (k^2)
  have h2 : Integrable (fun ω => (2*k)*(A ω*R ω)) P := (ha.integrable_mul hb).const_mul (2*k)
  have hs : Integrable (fun ω => k^2*(A ω)^2 + (2*k)*(A ω*R ω)) P := h1.add h2
  rw [integral_add hs hb.integrable_sq, integral_add h1 h2,
    integral_const_mul, integral_const_mul, haa, har, hrr]
  field_simp [hr.ne', hn]
  ring

open Real Set ProbabilityTheory

/-- Integrate the conditional second moment h·νs²/x over the chi-square
density for x. Here h is the variance multiplier for a regression contrast. -/
theorem varianceDrawContrastMoment (ν s2 h : ℝ) (hν : 2 < ν) :
    (∫ x in Ioi (0:ℝ), gammaPDFReal (ν/2) (1/2) x * (h*ν*s2/x)) =
      h*s2*(ν/(ν-2)) := by
  let a := ν/2-1
  have ha : 0 < a := by dsimp [a]; linarith
  have hv : ν/2 = a+1 := by dsimp [a]; ring
  have rate : (0:ℝ) < 1/2 := by norm_num
  have eqn (x : ℝ) (hx : 0 < x) :
      gammaPDFReal (ν/2) (1/2) x * (h*ν*s2/x) =
        ((1/2:ℝ)^(a+1)/Gamma (a+1)*(h*ν*s2)) *
          (x^(a-1)*exp (-((1/2)*x))) := by
    rw [gammaPDFReal, if_pos hx.le, hv, add_sub_cancel_right,
      show x^(a-1) = x^a/x from Real.rpow_sub_one hx.ne' _]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi eqn, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi ha rate, Real.Gamma_add_one ha.ne',
    Real.rpow_add_one rate.ne']
  rw [one_div, one_div, inv_inv, Real.inv_rpow (by positivity : (0:ℝ) ≤ 2)]
  field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a).ne', (by linarith : ν-2 ≠ 0)]
  dsimp [a]
  ring
open Matrix
/-- Conditional on the variance draw, the missing responses have covariance
in variance units I + X A⁻¹ Xᵀ. Propagating it through the completed OLS
fit gives the observed minus complete inverse Gram matrix. -/
theorem regressionImputationCovariance {o m p : Type*} [Fintype o] [Fintype m]
    [Fintype p] [DecidableEq p] [DecidableEq m]
    (Z : Matrix o p ℝ) (X : Matrix m p ℝ)
    (ha : IsUnit (Zᵀ * Z).det) (hg : IsUnit (Zᵀ * Z + Xᵀ * X).det) :
    let A := Zᵀ * Z
    let G := A + Xᵀ * X
    G⁻¹ * (Xᵀ * (1 + X * A⁻¹ * Xᵀ) * X) * G⁻¹ = A⁻¹ - G⁻¹ := by
  intro A G
  let K := Xᵀ * X
  have hleft : A * A⁻¹ = 1 := mul_nonsing_inv _ ha
  have hright : A⁻¹ * A = 1 := nonsing_inv_mul _ ha
  have cross : Xᵀ * (1 + X * A⁻¹ * Xᵀ) * X = K + K * A⁻¹ * K := by
    simp [K, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have middle : K + K * A⁻¹ * K = G * A⁻¹ * G - G := by
    change _ = (A+K)*A⁻¹*(A+K)-(A+K)
    rw [add_mul, hleft, add_mul, one_mul, mul_add, Matrix.mul_assoc K A⁻¹ A, hright, mul_one]
    abel
  rw [cross, middle, mul_sub, sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hg, one_mul, one_mul,
    Matrix.mul_assoc, mul_nonsing_inv _ hg, mul_one]
/-- With a correctly specified conditional mean, selection on covariates
preserves the population regression score. Strata have mass p and retention
probability r. Within each stratum q gives the conditional outcome masses. -/
theorem completeCaseNormalEquations {S Y K : Type*} [Fintype S] [Fintype Y] [Fintype K]
    (p r : S → ℝ) (q y : S → Y → ℝ) (x : S → K → ℝ) (β : K → ℝ)
    (mean : ∀ s, ∑ j, q s j * (y s j - dotProduct (x s) β) = 0) :
    ∀ k, ∑ s, ∑ j, (p s * q s j * r s) * x s k * (y s j - dotProduct (x s) β) = 0 := by
  intro k
  apply sum_eq_zero
  intro s _
  calc
    _ = ∑ j, (p s * r s * x s k) * (q s j * (y s j - dotProduct (x s) β)) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [← mul_sum, mean, mul_zero]

/-- The selected score identifies the original coefficient when the
selected covariate Gram matrix is nonsingular. -/
theorem completeCaseIdentification {S Y K : Type*} [Fintype S] [Fintype Y] [Fintype K]
    [DecidableEq K] (p r : S → ℝ) (q y : S → Y → ℝ) (x : S → K → ℝ) (β : K → ℝ)
    (mean : ∀ s, ∑ j, q s j * (y s j - dotProduct (x s) β) = 0) :
    let w := fun s j => p s * q s j * r s
    let G : Matrix K K ℝ := fun k l => ∑ s, ∑ j, w s j * x s k * x s l
    let b := fun k => ∑ s, ∑ j, w s j * x s k * y s j
    IsUnit G.det → G⁻¹.mulVec b = β := by
  intro w G b rank
  have score : b = G.mulVec β := by
    funext k
    have eqn := completeCaseNormalEquations p r q y x β mean k
    change (∑ s, ∑ j, w s j * x s k * (y s j - dotProduct (x s) β)) = 0 at eqn
    simp only [mul_sub, sum_sub_distrib, sub_eq_zero] at eqn
    change (∑ s, ∑ j, w s j * x s k * y s j) = ∑ l, (∑ s, ∑ j, w s j * x s k * x s l) * β l
    rw [eqn]
    simp only [dotProduct, mul_sum, sum_mul, mul_assoc]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rw [sum_comm]
  rw [score, mulVec_mulVec, nonsing_inv_mul _ rank, one_mulVec]

open Filter ProbabilityTheory
open scoped Topology

/-- Complete-case least squares from retained cell counts. A cell frequency
counts retained records of that type divided by the full sample size.
Pairwise independence is required across records for each cell separately. -/
theorem completeCaseStrongConsistency {S Y K Ω : Type*} [Fintype S] [Fintype Y]
    [Fintype K] [DecidableEq K] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p r : S → ℝ) (q y : S → Y → ℝ) (x : S → K → ℝ) (β : K → ℝ)
    (mean : ∀ s, ∑ j, q s j * (y s j - dotProduct (x s) β) = 0)
    (cell : S → Y → ℕ → Set Ω) (meas : ∀ s j t, MeasurableSet (cell s j t))
    (mass : ∀ s j, P.real (cell s j 0) = p s * q s j * r s) :
    let z := fun s j t => (cell s j t).indicator (fun _ => (1:ℝ))
    let freq := fun n ω s j => (∑ t ∈ range n, z s j t ω)/(n:ℝ)
    let gram := fun (w : S → Y → ℝ) => Matrix.of fun k l => ∑ s, ∑ j, w s j * x s k * x s l
    let rhs := fun (w : S → Y → ℝ) k => ∑ s, ∑ j, w s j * x s k * y s j
    let w := fun s j => p s * q s j * r s
    (∀ s j a b, a ≠ b → IndepFun (z s j a) (z s j b) P) →
    (∀ s j t, IdentDistrib (z s j t) (z s j 0) P P) →
    IsUnit (gram w).det →
    ∀ᵐ ω ∂P, Tendsto (fun n => (gram (freq n ω))⁻¹ *ᵥ rhs (freq n ω)) atTop (𝓝 β) := by
  intro z freq gram rhs w ind ident rank
  have law s j : ∀ᵐ ω ∂P, Tendsto (fun n => freq n ω s j) atTop (𝓝 (w s j)) := by
    have h := strong_law_ae_real (μ := P) (z s j)
      ((integrable_const (1:ℝ)).indicator (meas s j 0)) (ind s j) (ident s j)
    simpa [freq, z, w, integral_indicator (meas s j 0), mass] using h
  filter_upwards [ae_all_iff.mpr fun s => ae_all_iff.mpr (law s)] with ω hw
  have entry (f : S → Y → ℝ) (g : S → Y → ℝ) := tendsto_finset_sum univ fun s _ =>
    tendsto_finset_sum univ fun j _ => ((hw s j).mul_const (f s j)).mul_const (g s j)
  have hg : Tendsto (fun n => gram (freq n ω)) atTop (𝓝 (gram w)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l =>
      entry (fun s _ => x s k) (fun s _ => x s l)
  have hb : Tendsto (fun n => rhs (freq n ω)) atTop (𝓝 (rhs w)) :=
    tendsto_pi_nhds.mpr fun k => entry (fun s _ => x s k) y
  have id := completeCaseIdentification p r q y x β mean rank
  exact id ▸ EconometricsGuide.OLS.momentLimit rank.ne_zero hg hb
/-- On finite support, constant retention multiplies any retained per-row
matrix moment by the retention probability. This applies both to XXᵀ and
to the score outer product uuᵀ, since a binary retention flag squares to itself. -/
theorem retainedMatrixMoment {S K : Type*} [Fintype S] (p : S → ℝ)
    (r : ℝ) (f : S → Matrix K K ℝ) :
    (∑ s, (r*p s) • f s) = r • ∑ s, p s • f s := by
  simp only [Finset.smul_sum, smul_smul]

/-- For independent row retention with probability r>0, both population
moments per original record scale by r. The robust OLS sandwich then scales
by 1/r even for heteroskedastic errors. -/
theorem completeCaseSandwichInflation {K : Type*} [Fintype K] [DecidableEq K]
    (Q V : Matrix K K ℝ) (r : ℝ) (hr : 0 < r) (rank : IsUnit Q.det) :
    (r • Q)⁻¹ * (r • V) * (r • Q)⁻¹ = r⁻¹ • (Q⁻¹ * V * Q⁻¹) := by
  letI := invertibleOfNonzero hr.ne'
  rw [Matrix.inv_smul _ _ rank, invOf_eq_inv]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr.ne']

end EconometricsGuide.MissingData

namespace EconometricsGuide.MissingData
/-- Chapter 12. With response depending only on the stratum, normalizing
the respondent masses within a stratum preserves every outcome probability. -/
theorem respondentConditionalLaw {Y : Type*} [Fintype Y] (p r : ℝ) (q : Y → ℝ)
    (normalized : ∑ j, q j = 1) (observed : 0 < p*r) (j : Y) :
    (p*r*q j)/(∑ k, p*r*q k) = q j := by
  rw [← mul_sum, normalized, mul_one, mul_comm (p*r), mul_div_cancel_right₀ _ observed.ne']

/-- Across strata the change in mean equals the covariance of the response
probability with the conditional outcome mean divided by the response rate.
Inverse response weighting restores the population mean on positive support. -/
theorem respondentMeanSelection {S : Type*} [Fintype S] (p r m : S → ℝ)
    (mass : ∑ s, p s = 1) (positive : ∀ s, p s ≠ 0 → 0 < r s)
    (ratePos : 0 < ∑ s, p s*r s) :
    let rate := ∑ s, p s*r s
    let target := ∑ s, p s*m s
    let selected := (∑ s, p s*r s*m s)/rate
    selected-target = (∑ s, p s*(r s-rate)*(m s-target))/rate ∧
      (∑ s, p s*r s*(m s/r s)) = target := by
  intro rate target selected
  constructor
  · have expand s : p s*(r s-rate)*(m s-target) =
        p s*r s*m s - (p s*r s)*target - (p s*m s)*rate + p s*(rate*target) := by ring
    simp_rw [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    rw [mass, one_mul]
    change (∑ s, p s*r s*m s)/rate-target = ((∑ s, p s*r s*m s)-rate*target-target*rate+rate*target)/rate
    field_simp [show rate ≠ 0 from ratePos.ne']
    <;> ring
  · apply sum_congr rfl
    intro s _
    by_cases h : p s = 0
    · simp [h]
    · field_simp [(positive s h).ne'] <;> ring
end EconometricsGuide.MissingData

namespace EconometricsGuide.MissingData
/-- Rubin's between-imputation covariance, formed from the actual vector
draws. Its quadratic form equals the ordinary sample variance of the
scalar contrast computed separately in each completed data set. -/
theorem betweenCovarianceContrast {K : Type*} [Fintype K] {m : ℕ} (hm : 1 < m)
    (b : Fin m → K → ℝ) (c : K → ℝ) :
    let avg := fun k => (∑ i, b i k)/(m:ℝ)
    let B : Matrix K K ℝ := fun j k =>
      (∑ i, (b i j-avg j)*(b i k-avg k))/((m:ℝ)-1)
    let z := fun i => dotProduct c (b i)
    dotProduct c (B.mulVec c) =
      (∑ i, (z i-(∑ t, z t)/(m:ℝ))^2)/((m:ℝ)-1) := by
  intro avg B z
  have interchange (f : Fin m → K → ℝ) :
      (∑ k, c k*(∑ i, f i k)) = ∑ i, ∑ k, c k*f i k := by
    simp_rw [mul_sum]
    rw [sum_comm]
  have center i : (∑ k, c k*(b i k-avg k)) = z i-(∑ t, z t)/(m:ℝ) := by
    simp only [mul_sub,sum_sub_distrib,avg,mul_div_assoc',← sum_div,z,dotProduct]
    rw [interchange b]
  have row j : (B.mulVec c) j =
      (∑ i, (b i j-avg j)*(∑ k, c k*(b i k-avg k)))/((m:ℝ)-1) := by
    simp only [Matrix.mulVec,dotProduct,B,div_mul_eq_mul_div,← sum_div,sum_mul,mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  change (∑ j, c j*(B.mulVec c) j) = _
  simp_rw [row,← mul_div_assoc,← sum_div]
  rw [interchange (fun i j => (b i j-avg j)*(∑ k, c k*(b i k-avg k)))]
  congr 1
  apply sum_congr rfl
  intro i _
  simp_rw [← mul_assoc,← sum_mul,center,pow_two]
end EconometricsGuide.MissingData

namespace EconometricsGuide.MissingData
open MeasureTheory
/-- With no observed outcome or auxiliary coordinates, integrating a whole
record's normalized density contributes one. Under MAR the full likelihood
also contains its (outcome-parameter-independent) pattern probability. -/
theorem fullyMissingRecord {U Θ : Type*} [MeasurableSpace U] (ν : Measure U)
    (f : Θ → U → ℝ) (normalized : ∀ θ, ∫ u, f θ u ∂ν = 1)
    (L : Θ → ℝ) (r : U → ℝ) (p : ℝ) (mar : r =ᵐ[ν] fun _ => p) (θ : Θ) :
    L θ*(∫ u, f θ u ∂ν) = L θ ∧
    L θ*(∫ u, f θ u*r u ∂ν) = L θ*p := by
  have term : (∫ u, f θ u*r u ∂ν) = (∫ u, f θ u ∂ν)*p := by
    rw [← integral_mul_const]
    exact integral_congr_ae (mar.mono fun u h => congrArg (f θ u * ·) h)
  simp [term, normalized]

/-- One observed success in a Bernoulli model with success probability θ.
The response coin is independent of the outcome at each θ but has
probability 1−θ. Including its likelihood changes the unique maximizer. -/
theorem sharedParameterResponse :
    (∀ θ ∈ Set.Icc (0:ℝ) 1, (∀ t ∈ Set.Icc (0:ℝ) 1, t ≤ θ) ↔ θ = 1) ∧
    (∀ θ ∈ Set.Icc (0:ℝ) 1,
      (∀ t ∈ Set.Icc (0:ℝ) 1, t*(1-t) ≤ θ*(1-θ)) ↔ θ = 1/2) := by
  constructor
  · intro θ h
    exact ⟨fun opt => le_antisymm h.2 (opt 1 ⟨by norm_num,le_rfl⟩),
      fun eq t ht => eq ▸ ht.2⟩
  · intro θ _
    constructor
    · intro opt
      have best := opt (1/2) ⟨by norm_num,by norm_num⟩
      have zero : (θ-1/2)^2 = 0 := by nlinarith [sq_nonneg (θ-1/2)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
    · rintro rfl t _
      nlinarith [sq_nonneg (t-1/2)]
end EconometricsGuide.MissingData

namespace EconometricsGuide.MissingData
/-- A finite counterexample for a main-effects imputation regression when
the analysis allows an interaction. X and Z are independent fair bits,
and the outcome Y is one exactly when X differs from Z. Each (Y,Z)
cell has positive probability. The cell mean of X cannot be additive
in Y and Z even though both are included as predictors. -/
theorem imputationInteractionExample :
    let bit := fun b : Bool => if b then (1:ℚ) else 0
    let mass := fun x y z : Bool => if y = xor x z then (1/4:ℚ) else 0
    let meanX := fun y z => (∑ x, bit x*mass x y z)/(∑ x, mass x y z)
    (∀ y z, (∑ x, mass x y z) = 1/4) ∧
    (∀ y z, meanX y z = bit y + bit z - 2*bit y*bit z) ∧
    ¬ ∃ a b c : ℚ, ∀ y z, meanX y z = a+b*bit y+c*bit z := by
  intro bit mass meanX
  have means : ∀ y z, meanX y z = bit y + bit z - 2*bit y*bit z := by decide +kernel
  refine ⟨by decide +kernel, means, ?_⟩
  rintro ⟨a,b,c,fit⟩
  simp_rw [means] at fit
  have h₀ := fit false false
  have h₁ := fit false true
  have h₂ := fit true false
  have h₃ := fit true true
  norm_num [bit] at h₀ h₁ h₂ h₃
  linarith
end EconometricsGuide.MissingData

namespace EconometricsGuide.MissingData
open MeasureTheory
/-- Chapter 12's data-augmentation posterior at a fixed observed record.
Normalize the complete-data density times the parameter prior jointly over
the parameter and missing coordinates. Integrating out missing values
then gives the parameter posterior using the observed-data likelihood. -/
theorem augmentedPosterior {Θ U : Type*} [MeasurableSpace Θ] [MeasurableSpace U]
    (μ : Measure Θ) (ν : Measure U) [SFinite μ] [SFinite ν]
    (prior : Θ → ℝ) (f : Θ → U → ℝ)
    (hi : Integrable (fun z : Θ × U => prior z.1 * f z.1 z.2) (μ.prod ν)) :
    let weight := fun z : Θ × U => prior z.1 * f z.1 z.2
    let evidence := ∫ z, weight z ∂μ.prod ν
    0 < evidence → (∀ z, 0 ≤ weight z) →
      (∀ z, 0 ≤ weight z / evidence) ∧
      (∫ z, weight z/evidence ∂μ.prod ν) = 1 ∧
      ∀ θ, (∫ u, weight (θ,u)/evidence ∂ν) =
        prior θ*(∫ u, f θ u ∂ν)/(∫ t, prior t*(∫ u, f t u ∂ν) ∂μ) := by
  intro weight evidence pos nonneg
  have marginal : evidence = ∫ t, prior t*(∫ u, f t u ∂ν) ∂μ := by
    change (∫ z, prior z.1*f z.1 z.2 ∂μ.prod ν) = _
    rw [integral_prod _ hi]
    simp_rw [integral_const_mul]
  refine ⟨fun z => div_nonneg (nonneg z) pos.le, ?_, ?_⟩
  · rw [integral_div]
    exact div_self pos.ne'
  · intro θ
    simp only [weight,integral_div,integral_const_mul,marginal]
end EconometricsGuide.MissingData
