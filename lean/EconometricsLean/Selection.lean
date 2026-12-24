import Mathlib
import EconometricsLean.Responses
open MeasureTheory Real Filter Set ProbabilityTheory
open scoped Topology

namespace EconometricsGuide.Selection
/-- Ch. 6, eq. 14. Integrate the first moment of a standard normal above
a cutoff. The derivative and the boundary at infinity are proved explicitly. -/
theorem normalTailMoment (a : ℝ) :
    ∫ x in Ioi a, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 a := by
  let K := (sqrt (2*π))⁻¹
  let g := fun x : ℝ => exp (-(1/2:ℝ)*x^2)
  have pdf (x : ℝ) : gaussianPDFReal 0 1 x = K*g x := by
    simp [gaussianPDFReal,K,g]; ring_nf; simp
  have deriv (x : ℝ) : HasDerivAt (fun t => -g t) (x*g x) x := by
    have h := ((((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp).neg
    convert h using 1
    simp [g]
    ring
  have lim : Tendsto g atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0)
    exact tendsto_pow_atTop (by decide)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => deriv x)
    (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).integrableOn lim.neg
  simp only [neg_zero, sub_neg_eq_add, zero_add] at h
  simp_rw [pdf, show ∀ x : ℝ, x*(K*g x) = K*(x*g x) from fun x => by ring]
  rw [integral_const_mul,h]

/-- The ratio defining the mean of the truncated density is the inverse Mills ratio. -/
theorem truncatedMean (a : ℝ) :
    (∫ x in Ioi a, x*gaussianPDFReal 0 1 x) / (∫ x in Ioi a, gaussianPDFReal 0 1 x) =
    gaussianPDFReal 0 1 a / (∫ x in Ioi a, gaussianPDFReal 0 1 x) := by
  rw [normalTailMoment]

/-- Chapter 6, equation 15. Use the independent standard normal innovation
e in the conditional selection error v = ρz + √(1−ρ²)e at outcome residual
z = (y−μ)/σ. Integrating over all innovations that select the observation
gives the outcome density times a standard normal CDF. -/
theorem selectedOutcomeDensity (y μ η σ ρ : ℝ) (hσ : 0 < σ) (hρ : ρ^2 < 1) :
    let z := (y-μ)/σ
    let s := sqrt (1-ρ^2)
    let φ := gaussianPDFReal 0 1
    (∫ e in {e : ℝ | 0 < η + ρ*z + s*e}, φ z / σ * φ e) =
      φ z / σ * ∫ e in Iic ((η + ρ*z)/s), φ e := by
  intro z s φ
  have hs : 0 < s := sqrt_pos.mpr (sub_pos.mpr hρ)
  have region : {e : ℝ | 0 < η + ρ*z + s*e} = Ioi (-((η + ρ*z)/s)) := by
    ext e
    change 0 < η + ρ*z + s*e ↔ -((η + ρ*z)/s) < e
    rw [← neg_div, div_lt_iff₀ hs]; constructor <;> intro h <;> linarith [mul_comm s e]
  have even (x : ℝ) : φ (-x) = φ x := by simp [φ, gaussianPDFReal]
  rw [region, integral_const_mul]
  congr 1
  simpa only [even, neg_neg] using integral_comp_neg_Ioi (-((η + ρ*z)/s)) φ

/-- Completing the square splits the joint standardized Gaussian exponent
into the observed outcome term and the conditional selection innovation. -/
theorem selectionGaussianExponent (z v ρ : ℝ) (hρ : ρ^2 < 1) :
    (z^2 - 2*ρ*z*v + v^2)/(1-ρ^2) =
      z^2 + ((v-ρ*z)/sqrt (1-ρ^2))^2 := by
  rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hρ.le)]
  field_simp [ne_of_gt (sub_pos.mpr hρ)]
  ring

/-- Equation 15 for a finite independent sample, starting with the product
of the latent Gaussian selection contributions. An unobserved outcome
contributes the lower tail of the marginal standard normal selection error. -/
theorem selectionLogLikelihood {ι : Type*} [Fintype ι] (observed : ι → Bool)
    (y μ η : ι → ℝ) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : ρ^2 < 1) :
    let z := fun i => (y i-μ i)/σ
    let s := sqrt (1-ρ^2)
    let φ := gaussianPDFReal 0 1
    let Φ := fun t => ∫ e in Iic t, φ e
    let selected := fun i => ∫ e in {e : ℝ | 0 < η i + ρ*z i + s*e}, φ (z i)/σ * φ e
    log (∏ i, if observed i then selected i else Φ (-η i)) =
      ∑ i, if observed i then log (φ (z i)/σ) + log (Φ ((η i+ρ*z i)/s)) else log (Φ (-η i)) := by
  intro z s φ Φ selected
  have density (i : ι) : selected i = φ (z i)/σ * Φ ((η i+ρ*z i)/s) :=
    selectedOutcomeDensity _ _ _ _ _ hσ hρ
  have pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero
  have cdf (x : ℝ) : 0 < Φ x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => (pos t).le)
      (integrable_gaussianPDFReal 0 1).integrableOn).2
    have sub : Iic x ⊆ Function.support φ := fun t _ => (pos t).ne'
    rw [inter_eq_self_of_subset_right sub]
    simp
  have outcome (i : ι) := div_pos (pos (z i)) hσ
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    cases h : observed i <;> simp [density, Real.log_mul (outcome i).ne' (cdf _).ne']
  · intro i _
    cases h : observed i <;> simp [density, (cdf _).ne', (outcome i).ne']

/-- Roy switching regression. Given the latent selection shock v, the
regime-specific Gaussian regression line is m + c v with c = ρσ.
Integrating the two lines over their respective selection regions gives
oppositely signed inverse Mills corrections. -/
theorem switchingMeans (η m₁ m₀ c₁ c₀ : ℝ) :
    let φ := gaussianPDFReal 0 1
    let Φ := fun t => ∫ v in Iic t, φ v
    (∫ v in Ioi (-η), (m₁+c₁*v)*φ v) / Φ η = m₁ + c₁*φ η/Φ η ∧
    (∫ v in Iic (-η), (m₀+c₀*v)*φ v) / Φ (-η) = m₀ - c₀*φ η/Φ (-η) := by
  intro φ Φ
  have even (v : ℝ) : φ (-v) = φ v := by simp [φ, gaussianPDFReal]
  have cdf (t : ℝ) : 0 < Φ t := by
    have pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero
    apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => (pos x).le)
      (integrable_gaussianPDFReal 0 1).integrableOn).2
    have sub : Iic t ⊆ Function.support φ := fun x _ => (pos x).ne'
    rw [inter_eq_self_of_subset_right sub]; simp
  have up (t m c : ℝ) :
      (∫ v in Ioi (-t), (m+c*v)*φ v) = m*Φ t + c*φ t := by
    have mass : (∫ v in Ioi (-t), φ v) = Φ t := by
      simpa only [even,neg_neg] using integral_comp_neg_Ioi (-t) φ
    have first : Integrable (fun v : ℝ => v*φ v) := by
      let K := (sqrt (2*π))⁻¹
      have dens (x : ℝ) : φ x = K * exp (-(1/2:ℝ)*x^2) := by
        simp [φ, gaussianPDFReal,K]; ring_nf; simp
      simpa only [dens, mul_left_comm _ K] using
        (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).const_mul K
    simp_rw [show ∀ v : ℝ, (m+c*v)*φ v = m*φ v + c*(v*φ v) from fun v => by ring]
    rw [integral_add ((integrable_gaussianPDFReal 0 1).const_mul m).integrableOn
      (first.const_mul c).integrableOn, integral_const_mul, integral_const_mul, mass,
      show (∫ v in Ioi (-t), v*φ v) = φ (-t) from normalTailMoment _, even]
  constructor
  · rw [up]; field_simp [(cdf η).ne']
  · rw [← integral_comp_neg_Ioi η (fun v => (m₀+c₀*v)*φ v)]
    simp only [even, mul_neg]
    have lower := up (-η) m₀ (-c₀)
    simp only [neg_neg, neg_mul, even] at lower
    rw [lower]; field_simp [(cdf (-η)).ne']; ring

/-- Equations 19–21. The observed regime contrast consists of an intercept
shift, the covariate-dependent slope difference, and both selection terms.
Equal slopes give the common-slope treatment-effects specification. -/
theorem switchingContrast {k : Type*} [Fintype k] (x β₁ β₀ : k → ℝ)
    (η δ c₁ c₀ : ℝ) :
    let φ := gaussianPDFReal 0 1
    let Φ := fun t => ∫ v in Iic t, φ v
    (∫ v in Ioi (-η), (δ + dotProduct x β₁ + c₁*v)*φ v) / Φ η -
      (∫ v in Iic (-η), (dotProduct x β₀ + c₀*v)*φ v) / Φ (-η) =
      δ + dotProduct x (β₁-β₀) + c₁*φ η/Φ η + c₀*φ η/Φ (-η) := by
  intro φ Φ
  have h := switchingMeans η (δ + dotProduct x β₁) (dotProduct x β₀) c₁ c₀
  rw [h.1, h.2, dotProduct_sub]
  ring

open Matrix
open scoped Matrix

/-- Chapter 6, equation 18b. On the selected sample, H contains the fitted
Mills column, c is its population coefficient, and L is the integrated
derivative of that column with respect to the first-stage coefficients.
The normal equations isolate both sources of second-stage sampling error. -/
theorem heckmanCoefficientError {n k p : Type*} [Fintype n] [Fintype k] [Fintype p]
    [DecidableEq k] (H : Matrix n k ℝ) (L : Matrix n p ℝ) (y e mills fitted : n → ℝ)
    (β estimate : k → ℝ) (firstError : p → ℝ) (c : ℝ)
    (model : y = H *ᵥ β + e - c • (fitted-mills))
    (column : fitted-mills = L *ᵥ firstError)
    (normal : Hᵀ *ᵥ (y-H *ᵥ estimate) = 0)
    (rank : IsUnit (Hᵀ*H).det) :
    estimate-β = (Hᵀ*H)⁻¹ *ᵥ (Hᵀ *ᵥ e - c • ((Hᵀ*L) *ᵥ firstError)) := by
  rw [model,column,mulVec_sub,mulVec_sub,mulVec_add,mulVec_smul] at normal
  simp only [mulVec_mulVec] at normal
  have balance : (Hᵀ*H) *ᵥ (estimate-β) = Hᵀ *ᵥ e - c • ((Hᵀ*L) *ᵥ firstError) := by
    rw [mulVec_sub]
    rw [sub_eq_zero] at normal
    rw [← normal]
    abel
  rw [← balance,mulVec_mulVec,nonsing_inv_mul _ rank,one_mulVec]

/-- Given the covariance blocks of the outcome score and first-stage
coefficient error, the adjusted score E − B G has both cross terms and
the variance of the first-stage contribution. -/
theorem heckmanScoreCovariance {k p : Type*} [Fintype k] [Fintype p]
    [DecidableEq k] (B : Matrix k p ℝ) (V : Matrix k k ℝ)
    (C : Matrix k p ℝ) (G : Matrix p p ℝ) :
    let A := Matrix.fromCols (1 : Matrix k k ℝ) (-B)
    A * Matrix.fromBlocks V C Cᵀ G * Aᵀ =
      V - B*Cᵀ - C*Bᵀ + B*G*Bᵀ := by
  intro A
  simp [A, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_fromCols, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Integrating the derivative of −xφ(x) gives the second tail moment
of a standard normal variable above any real cutoff. -/
theorem normalTailSecondMoment (a : ℝ) :
    let φ := gaussianPDFReal 0 1
    (∫ x in Ioi a, x^2*φ x) = (∫ x in Ioi a, φ x) + a*φ a := by
  intro φ
  let K := (sqrt (2*π))⁻¹
  let g := fun x : ℝ => exp (-(1/2:ℝ)*x^2)
  have pdf (x : ℝ) : φ x = K*g x := by simp [φ, gaussianPDFReal,K,g]; ring_nf; simp
  have ig : Integrable g := integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
  have i2 : Integrable (fun x : ℝ => x^2*g x) := by
    simpa [g] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
      (by norm_num : (-1:ℝ) < 2)
  have dg (x : ℝ) : HasDerivAt g (-x*g x) x := by
    convert ((((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp) using 1
    simp [g]; ring
  have deriv (x : ℝ) : HasDerivAt (fun t => -(t*g t)) (x^2*g x-g x) x := by
    convert ((hasDerivAt_id x).mul (dg x)).neg using 1
    simp; ring
  have lim : Tendsto (fun x : ℝ => x*g x) atTop (𝓝 0) := by
    simpa [g] using (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : 0 < (1/2:ℝ)) 1
      ).tendsto_zero_of_tendsto (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => deriv x)
    (i2.sub ig).integrableOn lim.neg
  rw [integral_sub i2.integrableOn ig.integrableOn] at h
  simp only [neg_zero, zero_sub, neg_neg] at h
  simp_rw [pdf, show ∀ x : ℝ, x^2*(K*g x) = K*(x^2*g x) from fun x => by ring]
  rw [integral_const_mul, integral_const_mul]
  rw [sub_eq_iff_eq_add.mp h]
  ring

/-- Conditional variance of the selection disturbance and the resulting
outcome variance after adding the independent innovation variance. -/
theorem selectedErrorVariance (η σ ρ : ℝ) :
    let φ := gaussianPDFReal 0 1
    let p := ∫ x in Ioi (-η), φ x
    let mills := φ η / p
    let v := (∫ x in Ioi (-η), x^2*φ x)/p - mills^2
    v = 1 - mills*(mills + η) ∧
      σ^2*(1-ρ^2) + (ρ*σ)^2*v = σ^2*(1-ρ^2*mills*(mills+η)) := by
  intro φ p mills v
  have hp : 0 < p := by
    have pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero
    apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => (pos t).le)
      (integrable_gaussianPDFReal 0 1).integrableOn).2
    rw [inter_eq_self_of_subset_right (show Ioi (-η) ⊆ Function.support φ from fun x _ => (pos x).ne')]
    simp
  have even : φ (-η) = φ η := by simp [φ, gaussianPDFReal]
  have first : v = 1 - mills*(mills+η) := by
    dsimp only [v, mills]
    rw [show (∫ x in Ioi (-η), x^2*φ x) = p + -η * φ (-η) from normalTailSecondMoment _, even]
    field_simp [hp.ne']; ring
  exact ⟨first, by rw [first]; ring⟩

noncomputable def probitCDF (x : ℝ) := ∫ t in Iic x, gaussianPDFReal 0 1 t
noncomputable def inverseMills (x : ℝ) := gaussianPDFReal 0 1 x / probitCDF x

private theorem probitPositive (x : ℝ) : 0 < probitCDF x := by
  have pos (t : ℝ) := gaussianPDFReal_pos 0 1 t one_ne_zero
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => (pos t).le)
    (integrable_gaussianPDFReal 0 1).integrableOn).2
  rw [inter_eq_self_of_subset_right (show Iic x ⊆ Function.support (gaussianPDFReal 0 1)
    from fun t _ => (pos t).ne')]
  simp

private theorem probitDerivative (x : ℝ) : HasDerivAt probitCDF (gaussianPDFReal 0 1 x) x := by
  let φ := gaussianPDFReal 0 1
  have hi := integrable_gaussianPDFReal 0 1
  have cont : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  have eqn : probitCDF = fun y => (∫ t in (0:ℝ)..y, φ t) + probitCDF 0 := by
    funext y
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  rw [eqn]
  exact (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
    cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt).add_const _

/-- Derivative of the generated regressor with respect to its probit index. -/
theorem inverseMillsDerivative (x : ℝ) :
    HasDerivAt inverseMills (-inverseMills x * (x + inverseMills x)) x := by
  let K := (sqrt (2*π))⁻¹
  have pdf : gaussianPDFReal 0 1 = fun t => K*exp (-(1/2:ℝ)*t^2) := by
    funext t; simp [gaussianPDFReal,K]; ring_nf; simp
  have d : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    rw [pdf]
    convert (((((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp).const_mul K) using 1
    simp; ring
  convert d.div (probitDerivative x) (probitPositive x).ne' using 1
  unfold inverseMills
  field_simp [(probitPositive x).ne']; ring

/-- Probit log-likelihood score for a single observation, including
the sign reversal for a nonselected observation. -/
theorem probitLogScore (x : ℝ) (selected : Bool) :
    HasDerivAt (fun t => log (probitCDF (if selected then t else -t)))
      (if selected then inverseMills x else -inverseMills (-x)) x := by
  cases selected
  · simpa [inverseMills] using (((probitDerivative (-x)).log (probitPositive (-x)).ne').comp x
      (hasDerivAt_id x).neg)
  · simpa [inverseMills] using (probitDerivative x).log (probitPositive x).ne'

/-- The estimated Mills column minus the true column, for every selected
row, is an integrated derivative matrix times the first-stage error. -/
theorem fittedMillsExpansion {n p : Type*} [Fintype p] (W : Matrix n p ℝ)
    (γ fitted : p → ℝ) :
    let a := W *ᵥ γ
    let d := W *ᵥ (fitted-γ)
    let slope := fun z => -inverseMills z * (z + inverseMills z)
    let L := Matrix.of fun i j => (∫ t in (0:ℝ)..1, slope (a i+t*d i)) * W i j
    (fun i => inverseMills ((W *ᵥ fitted) i) - inverseMills (a i)) = L *ᵥ (fitted-γ) := by
  intro a d slope L
  have cm : Continuous inverseMills := continuous_iff_continuousAt.mpr
    (fun t => (inverseMillsDerivative t).continuousAt)
  funext i
  have path (t : ℝ) : HasDerivAt (fun r => inverseMills (a i+r*d i))
      (slope (a i+t*d i)*d i) t := by
    simpa [slope] using (inverseMillsDerivative (a i+t*d i)).comp t
      (((hasDerivAt_id t).mul_const (d i)).const_add (a i))
  have c : Continuous (fun t : ℝ => slope (a i+t*d i)*d i) := by dsimp [slope]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => path t) (c.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at h
  have ed : a i + d i = (W *ᵥ fitted) i := by simp [a,d,mulVec_sub,Pi.sub_apply]
  simp only [one_mul, zero_mul, add_zero, ed] at h
  rw [← h]
  change _ = ∑ j, ((_ * W i j) * (fitted-γ) j)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rfl

/-- Probit score equation at an interior local likelihood maximum. M is
the signed design: keep a selected row and negate a nonselected row. -/
theorem probitNormalEquation {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (M : Matrix n p ℝ) (b : p → ℝ)
    (maximum : IsLocalMax (fun g => ∑ i, log (probitCDF ((M *ᵥ g) i))) b) :
    Mᵀ *ᵥ (fun i => inverseMills ((M *ᵥ b) i)) = 0 := by
  funext j
  let path := fun t : ℝ => b + t • (Pi.single j (1:ℝ) : p → ℝ)
  have start : path 0 = b := by simp [path]
  rw [← start] at maximum
  have along := maximum.comp_continuous (show ContinuousAt path 0 by dsimp [path]; fun_prop)
  have line (i : n) : (fun t => (M *ᵥ path t) i) =
      fun t => (M *ᵥ b) i + t * M i j := by
    funext t; simp [path, mulVec_add, mulVec_smul, mulVec_single_one]
  have derivative (i : n) : HasDerivAt (fun t => log (probitCDF ((M *ᵥ path t) i)))
      (M i j * inverseMills ((M *ᵥ b) i)) 0 := by
    simp_rw [congrFun (line i)]
    have h := (probitLogScore ((M *ᵥ b) i + 0*M i j) true).comp 0
      (((hasDerivAt_id (0:ℝ)).mul_const (M i j)).const_add ((M *ᵥ b) i))
    simpa [Function.comp_def,mul_comm] using h
  exact along.hasDerivAt_eq_zero (HasDerivAt.sum (u := Finset.univ) (fun i _ => derivative i))

/-- First-stage coefficient error at the fitted probit likelihood maximum.
The integrated score derivative is nonsingular by hypothesis. -/
theorem probitCoefficientError {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (M : Matrix n p ℝ) (γ b : p → ℝ)
    (maximum : IsLocalMax (fun g => ∑ i, log (probitCDF ((M *ᵥ g) i))) b) :
    let a := M *ᵥ γ
    let d := M *ᵥ (b-γ)
    let slope := fun z => -inverseMills z * (z + inverseMills z)
    let L := Matrix.of fun i j => (∫ t in (0:ℝ)..1, slope (a i+t*d i)) * M i j
    let H := Mᵀ*L
    IsUnit H.det → b-γ = -(H⁻¹ *ᵥ (Mᵀ *ᵥ (fun i => inverseMills (a i)))) := by
  intro a d slope L H rank
  have expansion := congrArg Mᵀ.mulVec (fittedMillsExpansion M γ b)
  change Mᵀ *ᵥ ((fun i => inverseMills ((M *ᵥ b) i)) - (fun i => inverseMills (a i))) =
    Mᵀ *ᵥ (L *ᵥ (b-γ)) at expansion
  rw [mulVec_sub, probitNormalEquation M b maximum, zero_sub, mulVec_mulVec] at expansion
  change _ = H *ᵥ (b-γ) at expansion
  have solved := congrArg H⁻¹.mulVec expansion.symm
  simpa only [mulVec_mulVec,nonsing_inv_mul _ rank,one_mulVec,mulVec_neg] using solved

/-- The empirical product of two fitted score coordinates converges to its
population expectation. Use one coordinate from each stage for the cross block. -/
theorem fittedScoreProduct {Θ Ω T : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace C(Θ, ℝ)] [BorelSpace C(Θ, ℝ)]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ a b, a ≠ b → IndepFun (X a) (X b) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (f g : T → C(Θ, ℝ)) (meas : Measurable (fun x => f x * g x))
    (env : Integrable (fun ω => f (X 0 ω) * g (X 0 ω)) P)
    (est : ℕ → Ω → Θ) (θ : Θ) (consistent : TendstoInMeasure P est atTop (fun _ => θ)) :
    let sample := fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) (est n ω) * g (X i ω) (est n ω)
    (∀ n, AEStronglyMeasurable (sample n) P) →
    TendstoInMeasure P sample atTop (fun _ => ∫ ω, f (X 0 ω) θ * g (X 0 ω) θ ∂P) := by
  intro sample hm
  have ll := strong_law_ae (fun i ω => f (X i ω) * g (X i ω)) env
    (fun i l h => (ind i l h).comp meas meas) (fun i => (ident i).comp meas)
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro ns hn
  obtain ⟨ms,hs,hf⟩ := (consistent.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hs,?_⟩
  filter_upwards [hf,ll] with ω hfit h
  have eval := continuous_eval.continuousAt.tendsto.comp
    ((((h.comp hn.tendsto_atTop).comp hs.tendsto_atTop)).prodMk_nhds hfit)
  have integ := (ContinuousMap.evalCLM ℝ θ).integral_comp_comm env
  change (∫ ω, f (X 0 ω) θ * g (X 0 ω) θ ∂P) = (∫ ω, f (X 0 ω) * g (X 0 ω) ∂P) θ at integ
  rw [integ]
  simpa [sample,Function.comp_def,ContinuousMap.sum_apply] using eval

/-- The joint coefficient map propagates every score covariance block into
the feasible covariance of the two estimators. -/
theorem feasibleScoreSandwich {Ω j k : Type*} [MeasurableSpace Ω] [Fintype j] [Fintype k]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (fit : ℕ → Ω → (k → j → ℝ) × (j → j → ℝ))
    (G : Matrix k j ℝ) (S : Matrix j j ℝ)
    (consistent : TendstoInMeasure P fit atTop (fun _ => (G,S))) :
    let sandwich := fun u : (k → j → ℝ) × (j → j → ℝ) =>
      (Matrix.of u.1 * Matrix.of u.2 * (Matrix.of u.1)ᵀ : Matrix k k ℝ)
    (∀ n, AEStronglyMeasurable (fun ω => sandwich (fit n ω)) P) →
    TendstoInMeasure (E := k → k → ℝ) P (fun n ω => sandwich (fit n ω)) atTop (fun _ => G*S*Gᵀ) := by
  intro sandwich hm
  have cont : Continuous (fun u : Matrix k j ℝ × Matrix j j ℝ => u.1 * u.2 * u.1ᵀ) :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_transpose
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro ns hn
  obtain ⟨ms,hs,hf⟩ := (consistent.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hs,hf.mono fun ω hω => cont.continuousAt.tendsto.comp hω⟩

/-- The inverse joint derivative has the first-stage correction in the
lower-left block. I and H are the positive-sign probit information and
selected-outcome Gram matrices; B is the generated-column derivative. -/
theorem heckmanJointInverse {p k : Type*} [Fintype p] [Fintype k] [DecidableEq p] [DecidableEq k]
    (I : Matrix p p ℝ) (H : Matrix k k ℝ) (B : Matrix k p ℝ)
    (hi : I.det ≠ 0) (hh : H.det ≠ 0) :
    (fromBlocks I 0 B H)⁻¹ = fromBlocks I⁻¹ 0 (-(H⁻¹*B*I⁻¹)) H⁻¹ := by
  apply inv_eq_left_inv
  simp [fromBlocks_multiply, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh), fromBlocks_one]

/-- Consistency of the feasible two-step covariance from consistent fitted
derivative and score-covariance matrices. Only population diagonal blocks
must be invertible. The two steps may use the same observations. -/
theorem heckmanFeasibleCovariance {Ω p k : Type*} [MeasurableSpace Ω]
    [Fintype p] [Fintype k] [DecidableEq p] [DecidableEq k]
    (P : Measure Ω) [IsProbabilityMeasure P] (I : Matrix p p ℝ) (H : Matrix k k ℝ)
    (B : Matrix k p ℝ) (S : Matrix (p ⊕ k) (p ⊕ k) ℝ) (hi : I.det ≠ 0) (hh : H.det ≠ 0)
    (fit : ℕ → Ω → ((p ⊕ k) → (p ⊕ k) → ℝ) × ((p ⊕ k) → (p ⊕ k) → ℝ))
    (consistent : TendstoInMeasure P fit atTop (fun _ => (fromBlocks I 0 B H,S))) :
    let G := fromBlocks I⁻¹ 0 (-(H⁻¹*B*I⁻¹)) H⁻¹
    let cov := fun u : ((p ⊕ k) → (p ⊕ k) → ℝ) × ((p ⊕ k) → (p ⊕ k) → ℝ) =>
      (Matrix.of u.1)⁻¹ * Matrix.of u.2 * (Matrix.of u.1)⁻¹ᵀ
    (∀ n, AEStronglyMeasurable (fun ω => cov (fit n ω)) P) →
    TendstoInMeasure (E := (p ⊕ k) → (p ⊕ k) → ℝ) P (fun n ω => cov (fit n ω)) atTop
      (fun _ => G*S*Gᵀ) := by
  intro G cov hm
  let D := fromBlocks I 0 B H
  have rank : D.det ≠ 0 := by rw [show D.det = I.det*H.det from det_fromBlocks_zero₁₂ I B H]; exact mul_ne_zero hi hh
  have ci := continuousAt_matrix_inv D (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ rank)
  let transform := fun u : Matrix (p ⊕ k) (p ⊕ k) ℝ × Matrix (p ⊕ k) (p ⊕ k) ℝ =>
    u.1*u.2*u.1ᵀ
  have ct : Continuous transform :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_transpose
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro ns hn
  obtain ⟨ms,hs,h⟩ := (consistent.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hs,h.mono fun ω hω => ?_⟩
  have gain := ci.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hω)
  have sc := continuous_snd.continuousAt.tendsto.comp hω
  have result := ct.continuousAt.tendsto.comp (gain.prodMk_nhds sc)
  change Tendsto _ _ (𝓝 (D⁻¹*S*D⁻¹ᵀ)) at result
  rwa [show D⁻¹ = G from heckmanJointInverse I H B hi hh] at result

/-- For a bounded selected design coordinate and bounded fitted mean,
the outcome score is uniformly square integrable if the outcome is in L².
The design coordinate may include the selection indicator. -/
theorem selectedScoreL2 {Θ Ω : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (y : Ω → ℝ) (hy : MemLp y 2 P) (design mean score : Ω → C(Θ, ℝ))
    (D M : ℝ) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (bounds : ∀ᵐ ω ∂P, ∀ θ, ‖design ω θ‖ ≤ D ∧ ‖mean ω θ‖ ≤ M)
    (eqn : ∀ ω θ, score ω θ = design ω θ * (y ω - mean ω θ))
    (meas : AEStronglyMeasurable score P) : MemLp score 2 P := by
  have env : MemLp (fun ω => D * (‖y ω‖ + M)) 2 P :=
    (hy.norm.add (memLp_const M)).const_mul D
  apply env.mono' meas
  filter_upwards [bounds] with ω h
  apply (ContinuousMap.norm_le _ (mul_nonneg hd (add_nonneg (norm_nonneg _) hm))).2
  intro θ
  rw [eqn, norm_mul]
  exact mul_le_mul (h θ).1 ((norm_sub_le _ _).trans (add_le_add_left (h θ).2 _))
    (norm_nonneg _) hd

/-- A bounded probit index bounds the Mills term uniformly in either
selection branch (the second branch uses the negative index). -/
theorem boundedIndexMills (R : ℝ) (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, |t| ≤ R → |inverseMills t| ≤ L := by
  have hc : Continuous inverseMills :=
    continuous_iff_continuousAt.mpr fun t => (inverseMillsDerivative t).continuousAt
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_le_self hR)) hc.abs.continuousOn
  exact ⟨_, abs_nonneg (inverseMills u), fun t ht => hu (abs_le.mp ht)⟩

/-- A probit score coordinate uses the signed regressor and signed index.
Uniform bounds on both give a uniform L² envelope. -/
theorem probitScoreL2 {Θ Ω : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (z : Ω → ℝ) (index : Ω → Θ → ℝ) (score : Ω → C(Θ, ℝ))
    (D R : ℝ) (hd : 0 ≤ D) (hr : 0 ≤ R)
    (bounds : ∀ᵐ ω ∂P, |z ω| ≤ D ∧ ∀ θ, |index ω θ| ≤ R)
    (eqn : ∀ ω θ, score ω θ = z ω * inverseMills (index ω θ))
    (meas : AEStronglyMeasurable score P) : MemLp score 2 P := by
  obtain ⟨L, hL, bound⟩ := boundedIndexMills R hr
  apply (memLp_const (D * L)).mono' meas
  filter_upwards [bounds] with ω h
  apply (ContinuousMap.norm_le _ (mul_nonneg hd hL)).2
  intro θ
  rw [eqn, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h.1 (bound _ (h.2 θ)) (abs_nonneg _) hd

/-- Uniform L² bounds on two coordinates imply the uniform L¹ hypothesis
of fittedScoreProduct, including its cross-stage block. -/
theorem scoreProductEnvelope {Θ Ω : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Ω] (P : Measure Ω) (f g : Ω → C(Θ, ℝ))
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  memLp_one_iff_integrable.mp (hg.mul hf)

/-- Selected-sample score derivative along a first-stage coefficient direction.
The regressor is x + c λ, with c = 1 for the Mills coordinate and c = 0
for ordinary regressors. The residual is y − xb − δ λ. -/
theorem selectedScoreFirstStageDerivative (η w x c y xb δ t : ℝ) :
    let l := inverseMills (η+t*w)
    let dl := -l*((η+t*w)+l)*w
    HasDerivAt (fun s => (x+c*inverseMills (η+s*w))*(y-xb-δ*inverseMills (η+s*w)))
      (dl*(c*(y-xb-δ*l)-δ*(x+c*l))) t := by
  intro l dl
  have idx : HasDerivAt (fun s => η+s*w) w t := by
    simpa using ((hasDerivAt_id t).mul_const w).const_add η
  have mills := (inverseMillsDerivative (η+t*w)).comp t idx
  have reg := (mills.const_mul c).const_add x
  have resid := (hasDerivAt_const t (y-xb)).sub (mills.const_mul δ)
  convert reg.mul resid using 1 <;> dsimp [l,dl,Function.comp_def] <;> ring

/-- The generated-column Jacobian has an integrable uniform envelope under
bounded design, fitted mean, Mills directional derivative and coefficient,
and an integrable outcome. -/
theorem selectedJacobianEnvelope {Θ Ω : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (y : Ω → ℝ) (hy : Integrable y P) (jac : Ω → C(Θ, ℝ))
    (slope flag mean delta reg : Ω → Θ → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (bound : ∀ᵐ ω ∂P, ∀ θ, |slope ω θ| ≤ K ∧ |flag ω θ| ≤ 1 ∧
      |mean ω θ| ≤ K ∧ |delta ω θ| ≤ K ∧ |reg ω θ| ≤ K)
    (eqn : ∀ ω θ, jac ω θ = slope ω θ *
      (flag ω θ * (y ω - mean ω θ) - delta ω θ * reg ω θ))
    (meas : AEStronglyMeasurable jac P) : Integrable jac P := by
  have env : Integrable (fun ω => K * ((|y ω| + K) + K*K)) P :=
    ((hy.abs.add (integrable_const K)).add (integrable_const (K*K))).const_mul K
  apply env.mono' meas
  filter_upwards [bound] with ω h
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro θ
  obtain ⟨hs,hf,hm,hd,hr⟩ := h θ
  rw [Real.norm_eq_abs, eqn, abs_mul]
  apply mul_le_mul hs _ (abs_nonneg _) hk
  have tri (a b : ℝ) : |a-b| ≤ |a|+|b| := norm_sub_le a b
  apply (tri _ _).trans
  rw [abs_mul, abs_mul]
  apply add_le_add _ (mul_le_mul hd hr (abs_nonneg _) hk)
  simpa using mul_le_mul hf ((tri _ _).trans (add_le_add_left hm _)) (abs_nonneg _) zero_le_one

/-- Stack the probit information, selected Gram matrix, generated-column
derivative and score products in one finite vector. Coordinatewise uniform
integrability on the compact parameter space suffices for joint convergence
when all sample moments use the same fitted parameter and observations. -/
theorem fittedJointMoments {Θ Ω T J : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [Fintype J] [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace C(Θ, ℝ)] [BorelSpace C(Θ, ℝ)]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ a b, a ≠ b → IndepFun (X a) (X b) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (m : J → T → C(Θ, ℝ)) (meas : ∀ j, Measurable (m j))
    (env : ∀ j, Integrable (fun ω => m j (X 0 ω)) P)
    (est : ℕ → Ω → Θ) (θ : Θ) (consistent : TendstoInMeasure P est atTop (fun _ => θ)) :
    let sample := fun (n : ℕ) ω j => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, m j (X i ω) (est n ω)
    (∀ n, AEStronglyMeasurable (sample n) P) →
    TendstoInMeasure P sample atTop (fun _ j => ∫ ω, m j (X 0 ω) θ ∂P) := by
  intro sample hm
  have ll := fun j => strong_law_ae (fun i ω => m j (X i ω)) (env j)
    (fun i l h => (ind i l h).comp (meas j) (meas j)) (fun i => (ident i).comp (meas j))
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro ns hn
  obtain ⟨ms,hs,hf⟩ := (consistent.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hs,?_⟩
  filter_upwards [hf, ae_all_iff.mpr ll] with ω hfit h
  apply tendsto_pi_nhds.mpr
  intro j
  have eval := continuous_eval.continuousAt.tendsto.comp
    (((((h j).comp hn.tendsto_atTop).comp hs.tendsto_atTop)).prodMk_nhds hfit)
  have integ := (ContinuousMap.evalCLM ℝ θ).integral_comp_comm (env j)
  change (∫ ω, m j (X 0 ω) θ ∂P) = (∫ ω, m j (X 0 ω) ∂P) θ at integ
  rw [integ]
  simpa [sample,Function.comp_def,ContinuousMap.sum_apply] using eval

/-- Uniform bounds for the probit Hessian and generated-regressor
derivative follow from the bounded signed index and design coordinates. -/
theorem probitJacobianBound (R D : ℝ) (hr : 0 ≤ R) (hd : 0 ≤ D) :
    ∃ K : ℝ, ∀ t a b : ℝ, |t| ≤ R → |a| ≤ D → |b| ≤ D →
      |a * (-inverseMills t * (t + inverseMills t)) * b| ≤ K := by
  obtain ⟨L,hL,h⟩ := boundedIndexMills R hr
  refine ⟨D*(L*(R+L))*D, ?_⟩
  intro t a b ht ha hb
  simp only [abs_mul, abs_neg]
  apply mul_le_mul _ hb (abs_nonneg _) (by positivity)
  apply mul_le_mul ha _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd
  exact mul_le_mul (h t ht) ((abs_add_le _ _).trans (add_le_add ht (h t ht)))
    (abs_nonneg _) hL

/-- Sample two-step sandwich, with the derivative and the score outer
product evaluated on the same observations at the same fitted parameter.
The expected derivative has the triangular probit/outcome block form. -/
theorem empiricalHeckmanSandwich {Θ Ω T p k : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [Fintype p] [Fintype k] [DecidableEq p] [DecidableEq k] [MeasurableSpace Ω]
    [MeasurableSpace T] [MeasurableSpace C(Θ, ℝ)] [BorelSpace C(Θ, ℝ)]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ a b, a ≠ b → IndepFun (X a) (X b) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (jac : (p ⊕ k) → (p ⊕ k) → T → C(Θ, ℝ)) (score : (p ⊕ k) → T → C(Θ, ℝ))
    (jm : ∀ a b, Measurable (jac a b)) (sm : ∀ a b, Measurable (fun x => score a x * score b x))
    (je : ∀ a b, Integrable (fun ω => jac a b (X 0 ω)) P)
    (se : ∀ a, MemLp (fun ω => score a (X 0 ω)) 2 P)
    (est : ℕ → Ω → Θ) (θ : Θ) (consistent : TendstoInMeasure P est atTop (fun _ => θ))
    (I : Matrix p p ℝ) (H : Matrix k k ℝ) (B : Matrix k p ℝ)
    (hi : I.det ≠ 0) (hh : H.det ≠ 0)
    (pop : ∀ a b, (∫ ω, jac a b (X 0 ω) θ ∂P) = fromBlocks I 0 B H a b) :
    let J := Bool × (p ⊕ k) × (p ⊕ k)
    let m := fun (j : J) x => if j.1 then jac j.2.1 j.2.2 x else score j.2.1 x * score j.2.2 x
    let avg := fun (n : ℕ) ω (j : J) => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, m j (X i ω) (est n ω)
    let unpack := fun (u : J → ℝ) (b : Bool) => Matrix.of (fun a c => u (b,a,c))
    let cov := fun u => (unpack u true)⁻¹ * unpack u false * (unpack u true)⁻¹ᵀ
    let S := Matrix.of (fun a b => ∫ ω, score a (X 0 ω) θ * score b (X 0 ω) θ ∂P)
    let G := fromBlocks I⁻¹ 0 (-(H⁻¹*B*I⁻¹)) H⁻¹
    (∀ n, AEStronglyMeasurable (avg n) P) →
    (∀ n, AEStronglyMeasurable (fun ω => cov (avg n ω)) P) →
    TendstoInMeasure (E := (p ⊕ k) → (p ⊕ k) → ℝ) P (fun n ω => cov (avg n ω)) atTop
      (fun _ => G*S*Gᵀ) := by
  intro J m avg unpack cov S G hm hc
  have mm : ∀ j, Measurable (m j) := by
    rintro ⟨b,a,c⟩; cases b <;> simp [m, jm, sm]
  have me : ∀ j, Integrable (fun ω => m j (X 0 ω)) P := by
    rintro ⟨b,a,c⟩; cases b
    · exact scoreProductEnvelope P _ _ (se a) (se c)
    · exact je a c
  have joint := fittedJointMoments P X ind ident m mm me est θ consistent hm
  let pair := fun (u : J → ℝ) => (unpack u true, unpack u false)
  have cont : Continuous pair := by
    exact (continuous_pi fun a => continuous_pi fun c => continuous_apply (true,a,c)).prodMk
      (continuous_pi fun a => continuous_pi fun c => continuous_apply (false,a,c))
  have hmPair := fun n => cont.comp_aestronglyMeasurable (hm n)
  apply heckmanFeasibleCovariance P I H B S hi hh (fun n ω => pair (avg n ω)) _ hc
  apply (exists_seq_tendstoInMeasure_atTop_iff hmPair).2
  intro ns hn
  obtain ⟨ms,hs,h⟩ := (joint.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hs,h.mono fun ω hω => ?_⟩
  have lim := cont.continuousAt.tendsto.comp hω
  have target : pair (fun j => ∫ ω, m j (X 0 ω) θ ∂P) = (fromBlocks I 0 B H,S) := by
    apply Prod.ext
    · ext a b; exact pop a b
    · rfl
  rwa [target] at lim

/-- Perturb one coefficient in a stacked probit and selected regression
score. The probit uses the signed design; the selected rows use the original
index. The outcome design includes the Mills column (flag one). -/
noncomputable def heckmanScorePath {p k : Type*} (signedIdx idx selected y xb δ : ℝ)
    (signedW w : p → ℝ) (x flag : k → ℝ) :
    (p ⊕ k) → (p ⊕ k) → ℝ → ℝ
  | .inl a, .inl b => fun s => signedW a * inverseMills (signedIdx+s*signedW b)
  | .inl a, .inr _ => fun _ => signedW a * inverseMills signedIdx
  | .inr a, .inl b => fun s => selected * ((x a+flag a*inverseMills (idx+s*w b)) *
      (y-xb-δ*inverseMills (idx+s*w b)))
  | .inr a, .inr b => fun s => selected * (x a+flag a*inverseMills idx) *
      (y-xb-δ*inverseMills idx-s*(x b+flag b*inverseMills idx))

/-- The expected negative score derivative in sandwich sign convention.
Its diagonal blocks are probit curvature and the selected Gram matrix.
The lower-left block includes the derivative of the generated regressor. -/
theorem heckmanExpectedDerivative {p k Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ηs η d y xb : Ω → ℝ) (δ : ℝ)
    (sw w : Ω → p → ℝ) (x : Ω → k → ℝ) (flag : k → ℝ) :
    let l := fun ω => inverseMills (η ω)
    let slope := fun t => -inverseMills t * (t+inverseMills t)
    let z := fun ω a => x ω a + flag a * l ω
    let r := fun ω => y ω-xb ω-δ*l ω
    let I := Matrix.of (fun a b => ∫ ω, -(sw ω a * (slope (ηs ω)*sw ω b)) ∂P)
    let B := Matrix.of (fun a b => ∫ ω, -(d ω * ((slope (η ω)*w ω b)*
      (flag a*r ω-δ*z ω a))) ∂P)
    let H := Matrix.of (fun a b => ∫ ω, d ω*z ω a*z ω b ∂P)
    ∀ a b, (∫ ω, -deriv (heckmanScorePath (ηs ω) (η ω) (d ω) (y ω) (xb ω) δ
      (sw ω) (w ω) (x ω) flag a b) 0 ∂P) = fromBlocks I 0 B H a b := by
  intro l slope z r I B H a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      apply integral_congr_ae
      filter_upwards with ω
      have idx : HasDerivAt (fun s : ℝ => ηs ω+s*sw ω b) (sw ω b) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (sw ω b)).const_add (ηs ω)
      have h := (((inverseMillsDerivative _).comp 0 idx).const_mul (sw ω a)).deriv
      simpa [heckmanScorePath,slope,Function.comp_def] using congrArg Neg.neg h
    | inr b => simp [heckmanScorePath,fromBlocks]
  | inr a =>
    cases b with
    | inl b =>
      apply integral_congr_ae
      filter_upwards with ω
      have h := ((selectedScoreFirstStageDerivative (η ω) (w ω b) (x ω a) (flag a)
        (y ω) (xb ω) δ 0).const_mul (d ω)).deriv
      simpa [heckmanScorePath,slope,l,z,r] using congrArg Neg.neg h
    | inr b =>
      apply integral_congr_ae
      filter_upwards with ω
      simp [heckmanScorePath,r,z,l]
      ring

end EconometricsGuide.Selection

namespace EconometricsGuide.Selection
/-- Equations 5–9. The law of the zero-censored latent outcome is its
original measure on positive observations plus the entire nonpositive
mass at zero. The identity holds on every measurable observation set. -/
theorem tobitObservedLaw (μ : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s) [Decidable (0 ∈ s)] :
    μ.map (fun x => max 0 x) s =
      μ (s ∩ Ioi 0) + (if 0 ∈ s then μ (Iic 0) else 0) := by
  rw [Measure.map_apply (by fun_prop) hs]
  by_cases h : 0 ∈ s
  · rw [if_pos h]
    have eqn : (fun x : ℝ => max 0 x) ⁻¹' s = (s ∩ Ioi 0) ∪ Iic 0 := by
      ext x
      by_cases hx : 0 < x
      · simp [hx, max_eq_right hx.le, not_le.mpr hx]
      · simp [hx, max_eq_left (le_of_not_gt hx), le_of_not_gt hx, h]
    rw [eqn, measure_union _ measurableSet_Iic]
    exact Set.disjoint_left.mpr fun x hx hle => (not_lt.mpr (show x ≤ 0 from hle)) (show 0 < x from hx.2)
  · rw [if_neg h, add_zero]
    congr 1
    ext x
    by_cases hx : 0 < x
    · simp [hx,max_eq_right hx.le]
    · simp [hx,max_eq_left (le_of_not_gt hx),h]
/-- Equation 9. Split the finite-sample log likelihood at the censoring point. -/
theorem tobitLogLikelihood {ι : Type*} (sample : Finset ι) (latent index : ι → ℝ)
    (σ : ℝ) :
    let y := fun i => max 0 (latent i)
    let atom := fun i => ∫ z in Iic (-index i / σ), gaussianPDFReal 0 1 z
    let density := fun i => gaussianPDFReal 0 1 ((y i - index i) / σ) / σ
    ∑ i ∈ sample, log (if y i = 0 then atom i else density i) =
      (∑ i ∈ sample.filter (fun i => y i = 0), log (atom i)) +
      ∑ i ∈ sample.filter (fun i => 0 < y i), log (density i) := by
  intro y atom density
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hy : 0 ≤ y i := le_max_left _ _
  by_cases h : y i = 0
  · simp [h]
  · simp [h, lt_of_le_of_ne hy (Ne.symm h)]


/-- Equation 4. For retained observations, expand the log of the product
of the conditional Gaussian densities from equation 3. -/
theorem truncatedLogLikelihood {ι : Type*} (s : Finset ι) (y μ : ι → ℝ)
    (σ : ℝ) (hσ : 0 < σ) :
    let φ := gaussianPDFReal 0 1
    let Φ := fun x : ℝ => ∫ t in Iic x, φ t
    log (∏ i ∈ s, φ ((y i - μ i) / σ) / σ / Φ (μ i / σ)) =
      -(s.card : ℝ) / 2 * log (2 * π) - s.card * log σ -
      (1 / (2 * σ^2)) * (∑ i ∈ s, (y i - μ i)^2) -
      ∑ i ∈ s, log (Φ (μ i / σ)) := by
  intro φ Φ
  have pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero
  have cdf (x : ℝ) : 0 < Φ x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => (pos t).le)
      (integrable_gaussianPDFReal 0 1).integrableOn).2
    rw [inter_eq_self_of_subset_right (show Iic x ⊆ Function.support φ from
      fun t _ => (pos t).ne')]
    simp
  have logDensity (u : ℝ) : log (φ (u / σ)) =
      -(log (2 * π) / 2) - (1 / (2 * σ^2)) * u^2 := by
    simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]
    ring
  rw [Real.log_prod _ _ (fun i _ => (div_pos (div_pos (pos _) hσ) (cdf _)).ne')]
  simp_rw [Real.log_div (div_pos (pos _) hσ).ne' (cdf _).ne',
    Real.log_div (pos _).ne' hσ.ne', logDensity, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring
/-- The Gaussian conditional excess above the cutoff is strictly positive.
Its mean gives x + φ(x)/Φ(x), the factor in the curvature of log Φ. -/
theorem probitMeanExcessPositive (x : ℝ) : 0 < x + inverseMills x := by
  let φ := gaussianPDFReal 0 1
  have first : Integrable (fun v : ℝ => v * φ v) := by
    let K := (sqrt (2 * π))⁻¹
    have dens (v : ℝ) : φ v = K * exp (-(1/2:ℝ)*v^2) := by
      simp [φ, gaussianPDFReal, K]; ring_nf; simp
    simpa only [dens, mul_left_comm _ K] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).const_mul K
  let excess := fun v : ℝ => (x + v) * φ v
  have integrable : Integrable excess := by
    simpa only [excess, add_mul] using ((integrable_gaussianPDFReal 0 1).const_mul x).add first
  have positive (v : ℝ) (hv : v ∈ Ioi (-x)) : 0 < excess v :=
    mul_pos (by change -x < v at hv; linarith) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have num : 0 < ∫ v in Ioi (-x), excess v := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ integrable.integrableOn).2
    · rw [inter_eq_self_of_subset_right (show Ioi (-x) ⊆ Function.support excess from
        fun v hv => (positive v hv).ne')]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using (positive v hv).le
  have identity := (switchingMeans x x 0 1 0).1
  simp only [one_mul] at identity
  exact (show 0 < (∫ v in Ioi (-x), excess v) / probitCDF x from
    div_pos num (probitPositive x)) |> fun h => by simpa [excess, φ, probitCDF, inverseMills, identity] using h

/-- Strict concavity of the observed-branch probit log probability in
the signed index follows from the strictly decreasing inverse Mills ratio. -/
theorem probitStrictConcavity : StrictConcaveOn ℝ univ (fun x => log (probitCDF x)) := by
  have slope (x : ℝ) : HasDerivAt (fun t => log (probitCDF t)) (inverseMills x) x := by
    simpa using probitLogScore x true
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun x => (slope x).continuousAt
  · have anti : StrictAnti inverseMills := strictAnti_of_deriv_neg fun x => by
      rw [(inverseMillsDerivative x).deriv]
      have m : 0 < inverseMills x := div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (probitPositive x)
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos m) (probitMeanExcessPositive x)
    intro x y h
    rw [(slope x).deriv, (slope y).deriv]
    exact anti h

/-- A full-rank signed design with no complete or quasi-complete
separation admits a unique finite probit maximum-likelihood estimate. -/
theorem probitUniqueMaximum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (sample : Finset ι) (index : ι → E →L[ℝ] ℝ)
    (rank : ∀ x y : E, x ≠ y → ∃ i ∈ sample, index i x ≠ index i y)
    (overlap : ∀ v : E, (∀ i ∈ sample, 0 ≤ index i v) → ∀ i ∈ sample, index i v ≤ 0) :
    let g := fun x : ℝ => log (probitCDF x)
    ∃! b : E, ∀ v : E, ∑ i ∈ sample, g (index i v) ≤ ∑ i ∈ sample, g (index i b) := by
  intro g
  have negative (v : E) (unit : ‖v‖ = 1) : ∃ i ∈ sample, index i v < 0 := by
    by_contra! all
    have nz : v ≠ 0 := by intro h; simp [h] at unit
    obtain ⟨i, hi, diff⟩ := rank v 0 nz
    exact diff (by simpa using le_antisymm (overlap v all i hi) (all i hi))
  have eqcdf : probitCDF = cdf (gaussianReal 0 1) := by
    funext x
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
    exact (ENNReal.toReal_ofReal (probitPositive x).le).symm
  have cts : Continuous g := (continuous_iff_continuousAt.mpr fun x =>
    (probitDerivative x).continuousAt).log (fun x => (probitPositive x).ne')
  have inc : Monotone g := by
    intro x y h
    apply Real.log_le_log (probitPositive x)
    rw [eqcdf]
    exact (cdf _).mono h
  have nonpos (x : ℝ) : g x ≤ 0 := Real.log_nonpos (probitPositive x).le
    (by rw [eqcdf]; apply cdf_le_one)
  have lim : Tendsto probitCDF atBot (𝓝 0) := eqcdf ▸ tendsto_cdf_atBot _
  have tail (z : ℝ) : ∃ t, g t ≤ z := by
    obtain ⟨t, ht⟩ := (lim.eventually_lt_const (exp_pos z)).exists
    exact ⟨t, (Real.log_lt_iff_lt_exp (probitPositive t)).mpr ht |>.le⟩
  obtain ⟨b, best⟩ := Responses.binaryMaximumExists sample index negative g cts inc nonpos tail
  refine ⟨b, best, fun v other => ?_⟩
  exact (Responses.binarySampleStrictConcavity sample index rank g probitStrictConcavity).eq_of_isMaxOn
    (isMaxOn_univ_iff.mpr other) (isMaxOn_univ_iff.mpr best) trivial trivial

/-- Chapter 8, equation 24. A continuous regressor changes the
probit response by its coefficient times the normal density at the index. -/
theorem probitMarginal (η β x : ℝ) :
    HasDerivAt (fun t => probitCDF (η + β*t))
      (gaussianPDFReal 0 1 (η + β*x) * β) x := by
  have along := ((hasDerivAt_id x).const_mul β).const_add η
  simpa [Function.comp_def] using (probitDerivative _).comp x along

end EconometricsGuide.Selection
open MeasureTheory Real Set ProbabilityTheory
namespace EconometricsGuide.Selection
/-- Equation 21 at fixed covariates. The average gain across both regimes
uses the structural slope contrast when each potential disturbance is centered. -/
theorem royAverageGain {Ω k : Type*} [MeasurableSpace Ω] [Fintype k]
    (P : Measure Ω) [IsProbabilityMeasure P] (x β₁ β₀ : k → ℝ) (u₁ u₀ : Ω → ℝ)
    (i₁ : Integrable u₁ P) (i₀ : Integrable u₀ P)
    (m₁ : (∫ ω, u₁ ω ∂P) = 0) (m₀ : (∫ ω, u₀ ω ∂P) = 0) :
    (∫ ω, (dotProduct x β₁ + u₁ ω) - (dotProduct x β₀ + u₀ ω) ∂P) =
      dotProduct x (β₁-β₀) := by
  rw [integral_sub (f := fun ω => dotProduct x β₁ + u₁ ω) (g := fun ω => dotProduct x β₀ + u₀ ω) ((integrable_const _).add i₁) ((integrable_const _).add i₀),
    integral_add (integrable_const _) i₁, integral_add (integrable_const _) i₀, m₁, m₀,
    dotProduct_sub]
  simp

/-- Mean potential gains within each selection group evaluate both
potential outcome regression lines in the same Gaussian tail. -/
theorem roySelectedGains (η m₁ m₀ c₁ c₀ : ℝ) :
    let φ := gaussianPDFReal 0 1
    let Φ := fun t => ∫ v in Iic t, φ v
    let gain := fun v => (m₁+c₁*v)-(m₀+c₀*v)
    (∫ v in Ioi (-η), gain v*φ v)/Φ η = m₁-m₀+(c₁-c₀)*φ η/Φ η ∧
    (∫ v in Iic (-η), gain v*φ v)/Φ (-η) = m₁-m₀-(c₁-c₀)*φ η/Φ (-η) := by
  intro φ Φ gain
  have diff : gain = fun v => (m₁-m₀)+(c₁-c₀)*v := by
    funext v
    dsimp [gain]
    ring
  rw [diff]
  exact switchingMeans η (m₁-m₀) (m₁-m₀) (c₁-c₀) (c₁-c₀)
end EconometricsGuide.Selection

namespace EconometricsGuide.Selection
/-- In the Gaussian switching model, selection on gains is positive exactly
when the treatment outcome has the larger loading on the selection shock. -/
theorem roySortingOnGains (η m₁ m₀ c₁ c₀ : ℝ) :
    let gain := fun v => (m₁+c₁*v)-(m₀+c₀*v)
    let treated := (∫ v in Ioi (-η), gain v * gaussianPDFReal 0 1 v)/probitCDF η
    let untreated := (∫ v in Iic (-η), gain v * gaussianPDFReal 0 1 v)/probitCDF (-η)
    treated - untreated = (c₁-c₀)*gaussianPDFReal 0 1 η*
      ((probitCDF η)⁻¹+(probitCDF (-η))⁻¹) ∧
      (untreated < treated ↔ c₀ < c₁) := by
  intro gain treated untreated
  obtain ⟨ht,hu⟩ := roySelectedGains η m₁ m₀ c₁ c₀
  change treated = _ at ht
  change untreated = _ at hu
  have gap : treated-untreated = (c₁-c₀)*(gaussianPDFReal 0 1 η*
      ((probitCDF η)⁻¹+(probitCDF (-η))⁻¹)) := by
    rw [ht,hu]
    dsimp only [probitCDF]
    ring
  have pos := mul_pos (gaussianPDFReal_pos 0 1 η one_ne_zero)
    (add_pos (inv_pos.mpr (probitPositive η)) (inv_pos.mpr (probitPositive (-η))))
  refine ⟨by rw [gap,mul_assoc], ?_⟩
  rw [← sub_pos, gap, mul_pos_iff_of_pos_right pos, sub_pos]
end EconometricsGuide.Selection

namespace EconometricsGuide.Selection
/-- Equation 12. For fixed ordered-probit cutpoints the middle-category
probability increases with the latent index precisely below their midpoint. -/
theorem orderedProbitMiddleSlope (lo hi x : ℝ) (cutpoints : lo < hi) :
    let p := fun t => probitCDF (hi-t) - probitCDF (lo-t)
    let slope := gaussianPDFReal 0 1 (lo-x) - gaussianPDFReal 0 1 (hi-x)
    HasDerivAt p slope x ∧ (0 < slope ↔ x < (lo+hi)/2) := by
  intro p slope
  have along a := (probitDerivative (a-x)).comp x ((hasDerivAt_const x a).sub (hasDerivAt_id x))
  constructor
  · simpa [p,slope,Function.comp_def,sub_eq_add_neg,add_comm] using (along hi).sub (along lo)
  · change 0 < gaussianPDFReal 0 1 (lo-x) - gaussianPDFReal 0 1 (hi-x) ↔ _
    rw [sub_pos]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_lt_mul_left (by positivity), Real.exp_lt_exp]
    constructor
    · intro h
      have positive : 0 < (hi-lo)*(lo+hi-2*x) := by nlinarith
      have rhs := (mul_pos_iff_of_pos_left (sub_pos.mpr cutpoints)).mp positive
      linarith
    · intro h
      nlinarith [mul_pos (sub_pos.mpr cutpoints) (show 0 < lo+hi-2*x by linarith)]
end EconometricsGuide.Selection
