import EconometricsLean.Efficiency
import EconometricsLean.CLRCalibration
import Mathlib.Probability.CDF
import Mathlib.Probability.StrongLaw
import EconometricsLean.ConditionalModels
import EconometricsLean.LinearEstimators
open Matrix
open scoped Matrix
namespace EconometricsGuide.Instruments
variable {k n l : Type*} [Fintype n] [Fintype k] [Fintype l] [DecidableEq l]

omit [Fintype k] in
/-- Ch. 4. Project regressors onto the instrument space. The first-stage
residual is orthogonal to every fitted regressor. -/
theorem firstStageOrthogonality (Z : Matrix n l ℝ) (X : Matrix n k ℝ)
    (h : IsUnit (Zᵀ * Z).det) :
    let fitted := Z * (LinearEstimators.leftInverse Z * X)
    fittedᵀ * (X-fitted) = 0 := by
  intro fitted
  have orth : Zᵀ * (X-fitted) = 0 := by
    dsimp [fitted,LinearEstimators.leftInverse]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ h, Matrix.one_mul, sub_self]
  change (Z * (LinearEstimators.leftInverse Z * X))ᵀ * (X-fitted) = 0
  rw [transpose_mul, Matrix.mul_assoc, orth, Matrix.mul_zero]

/-- The 2SLS second-stage equations are the instrumented normal equations. -/
theorem secondStage (Z : Matrix n l ℝ) (X : Matrix n k ℝ) (y : n → ℝ)
    (h : IsUnit (Zᵀ*Z).det) (b : k → ℝ) :
    let f := Z * (LinearEstimators.leftInverse Z * X)
    (∀ c, OLS.ssr f y b ≤ OLS.ssr f y c) ↔ fᵀ *ᵥ (y-X *ᵥ b) = 0 := by
  intro f
  have orth : fᵀ * X = fᵀ * f :=
    sub_eq_zero.mp (by simpa only [Matrix.mul_sub] using firstStageOrthogonality Z X h)
  rw [OLS.minimizesSSR_iff_normal, mulVec_sub, sub_eq_zero, mulVec_mulVec, mulVec_mulVec, orth,
    eq_comm]

/-- Ch. 4, weak instruments. At a fixed nonzero exclusion violation the
absolute slope error exceeds any positive bound for a sufficiently small first stage. -/
theorem weakInstrument (violation bound : ℝ) (hv : violation ≠ 0) (hb : 0 < bound) :
    ∃ strength > 0, bound < |violation / strength| := by
  refine ⟨|violation|/(2*bound), by positivity, ?_⟩
  rw [abs_div, abs_of_pos (by positivity : 0 < |violation|/(2*bound))]
  rw [div_div_eq_mul_div]
  field_simp [abs_ne_zero.mpr hv]

/-- In a linear control-function regression, the structural coefficient
vectors solving the augmented normal equations coincide exactly with the
2SLS solutions. The residual controls may be collinear. -/
theorem controlFunction (Z : Matrix n l ℝ) (X : Matrix n k ℝ) (y : n → ℝ)
    (h : IsUnit (Zᵀ * Z).det) (b : k → ℝ) :
    let f := Z * (LinearEstimators.leftInverse Z * X)
    let r := X - f
    (∀ c, OLS.ssr f y b ≤ OLS.ssr f y c) ↔
      ∃ g, let e := y - X *ᵥ b - r *ᵥ g
           Xᵀ *ᵥ e = 0 ∧ rᵀ *ᵥ e = 0 := by
  intro f r
  have orth : fᵀ * r = 0 := firstStageOrthogonality Z X h
  have split : X = f + r := by dsimp [r]; abel
  have score (g : k → ℝ) :
      fᵀ *ᵥ (y - X *ᵥ b - r *ᵥ g) = fᵀ *ᵥ (y - X *ᵥ b) := by
    rw [mulVec_sub, mulVec_mulVec, orth, zero_mulVec, sub_zero]
  have decomp (e : n → ℝ) : Xᵀ *ᵥ e = fᵀ *ᵥ e + rᵀ *ᵥ e := by
    conv_lhs => rw [split, transpose_add, add_mulVec]
  apply (secondStage Z X y h b).trans
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := OLS.exists_minimizer r (y - X *ᵥ b)
    have hn := (OLS.minimizesSSR_iff_normal _ _ _).1 hg
    have hr : rᵀ *ᵥ (y - X *ᵥ b - r *ᵥ g) = 0 := by rw [mulVec_sub, hn, sub_self]
    exact ⟨g, by dsimp only; rw [decomp, score, hf, hr, add_zero]; exact ⟨rfl,rfl⟩⟩
  · rintro ⟨g,hx,hr⟩
    rw [decomp, hr, add_zero, score] at hx
    exact hx

/-- Finite-sample coefficient identity behind the residual-inclusion test.
The OLS Gram matrix times the OLS-minus-IV difference is the residual
Gram matrix times the augmented regression's residual coefficient. -/
theorem hausmanDifference (X f : Matrix n k ℝ) (y : n → ℝ)
    (a b g : k → ℝ) (ha : ∀ c, OLS.ssr X y a ≤ OLS.ssr X y c)
    (orth : fᵀ * (X-f) = 0)
    (hb : Xᵀ *ᵥ (y - X *ᵥ b - (X-f) *ᵥ g) = 0) :
    (Xᵀ * X) *ᵥ (a-b) = ((X-f)ᵀ * (X-f)) *ᵥ g := by
  have hn := (OLS.minimizesSSR_iff_normal X y a).1 ha
  have cross : (X-f)ᵀ * (X-f) = Xᵀ * (X-f) := by
    rw [transpose_sub, Matrix.sub_mul, orth, sub_zero]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero] at hb
  rw [cross, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_sub, hn, hb]

/-- At an OLS solution the score on the added residual controls vanishes
exactly when that same coefficient solves the two-stage least-squares problem. -/
theorem residualScore_iff_twoStage (Z : Matrix n l ℝ) (X : Matrix n k ℝ)
    (y : n → ℝ) (h : IsUnit (Zᵀ * Z).det) (a : k → ℝ)
    (ha : ∀ c, OLS.ssr X y a ≤ OLS.ssr X y c) :
    let f := Z * (LinearEstimators.leftInverse Z * X)
    (X-f)ᵀ *ᵥ (y-X *ᵥ a) = 0 ↔ ∀ c, OLS.ssr f y a ≤ OLS.ssr f y c := by
  intro f
  apply Iff.trans _ (secondStage Z X y h a).symm
  have hn := (OLS.minimizesSSR_iff_normal X y a).1 ha
  have hx : Xᵀ *ᵥ (y-X *ᵥ a) = 0 := by rw [mulVec_sub, hn, sub_self]
  rw [transpose_sub, sub_mulVec, hx, zero_sub, neg_eq_zero]

/-- Hausman's covariance difference in unit-variance scale for the actual
2SLS and OLS coefficient maps under spherical errors and fixed design. -/
theorem ivOlsCovarianceGap [DecidableEq k] (Z : Matrix n l ℝ) (X : Matrix n k ℝ)
    (hz : IsUnit (Zᵀ * Z).det) (hx : IsUnit (Xᵀ * X).det) :
    let f := Z * (LinearEstimators.leftInverse Z * X)
    let C := LinearEstimators.leftInverse f
    let A := LinearEstimators.leftInverse X
    IsUnit (fᵀ * f).det → C*Cᵀ - A*Aᵀ = (C-A)*(C-A)ᵀ := by
  intro f C A hf
  apply LinearEstimators.gaussMarkov_gap X hx C
  have eqGram : fᵀ * X = fᵀ * f :=
    sub_eq_zero.mp (by simpa only [Matrix.mul_sub] using firstStageOrthogonality Z X hz)
  change ((fᵀ * f)⁻¹ * fᵀ) * X = 1
  rw [Matrix.mul_assoc, eqGram, nonsing_inv_mul _ hf]

/-- For a common linear outcome, the IV-minus-OLS slope difference is exactly
the difference of the two coefficient maps applied to the same disturbances. -/
theorem ivOlsErrorContrast [DecidableEq k] (Z : Matrix n l ℝ) (X : Matrix n k ℝ)
    (β : k → ℝ) (u : n → ℝ) (hz : IsUnit (Zᵀ * Z).det)
    (hx : IsUnit (Xᵀ * X).det) :
    let f := Z * (LinearEstimators.leftInverse Z * X)
    let C := LinearEstimators.leftInverse f
    let A := LinearEstimators.leftInverse X
    let y := X *ᵥ β + u
    IsUnit (fᵀ * f).det → C *ᵥ y - A *ᵥ y = (C - A) *ᵥ u := by
  intro f C A y hf
  have gram : fᵀ * X = fᵀ * f :=
    sub_eq_zero.mp (by simpa only [Matrix.mul_sub] using firstStageOrthogonality Z X hz)
  have left : C * X = 1 := by
    change ((fᵀ * f)⁻¹ * fᵀ) * X = 1
    rw [Matrix.mul_assoc, gram, nonsing_inv_mul _ hf]
  dsimp only [y]
  rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, left,
    show A * X = 1 from LinearEstimators.leftInverse_design _ hx, one_mulVec, sub_mulVec]
  abel

open MeasureTheory Real ProbabilityTheory

/-- Log-link control function. Conditional on the regressors and instruments,
the multiplicative outcome disturbance has mean exp(g(v)). In the additive
first stage x=first+v the observable residual recovers this correction. -/
theorem logLinkResidualInclusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) (x first v W : Ω → ℝ) (index g : ℝ → ℝ)
    (stage : x =ᵐ[P] first+v)
    (observed : StronglyMeasurable[m] (fun ω => exp (index (x ω))))
    (iw : Integrable W P) (iy : Integrable ((fun ω => exp (index (x ω))) * W) P)
    (control : P[W|m] =ᵐ[P] fun ω => exp (g (v ω))) :
    P[((fun ω => exp (index (x ω))) * W)|m] =ᵐ[P]
      fun ω => exp (index (x ω) + g (x ω-first ω)) := by
  have pull := condExp_mul_of_stronglyMeasurable_left observed iy iw
  filter_upwards [pull,control,stage] with ω hm hw hx
  change x ω = first ω + v ω at hx
  simpa only [Pi.mul_apply,hw,show x ω-first ω = v ω by linarith,exp_add] using hm

/-- On the three control values -1,0,1 a quadratic
log-mean correction cannot be represented by an intercept and a linear
residual term, even when the first-stage residual is observed exactly. -/
theorem quadraticControlMisspecification (η : ℝ) :
    ¬ ∃ a b : ℝ, ∀ v ∈ ({-1,0,1} : Finset ℝ),
      exp (η+v^2) = exp (η+a+b*v) := by
  rintro ⟨a,b,h⟩
  have lo := exp_injective (h (-1) (by simp))
  have mid := exp_injective (h 0 (by simp))
  have hi := exp_injective (h 1 (by simp))
  norm_num at lo mid hi
  linarith
/-- In the Poisson quasi-score x(y−μ), a perturbation of the first-stage
slope pi₀ moves the residual x−zpi₀. This derivative enters the two-step
linearization even when the control function g is known. -/
theorem controlScoreFirstDerivative (x y z β pi₀ dg : ℝ) (g : ℝ → ℝ)
    (hg : HasDerivAt g dg (x-z*pi₀)) :
    HasDerivAt (fun p => x*(y-exp (x*β+g (x-z*p))))
      (x*exp (x*β+g (x-z*pi₀))*dg*z) pi₀ := by
  have d := (hg.comp pi₀ ((hasDerivAt_id pi₀).const_mul z |>.const_sub x)).const_add (x*β)
  convert (d.exp.const_sub y).const_mul x using 1 <;> simp <;> ring

/-- For centered second-stage score U and centered first-stage influence V,
the linearized equations give B=(U+J V)/A. The squared influence includes
the same-sample cross moment, whose sign can change the variance adjustment. -/
theorem controlInfluenceSecondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V B : Ω → ℝ) (A J : ℝ) (ha : A ≠ 0) (u2 : MemLp U 2 P) (v2 : MemLp V 2 P)
    (score : ∀ᵐ ω ∂P, U ω - A*B ω + J*V ω = 0) :
    (∫ ω, (B ω)^2 ∂P) =
      ((∫ ω, (U ω)^2 ∂P) + 2*J*(∫ ω, U ω*V ω ∂P) + J^2*(∫ ω, (V ω)^2 ∂P))/A^2 := by
  have eqn : (fun ω => (B ω)^2) =ᵐ[P] fun ω =>
      (((U ω)^2 + (2*J)*(U ω*V ω)) + J^2*(V ω)^2)/A^2 := by
    filter_upwards [score] with ω h
    have sol : B ω = (U ω+J*V ω)/A := (eq_div_iff ha).mpr (by linarith)
    rw [sol,div_pow]
    ring
  have cross : Integrable (fun ω => (2*J)*(U ω*V ω)) P := (u2.integrable_mul v2).const_mul _
  have sumInt : Integrable (fun ω => (U ω)^2 + (2*J)*(U ω*V ω)) P := u2.integrable_sq.add cross
  rw [integral_congr_ae eqn, integral_div, integral_add sumInt (v2.integrable_sq.const_mul _),
    integral_add u2.integrable_sq cross, integral_const_mul, integral_const_mul]

open Finset

/-- Divided difference completed by the derivative at a coincident endpoint. -/
noncomputable def controlSecant (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  Function.update (fun t => (f t-f a)/(t-a)) a (deriv f a) b

theorem controlSecantContinuous (f : ℝ → ℝ) (a : ℝ) (hf : DifferentiableAt ℝ f a) :
    ContinuousAt (controlSecant f a) a := hf.hasDerivAt.continuousAt_div

private theorem controlSecantStep (f : ℝ → ℝ) (a b : ℝ) :
    controlSecant f a b * (b-a) = f b-f a := by
  by_cases h : b=a
  · simp [h]
  · simp [controlSecant,Function.update_of_ne h, sub_ne_zero.mpr h]

/-- Exact two-step equation at a first-stage OLS solution and a second-stage
Poisson score root with known control function. A and J are sample secant
versions of the outcome information and first-stage score sensitivity. -/
theorem fittedControlScoreEquation {I : Type*} [Fintype I] (x y z : I → ℝ)
    (g : ℝ → ℝ) (β fit pi₀ pfit : ℝ)
    (first : ∑ i, z i*(x i-z i*pfit) = 0)
    (second : ∑ i, x i*(y i-exp (x i*fit+g (x i-z i*pfit))) = 0) :
    let v := fun i => x i-z i*pi₀
    let r := fun i => x i-z i*pfit
    let η := fun i => x i*β+g (v i)
    let etaFit := fun i => x i*fit+g (r i)
    let w := fun i => controlSecant exp (η i) (etaFit i)
    let A := ∑ i, x i^2*w i
    let J := ∑ i, x i*w i*controlSecant g (v i) (r i)*z i
    let Q := ∑ i, (z i)^2
    Q ≠ 0 → A*(fit-β) = (∑ i, x i*(y i-exp (η i))) + J*((∑ i, z i*v i)/Q) := by
  intro v r η etaFit w A J Q rank
  have frow i : z i*v i - z i*(x i-z i*pfit) = (z i)^2*(pfit-pi₀) := by dsimp [v]; ring
  have fs := congrArg (fun f : I → ℝ => ∑ i, f i) (funext frow)
  simp only [sum_sub_distrib,first,sub_zero,← sum_mul] at fs
  have dπ : (∑ i, z i*v i)/Q = pfit-pi₀ := (div_eq_iff rank).mpr (by simpa [Q,mul_comm] using fs)
  rw [dπ]
  have erow i : x i*(y i-exp (η i))-x i*(y i-exp (etaFit i)) =
      (x i^2*w i)*(fit-β) - (x i*w i*controlSecant g (v i) (r i)*z i)*(pfit-pi₀) := by
    have e := controlSecantStep exp (η i) (etaFit i)
    have c := controlSecantStep g (v i) (r i)
    have vdiff : r i-v i = -(z i*(pfit-pi₀)) := by dsimp [r,v]; ring
    rw [vdiff] at c
    have delta : etaFit i-η i = x i*(fit-β) + (g (r i)-g (v i)) := by dsimp [etaFit,η]; ring
    change w i * _ = _ at e
    rw [delta,← c] at e
    linear_combination -(x i) * e
  have eqn := congrArg (fun f : I → ℝ => ∑ i, f i) (funext erow)
  change ∑ i, (_ - _) = ∑ i, (_ - _) at eqn
  simp only [sum_sub_distrib, ← sum_mul, show (∑ i, x i*(y i-exp (etaFit i))) = 0 from second,sub_zero] at eqn
  dsimp [A,J]
  linarith

open Filter
open scoped Topology

/-- On finite covariate support, cell frequencies and consistent fitted
slopes suffice for convergence of both sample secant coefficients. -/
theorem controlSecantAverageLimit {I : Type*} [Fintype I] (x z p : I → ℝ)
    (freq : ℕ → I → ℝ) (hf : ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (p i)))
    (g : ℝ → ℝ) (β pi₀ : ℝ) (b d : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 β)) (hd : Tendsto d atTop (𝓝 pi₀))
    (hg : ∀ i, DifferentiableAt ℝ g (x i-z i*pi₀)) :
    let v := fun i => x i-z i*pi₀
    let r := fun n i => x i-z i*d n
    let η := fun i => x i*β+g (v i)
    let w := fun n i => controlSecant exp (η i) (x i*b n+g (r n i))
    Tendsto (fun n => ∑ i, freq n i*(x i)^2*w n i) atTop (𝓝 (∑ i, p i*(x i)^2*exp (η i))) ∧
    Tendsto (fun n => ∑ i, freq n i*x i*w n i*controlSecant g (v i) (r n i)*z i)
      atTop (𝓝 (∑ i, p i*x i*exp (η i)*deriv g (v i)*z i)) := by
  intro v r η w
  have rv i : Tendsto (fun n => r n i) atTop (𝓝 (v i)) :=
    tendsto_const_nhds.sub (hd.const_mul _)
  have ww i : Tendsto (fun n => w n i) atTop (𝓝 (exp (η i))) := by
    have slope := (controlSecantContinuous exp (η i) (differentiableAt_exp)).tendsto
    have arg := (hb.const_mul (x i)).add ((hg i).continuousAt.tendsto.comp (rv i))
    simpa [controlSecant,η,Function.comp_def,w] using slope.comp arg
  have gg i : Tendsto (fun n => controlSecant g (v i) (r n i)) atTop (𝓝 (deriv g (v i))) := by
    simpa [controlSecant,Function.comp_def] using (controlSecantContinuous g (v i) (hg i)).tendsto.comp (rv i)
  exact ⟨tendsto_finset_sum _ fun i _ => ((hf i).mul_const _).mul (ww i),
    tendsto_finset_sum _ fun i _ => ((((hf i).mul_const _).mul (ww i)).mul (gg i)).mul_const _⟩
/-- When each cell indicator is identically distributed and pairwise independent
across records, its observed frequency converges almost surely. Evaluating
both secants at strongly consistent fitted parameters preserves these limits. -/
theorem sampledControlSecantLimits {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (x z : I → ℝ)
    (cell : I → ℕ → Set Ω) (meas : ∀ i t, MeasurableSet (cell i t))
    (g : ℝ → ℝ) (β pi₀ : ℝ) (b d : ℕ → Ω → ℝ)
    (hb : ∀ᵐ ω ∂P, Tendsto (fun n => b n ω) atTop (𝓝 β))
    (hd : ∀ᵐ ω ∂P, Tendsto (fun n => d n ω) atTop (𝓝 pi₀))
    (hg : ∀ i, DifferentiableAt ℝ g (x i-z i*pi₀)) :
    let a := fun i t => (cell i t).indicator (fun _ => (1:ℝ))
    let freq := fun n ω i => (∑ t ∈ range n, a i t ω)/(n:ℝ)
    (∀ i s t, s ≠ t → IndepFun (a i s) (a i t) P) →
    (∀ i t, IdentDistrib (a i t) (a i 0) P P) →
    ∀ᵐ ω ∂P,
    let v := fun i => x i-z i*pi₀
    let r := fun n i => x i-z i*d n ω
    let η := fun i => x i*β+g (v i)
    let w := fun n i => controlSecant exp (η i) (x i*b n ω+g (r n i))
    Tendsto (fun n => ∑ i, freq n ω i*(x i)^2*w n i) atTop (𝓝 (∑ i, P.real (cell i 0)*(x i)^2*exp (η i))) ∧
    Tendsto (fun n => ∑ i, freq n ω i*x i*w n i*controlSecant g (v i) (r n i)*z i)
      atTop (𝓝 (∑ i, P.real (cell i 0)*x i*exp (η i)*deriv g (v i)*z i)) := by
  intro a freq ind ident
  have law i : ∀ᵐ ω ∂P, Tendsto (fun n => freq n ω i) atTop (𝓝 (P.real (cell i 0))) := by
    have ll := strong_law_ae_real (μ := P) (a i)
      ((integrable_const (1:ℝ)).indicator (meas i 0)) (ind i) (ident i)
    simpa [freq,a,integral_indicator (meas i 0)] using ll
  filter_upwards [ae_all_iff.mpr law,hb,hd] with ω hf hβ hπ
  exact controlSecantAverageLimit x z _ _ hf g β pi₀ _ _ hβ hπ hg

/-- Normalize the exact two-step equation: slopes are divided by n,
scores by sqrt n, and the coefficient error is multiplied by sqrt n. -/
theorem normalizeControlCoefficient (n : ℕ) (hn : 0 < n) (A J Q U V Δ : ℝ)
    (ha : A ≠ 0) (hq : Q ≠ 0) (eqn : A*Δ = U + J*(V/Q)) :
    Real.sqrt n*Δ = (U/Real.sqrt n + (J/n)/(Q/n)*(V/Real.sqrt n))/(A/n) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt pos.le
  field_simp [ha,hq,pos.ne',(Real.sqrt_pos.mpr pos).ne'] at eqn ⊢
  linear_combination (norm := ring_nf) (Real.sqrt n)*(n:ℝ)*eqn + (Real.sqrt n)*A*Q*Δ*hs

/-- Cellwise empirical second moment of the combined influence. p, y1
and y2 are the count, outcome sum and squared-outcome sum divided by the
full sample size. This representation allows unbounded outcomes. -/
noncomputable def controlVarianceCell (p y1 y2 x z r μ A J Q : ℝ) : ℝ :=
  let offset := (J/Q)*z*r - x*μ
  (x^2*y2 + 2*x*offset*y1 + offset^2*p)/A^2

theorem controlVarianceCellExact {I : Type*} [Fintype I] (y : I → ℝ)
    (T x z r μ A J Q : ℝ) :
    (∑ i, ((x*(y i-μ)+(J/Q)*z*r)/A)^2)/T =
      controlVarianceCell ((Fintype.card I:ℝ)/T) ((∑ i, y i)/T) ((∑ i, (y i)^2)/T)
        x z r μ A J Q := by
  let offset := (J/Q)*z*r-x*μ
  have row i : ((x*(y i-μ)+(J/Q)*z*r)/A)^2 =
      (x^2*(y i)^2 + 2*x*offset*y i + offset^2)/A^2 := by dsimp [offset]; ring
  simp_rw [row]
  simp only [← sum_div,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    controlVarianceCell,offset]
  ring

/-- Feasible two-stage sandwich consistency for finite covariate support.
Consistent cell moments and parameter estimates imply consistency with the
Jacobian estimated at the fitted parameters, including the cross-stage term. -/
theorem controlSandwichLimit {I : Type*} [Fintype I] (x z : I → ℝ)
    (p y1 y2 : I → ℝ) (f s ss : ℕ → I → ℝ)
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (p i)))
    (hs : ∀ i, Tendsto (fun n => s n i) atTop (𝓝 (y1 i)))
    (hss : ∀ i, Tendsto (fun n => ss n i) atTop (𝓝 (y2 i)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (β pi₀ : ℝ) (b d : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 β)) (hd : Tendsto d atTop (𝓝 pi₀)) :
    let variance := fun (p s ss : I → ℝ) (b d : ℝ) =>
      let r := fun i => x i-z i*d
      let μ := fun i => exp (x i*b+g (r i))
      let A := ∑ i, p i*(x i)^2*μ i
      let J := ∑ i, p i*x i*μ i*deriv g (r i)*z i
      let Q := ∑ i, p i*(z i)^2
      ∑ i, controlVarianceCell (p i) (s i) (ss i) (x i) (z i) (r i) (μ i) A J Q
    (∑ i, p i*(x i)^2*exp (x i*β+g (x i-z i*pi₀))) ≠ 0 →
    (∑ i, p i*(z i)^2) ≠ 0 →
    Tendsto (fun n => variance (f n) (s n) (ss n) (b n) (d n)) atTop
      (𝓝 (variance p y1 y2 β pi₀)) := by
  intro variance ha hq
  have r i := tendsto_const_nhds.sub (hd.const_mul (z i)) (a := x i)
  have mu (i : I) : Tendsto (fun n => exp (x i*b n+g (x i-z i*d n))) atTop (𝓝 (exp (x i*β+g (x i-z i*pi₀)))) := Real.continuous_exp.continuousAt.tendsto.comp ((hb.const_mul (x i)).add ((hg.continuous.tendsto _).comp (r i)))
  have dg i := (hg.continuous_deriv (by norm_num)).continuousAt.tendsto.comp (r i)
  have aa := tendsto_finset_sum univ fun i _ => ((hf i).mul_const ((x i)^2)).mul (mu i)
  have jj := tendsto_finset_sum univ fun i _ => ((((hf i).mul_const (x i)).mul (mu i)).mul (dg i)).mul_const (z i)
  have qq := tendsto_finset_sum univ fun i _ => (hf i).mul_const ((z i)^2)
  apply tendsto_finset_sum
  intro i _
  have off := ((((jj.div qq hq).mul_const (z i)).mul (r i)).sub ((mu i).const_mul (x i)))
  exact ((((hss i).const_mul ((x i)^2)).add (((off.const_mul (2*x i)).mul (hs i)))).add
    ((off.pow 2).mul (hf i))).div (aa.pow 2) (pow_ne_zero _ ha)
end EconometricsGuide.Instruments
open Matrix
open scoped Matrix
namespace EconometricsGuide.Instruments
/-- Causal guide supplement, two endogenous regressors. Even when both first-stage
columns have arbitrarily large squared norms, their moment map can identify
only the sum of the slopes. The instrument Gram is normalized to identity. -/
theorem separateRelevanceInsufficient (bound : ℝ) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j, bound < ∑ i, (D i j)^2) ∧
      (∀ a b t : ℝ, D *ᵥ ![a+t,b-t] = D *ᵥ ![a,b]) := by
  let c := |bound| + 1
  refine ⟨!![c,c;0,0], ?_, ?_⟩
  · intro j
    have large : bound < c^2 := by
      dsimp [c]
      nlinarith [abs_nonneg bound, le_abs_self bound, sq_nonneg |bound|]
    fin_cases j <;> simpa [Fin.sum_univ_two] using large
  · intro a b t
    ext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two] <;> ring
/-- For two instruments and two slopes, a nonzero first-stage determinant
gives uniqueness of the coefficient vector solving the moment equations. -/
theorem jointRelevanceIdentifies (D : Matrix (Fin 2) (Fin 2) ℝ)
    (rank : D 0 0 * D 1 1 ≠ D 0 1 * D 1 0) : Function.Injective D.mulVec := by
  have unit : IsUnit D.det := isUnit_iff_ne_zero.mpr (by rwa [det_fin_two,sub_ne_zero])
  intro a b h
  have eqn := congrArg (fun v => D⁻¹ *ᵥ v) h
  simpa only [mulVec_mulVec,nonsing_inv_mul _ unit,one_mulVec] using eqn
end EconometricsGuide.Instruments
open Matrix
open scoped Matrix
namespace EconometricsGuide.Instruments
/-- Equation 9 with a singular variance gap D = B Bᵀ. For any generalized
inverse satisfying D G D = D, the Hausman quadratic form is the squared
length of the OLS fit of the standardized error on the rows of B. -/
theorem hausmanGeneralizedInverse {k n : Type*} [Fintype k] [Fintype n]
    (B : Matrix k n ℝ) (u : n → ℝ) (G : Matrix k k ℝ) :
    let D := B * Bᵀ
    let d := B *ᵥ u
    D * G * D = D →
      (∀ v, OLS.ssr Bᵀ u (G *ᵥ d) ≤ OLS.ssr Bᵀ u v) ∧
      d ⬝ᵥ (G *ᵥ d) = (Bᵀ *ᵥ (G *ᵥ d)) ⬝ᵥ (Bᵀ *ᵥ (G *ᵥ d)) := by
  intro D d generalized
  obtain ⟨v,hv⟩ := OLS.exists_minimizer Bᵀ u
  have rep : D *ᵥ v = d := by
    simpa [D,d,mulVec_mulVec] using (OLS.minimizesSSR_iff_normal _ _ _).mp hv
  have solve : D *ᵥ (G *ᵥ d) = d := by
    rw [← rep,mulVec_mulVec,mulVec_mulVec,generalized]
  have normal : B *ᵥ (Bᵀ *ᵥ (G *ᵥ d)) = d := by rwa [mulVec_mulVec]
  constructor
  · exact (OLS.minimizesSSR_iff_normal _ _ _).mpr (by simpa using normal)
  · conv_lhs => lhs; rw [← normal]
    rw [dotProduct_comm (B *ᵥ _) _,dotProduct_mulVec,← mulVec_transpose]
end EconometricsGuide.Instruments
open Real
namespace EconometricsGuide.Instruments

/-- A binary endogenous treatment reveals a cell of the first stage. Within
an instrument stratum, q is the probability of latent type 1 and p0,p1 are
the treatment probabilities by type. Conditional response probabilities
must be averaged with the posterior type probabilities in the observed cell. -/
theorem binaryTreatmentControl (d : Bool) (q p0 p1 y0 y1 : ℝ)
    (hq : 0 < q ∧ q < 1) (h0 : 0 < p0 ∧ p0 < 1) (h1 : 0 < p1 ∧ p1 < 1) :
    let a := (1-q) * (if d then p0 else 1-p0)
    let b := q * (if d then p1 else 1-p1)
    let m := a+b
    let posterior := b/m
    0 < m ∧ 0 < posterior ∧ posterior < 1 ∧
      (a*y0+b*y1)/m = (1-posterior)*y0+posterior*y1 ∧
      (a*(0-posterior)+b*(1-posterior))/m = 0 := by
  intro a b m posterior
  obtain ⟨hq,hq1⟩ := hq
  obtain ⟨hp0,hp01⟩ := h0
  obtain ⟨hp1,hp11⟩ := h1
  have cq := sub_pos.mpr hq1
  have c0 := sub_pos.mpr hp01
  have c1 := sub_pos.mpr hp11
  have ha : 0 < a := by dsimp [a]; cases d <;> simp <;> positivity
  have hb : 0 < b := by dsimp [b]; cases d <;> simp <;> positivity
  have hm : 0 < m := add_pos ha hb
  refine ⟨hm,div_pos hb hm,(div_lt_one hm).2 (by dsimp [m]; linarith),?_,?_⟩ <;>
    dsimp [posterior,m] <;> field_simp [ne_of_gt (add_pos ha hb)] <;> ring

/-- In the treated cell of a two-type first stage with prior 1/4 and
treatment probabilities 1/4 and 3/4, both types have equal posterior mass.
Their logit indices are 0 and 2 log 3. The posterior mean index gives 3/4
while the actual conditional success probability is 7/10. -/
theorem binaryLogitControlMixture :
    let link := fun t : ℝ => exp t / (1+exp t)
    let a : ℝ := (1-1/4)*(1/4)
    let b : ℝ := (1/4)*(3/4)
    (a * link 0 + b * link (2*log 3))/(a+b) = 7/10 ∧
      link ((a*0+b*(2*log 3))/(a+b)) = 3/4 := by
  intro link a b
  have el : exp (log 3) = 3 := exp_log (by norm_num)
  have eh : exp (2*log 3) = 9 := by rw [two_mul,exp_add,el]; norm_num
  have avg : (a*0+b*(2*log 3))/(a+b) = log 3 := by dsimp [a,b]; ring
  rw [avg]
  norm_num [a,b,link,eh,el]

open MeasureTheory ProbabilityTheory Set
/-- For an additive first stage and a threshold outcome with independent
innovation, the CDF evaluated at the residual-adjusted index gives the
correct conditional response. Every integrable weighted score is centered.
The innovation law can be logistic or standard normal. -/
theorem binaryThresholdControlScore {T : Type*} [MeasurableSpace T]
    (P : Measure T) [IsProbabilityMeasure P] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (x first v : T → ℝ) (index g : ℝ → ℝ) (w : T → ℝ)
    (stage : ∀ t, x t = first t + v t) :
    let η := fun t => index (x t) + g (v t)
    let fit := fun t => cdf Q (index (x t) + g (x t-first t))
    let score := fun p : T × ℝ => w p.1 * ((Iic (η p.1)).indicator (fun _ => (1:ℝ)) p.2 - fit p.1)
    Integrable score (P.prod Q) → ∫ p, score p ∂P.prod Q = 0 := by
  intro η fit score hi
  rw [integral_prod _ hi]
  have cell (t : T) : ∫ u, score (t,u) ∂Q = 0 := by
    have h : x t-first t = v t := by linarith [stage t]
    change (∫ u, w t * ((Iic (η t)).indicator (fun _ => (1:ℝ)) u - fit t) ∂Q) = 0
    rw [integral_const_mul, integral_sub ((integrable_const (1:ℝ)).indicator measurableSet_Iic)
      (integrable_const _),integral_indicator measurableSet_Iic]
    simp [fit,η,h,cdf_eq_real]
  simp [cell]
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
/-- Equation 7. The signed regression slopes on a common instrument share
the same normalization. Relevance rules out a zero instrument. -/
theorem signedProjectionRatio {I : Type*} [Fintype I] (z x y : I → ℝ)
    (relevant : z ⬝ᵥ x ≠ 0) :
    ((z ⬝ᵥ y)/(z ⬝ᵥ z))/((z ⬝ᵥ x)/(z ⬝ᵥ z)) = (z ⬝ᵥ y)/(z ⬝ᵥ x) := by
  have zz : z ⬝ᵥ z ≠ 0 := by
    intro hz
    have zero := dotProduct_self_eq_zero.mp hz
    exact relevant (by simp [zero])
  field_simp

/-- Equation 8. Regressing on the unobserved exogenous component returns
the structural slope in the chapter's exactly orthogonal geometry. -/
theorem exogenousComponentSlope {I : Type*} [Fintype I] (p q u : I → ℝ) (β : ℝ)
    (nonzero : p ⬝ᵥ p ≠ 0) (orth : p ⬝ᵥ q = 0) (exog : p ⬝ᵥ u = 0) :
    (p ⬝ᵥ (β • (p+q) + u))/(p ⬝ᵥ p) = β := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_add, orth, exog]
  simp [smul_eq_mul, nonzero]
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
/-- For a scalar centered instrument the IV slope converges almost surely
to β + E[zu]/E[zx] under strong laws for the two cross-products. Pairwise
independence across dates suffices for each cross-product separately. -/
theorem ivCrossMomentLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (zx zu : ℕ → Ω → ℝ) (β : ℝ)
    (hx : Integrable (zx 0) P) (hu : Integrable (zu 0) P)
    (ix : ∀ i j, i ≠ j → IndepFun (zx i) (zx j) P)
    (iu : ∀ i j, i ≠ j → IndepFun (zu i) (zu j) P)
    (dx : ∀ i, IdentDistrib (zx i) (zx 0) P P)
    (du : ∀ i, IdentDistrib (zu i) (zu 0) P P)
    (relevant : (∫ ω, zx 0 ω ∂P) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ range n, (β*zx i ω + zu i ω)) /
      ∑ i ∈ range n, zx i ω) atTop (𝓝 (β + (∫ w, zu 0 w ∂P)/(∫ w, zx 0 w ∂P))) := by
  filter_upwards [strong_law_ae_real zx hx ix dx, strong_law_ae_real zu hu iu du]
    with ω h₁ h₂
  have h := ((h₁.const_mul β).add h₂).div h₁ relevant
  rw [add_div' _ _ _ relevant]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Pi.div_apply, sum_add_distrib, ← mul_sum]
  by_cases hz : (∑ i ∈ range n, zx i ω) = 0
  · simp [hz]
  · field_simp
    <;> ring
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
open MeasureTheory ProbabilityTheory
/-- Equation 15. For an instrument independent of the error vector with
unit second moment, multiplying centered error coordinates by the
instrument preserves centering and all their second cross moments. -/
theorem independentIVScoreMoments {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : Ω → ℝ) (e : Ω → I → ℝ)
    (ind : IndepFun z e P) (hz : MemLp z 2 P) (he : ∀ i, MemLp (fun w => e w i) 2 P)
    (unit : (∫ w, (z w)^2 ∂P) = 1) (center : ∀ i, (∫ w, e w i ∂P) = 0) :
    (∀ i, (∫ w, z w * e w i ∂P) = 0) ∧
    ∀ i j, (∫ w, (z w*e w i)*(z w*e w j) ∂P) = ∫ w, e w i*e w j ∂P := by
  constructor
  · intro i
    have h := (ind.comp measurable_id (measurable_pi_apply i)).integral_mul_of_integrable
      (hz.integrable one_le_two) ((he i).integrable one_le_two)
    simpa [Function.comp_def, center] using h
  · intro i j
    have h := (ind.comp (measurable_id.pow_const 2)
      ((measurable_pi_apply i).mul (measurable_pi_apply j))).integral_mul_of_integrable
      hz.integrable_sq ((he i).integrable_mul (he j))
    change (∫ w, z w^2 * (e w i * e w j) ∂P) = _ at h
    calc
      _ = ∫ w, z w^2 * (e w i * e w j) ∂P := by
        apply integral_congr_ae
        filter_upwards with w
        ring
      _ = _ := by simpa [Function.comp_def, unit] using h
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
/-- Inversion of equation 18 for one endogenous regressor. pY and pX
are its projected response and regressor, rY and rX their residuals.
The confidence set on the positive-denominator domain is a quadratic
inequality in the candidate coefficient. -/
theorem andersonRubinInversion {I : Type*} [Fintype I]
    (pY pX rY rX : I → ℝ) (b instruments residualDf critical : ℝ)
    (hi : 0 < instruments) (hd : 0 < residualDf)
    (positive : 0 < (rY-b • rX) ⬝ᵥ (rY-b • rX)) :
    (((pY-b • pX) ⬝ᵥ (pY-b • pX))/instruments) /
      (((rY-b • rX) ⬝ᵥ (rY-b • rX))/residualDf) ≤ critical ↔
    (residualDf*(pX ⬝ᵥ pX)-critical*instruments*(rX ⬝ᵥ rX))*b^2 -
      2*(residualDf*(pY ⬝ᵥ pX)-critical*instruments*(rY ⬝ᵥ rX))*b +
      (residualDf*(pY ⬝ᵥ pY)-critical*instruments*(rY ⬝ᵥ rY)) ≤ 0 := by
  rw [div_le_iff₀ (div_pos positive hd), div_le_iff₀ hi]
  have expand (y x : I → ℝ) : (y-b • x) ⬝ᵥ (y-b • x) =
      y ⬝ᵥ y - 2*b*(y ⬝ᵥ x) + b^2*(x ⬝ᵥ x) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x y]
    ring
  rw [expand,expand]
  constructor <;> intro h
  · have := (mul_le_mul_iff_of_pos_right hd).2 h
    field_simp at this
    linarith
  · apply (mul_le_mul_iff_of_pos_right hd).1
    field_simp
    linarith
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
/-- The sign of the quadratic coefficient in scalar AR inversion is
determined by comparing the first-stage F to the AR critical value. -/
theorem arLeadingPositive_iff_firstStage {I : Type*} [Fintype I]
    (pX rX : I → ℝ) (instruments residualDf critical : ℝ)
    (hi : 0 < instruments) (hd : 0 < residualDf) (positive : 0 < rX ⬝ᵥ rX) :
    0 < residualDf*(pX ⬝ᵥ pX)-critical*instruments*(rX ⬝ᵥ rX) ↔
    critical < ((pX ⬝ᵥ pX)/instruments)/((rX ⬝ᵥ rX)/residualDf) := by
  rw [lt_div_iff₀ (div_pos positive hd), lt_div_iff₀ hi]
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
open MeasureTheory
/-- Chapter 4, equations 19–20. For centered variables, the short
regression slope includes the omitted characteristic's slope times its
projection on the retained regressor. The structural residual is
orthogonal to the retained regressor. -/
theorem omittedCharacteristicSlope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x f u : Ω → ℝ) (α β : ℝ)
    (hx : MemLp x 2 P) (hf : MemLp f 2 P) (hu : MemLp u 2 P)
    (variation : (∫ w, (x w)^2 ∂P) ≠ 0) (orth : (∫ w, x w*u w ∂P) = 0) :
    (∫ w, x w*(α*x w + β*f w + u w) ∂P)/(∫ w, (x w)^2 ∂P) =
      α + β*((∫ w, x w*f w ∂P)/(∫ w, (x w)^2 ∂P)) := by
  have expand w : x w*(α*x w + β*f w + u w) =
      α*(x w)^2 + β*(x w*f w) + x w*u w := by ring
  have a := hx.integrable_sq.const_mul α
  have b : Integrable (fun w => β*(x w*f w)) P := (hx.integrable_mul hf).const_mul β
  have ab : Integrable (fun w => α*x w^2 + β*(x w*f w)) P := a.add b
  have xu : Integrable (fun w => x w*u w) P := hx.integrable_mul hu
  simp_rw [expand]
  rw [integral_add ab xu, integral_add a b,
    integral_const_mul, integral_const_mul, orth]
  field_simp
  <;> ring
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
/-- Equation 5's unit-variance covariance factor. The fitted design F is
the first-stage projection of X; this algebra requires its full column rank. -/
theorem twoStageCovarianceFactor {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (F : Matrix n k ℝ) (rank : IsUnit (Fᵀ*F).det) :
    LinearEstimators.leftInverse F * (LinearEstimators.leftInverse F)ᵀ = (Fᵀ*F)⁻¹ := by
  calc
    _ = (Fᵀ*F)⁻¹ * (Fᵀ * (LinearEstimators.leftInverse F)ᵀ) := by
      rw [← Matrix.mul_assoc]; rfl
    _ = _ := by rw [← transpose_mul, LinearEstimators.leftInverse_design F rank,
      transpose_one, Matrix.mul_one]
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
/-- Equations 3–4. The two-stage regression coefficient map equals the
projected IV formula, and full fitted-design rank makes it a left inverse
of the original structural design. -/
theorem projectedIVMap {n k l : Type*} [Fintype n] [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] (Z : Matrix n l ℝ) (X : Matrix n k ℝ)
    (hz : IsUnit (Zᵀ*Z).det) :
    let P := Z * LinearEstimators.leftInverse Z
    let F := P * X
    IsUnit (Fᵀ*F).det →
      LinearEstimators.leftInverse F = (Xᵀ*P*X)⁻¹ * (Xᵀ*P) ∧
      LinearEstimators.leftInverse F * X = 1 := by
  classical
  intro P F hf
  have sym : Pᵀ = P := (LinearEstimators.projectionPair Z hz 0).1
  have ft : Fᵀ = Xᵀ*P := by simp only [F, transpose_mul, sym]
  have gram : Fᵀ*F = Xᵀ*P*X := by
    rw [ft, show F = P*X from rfl, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ P P,
      LinearEstimators.hat_idempotent Z hz]
  constructor
  · rw [LinearEstimators.leftInverse, gram, ft]
  · have cross : Fᵀ*X = Fᵀ*F := by rw [gram, ft]
    rw [LinearEstimators.leftInverse, Matrix.mul_assoc, cross]
    exact nonsing_inv_mul _ hf
end EconometricsGuide.Instruments
open Matrix MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Instruments
/-- With constant conditional error second moment given the instruments,
the IV score second-moment matrix equals that constant times the instrument
Gram. The structural regressors need not belong to the conditioning field. -/
theorem ivScoreSecondMoment {Ω l : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (z : l → Ω → ℝ) (u : Ω → ℝ) (v : ℝ) (hz : ∀ i, StronglyMeasurable[m] (z i))
    (hu : Integrable (fun ω => u ω^2) P)
    (hom : P[fun ω => u ω^2 | m] =ᵐ[P] fun _ => v)
    (score : ∀ i j, Integrable (fun ω => (z i ω*u ω)*(z j ω*u ω)) P) :
    ∀ i j, (∫ ω, (z i ω*u ω)*(z j ω*u ω) ∂P) = v*(∫ ω, z i ω*z j ω ∂P) := by
  intro i j
  have prod : Integrable (fun ω => (z i ω*z j ω)*(u ω^2)) P := by
    convert score i j using 1
    ext ω
    ring
  have pull := condExp_mul_of_stronglyMeasurable_left ((hz i).mul (hz j)) prod hu
  calc
    _ = ∫ ω, ((z i*z j)*(fun ω => u ω^2)) ω ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [Pi.mul_apply]
      ring
    _ = ∫ ω, P[(z i*z j)*(fun ω => u ω^2)|m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, v*(z i ω*z j ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [pull,hom] with ω h h'
      simpa [Pi.mul_apply,h',mul_comm] using h
    _ = _ := integral_const_mul ..
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
/-- Equation 5 at the population limit. For centered IV scores the matrix
of score second moments is their covariance. Applying the 2SLS loading
gives the homoskedastic inverse projected-Gram covariance. -/
theorem ivHomoskedasticSandwich {Ω l k : Type*} [m₀ : MeasurableSpace Ω]
    [Fintype l] [DecidableEq l] [Fintype k] [DecidableEq k]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (z : l → Ω → ℝ) (u : Ω → ℝ) (v : ℝ) (hz : ∀ i, StronglyMeasurable[m] (z i))
    (hu : Integrable (fun ω => u ω^2) P)
    (hom : P[fun ω => u ω^2 | m] =ᵐ[P] fun _ => v)
    (score : ∀ i j, Integrable (fun ω => (z i ω*u ω)*(z j ω*u ω)) P)
    (D : Matrix l k ℝ) :
    let Q : Matrix l l ℝ := fun i j => ∫ ω, z i ω*z j ω ∂P
    let S : Matrix l l ℝ := fun i j => ∫ ω, (z i ω*u ω)*(z j ω*u ω) ∂P
    let A := Efficiency.optimalMap D Q
    IsUnit Q.det → IsUnit (Dᵀ*Q⁻¹*D).det →
      A*S*Aᵀ = v • (Dᵀ*Q⁻¹*D)⁻¹ := by
  intro Q S A hq hd
  have scaled : S = v • Q := by
    ext i j
    exact ivScoreSecondMoment (m₀ := m₀) P hm z u v hz hu hom score i j
  rw [scaled, Matrix.mul_smul, Matrix.smul_mul, Efficiency.efficientGmmCovariance D Q hq hd]
end EconometricsGuide.Instruments
open Matrix
open scoped Matrix
namespace EconometricsGuide.Instruments
/-- The root-sample-size error of the fitted 2SLS coefficient is the sample
GMM loading applied to the normalized instrument-error score. -/
theorem scaledTwoStageScore {n k l : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (Z : Matrix n l ℝ) (X : Matrix n k ℝ) (β : k → ℝ) (u : n → ℝ)
    (hz : IsUnit (Zᵀ*Z).det) :
    let T : ℝ := Fintype.card n
    let F := (Z * LinearEstimators.leftInverse Z) * X
    let D := T⁻¹ • (Zᵀ*X)
    let Q := T⁻¹ • (Zᵀ*Z)
    IsUnit (Fᵀ*F).det →
      Real.sqrt T • (LinearEstimators.leftInverse F *ᵥ (X *ᵥ β + u) - β) =
        Efficiency.optimalMap D Q *ᵥ ((Real.sqrt T)⁻¹ • (Zᵀ *ᵥ u)) := by
  intro T F D Q hf
  have pos : 0 < T := by dsimp [T]; exact_mod_cast Fintype.card_pos (α := n)
  letI : Invertible T⁻¹ := invertibleOfNonzero (inv_ne_zero pos.ne')
  let P := Z * LinearEstimators.leftInverse Z
  have facts := projectedIVMap Z X hz hf
  have ps : Pᵀ = P := by
    classical
    exact (LinearEstimators.projectionPair Z hz 0).1
  have ff : Fᵀ*F = Xᵀ*P*X := by
    change (P*X)ᵀ*(P*X) = _
    rw [transpose_mul, ps, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ P P,
      LinearEstimators.hat_idempotent Z hz]
  let B := (Zᵀ*X)ᵀ*(Zᵀ*Z)⁻¹
  have bp : B * Zᵀ = Xᵀ * P := by
    simp [B,P,LinearEstimators.leftInverse,Matrix.mul_assoc]
  have bgram : B*(Zᵀ*X) = Fᵀ*F := by rw [← Matrix.mul_assoc,bp,ff]
  have gain : Dᵀ*Q⁻¹ = B := by
    dsimp [D,Q]
    rw [transpose_smul, Matrix.inv_smul _ _ hz, invOf_eq_inv, inv_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ pos.ne', one_smul]
  have gram : Dᵀ*Q⁻¹*D = T⁻¹ • (Fᵀ*F) := by rw [gain, show D = _ from rfl, Matrix.mul_smul,bgram]
  rw [mulVec_add, mulVec_mulVec, facts.2, one_mulVec, add_sub_cancel_left,
    Efficiency.optimalMap, gram, gain, Matrix.inv_smul _ _ hf, invOf_eq_inv, inv_inv,
    Matrix.smul_mul, smul_mulVec_assoc, mulVec_smul, smul_smul]
  have sc : T*(Real.sqrt T)⁻¹ = Real.sqrt T := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.2 pos).ne']
    exact (Real.mul_self_sqrt pos.le).symm
  rw [sc, mulVec_mulVec, Matrix.mul_assoc, bp, ff, facts.1]
end EconometricsGuide.Instruments

namespace EconometricsGuide.Instruments
/-- Chapter 4. A common violation in the column space of the instrument–
regressor cross moments is absorbed by shifting the coefficient. All fitted
moment residuals and the fixed-weight overidentification statistic are then
unchanged, although the moments at the original coefficient can be nonzero. -/
theorem sharedInvalidity {K L : Type*} [Fintype K] [Fintype L]
    (D : Matrix L K ℝ) (q : L → ℝ) (W : Matrix L L ℝ) (h : K → ℝ) :
    let moment := fun (outcome : L → ℝ) (b : K → ℝ) => outcome - D *ᵥ b
    let loss := fun outcome b => moment outcome b ⬝ᵥ (W *ᵥ moment outcome b)
    (∀ b, moment (q+D *ᵥ h) (b+h) = moment q b) ∧
    (∀ b, (∀ a, loss q b ≤ loss q a) ↔
      ∀ a, loss (q+D *ᵥ h) (b+h) ≤ loss (q+D *ᵥ h) a) ∧
    (∀ b, moment q b = 0 → moment (q+D *ᵥ h) b = D *ᵥ h) := by
  intro moment loss
  have shift b : moment (q+D *ᵥ h) (b+h) = moment q b := by
    dsimp [moment]
    rw [mulVec_add]
    abel
  have same b : loss (q+D *ᵥ h) (b+h) = loss q b := by simp only [loss,shift]
  refine ⟨shift, ?_, ?_⟩
  · intro b
    constructor
    · intro opt a
      simpa only [← same, sub_add_cancel] using opt (a-h)
    · intro opt a
      simpa only [same] using opt (a+h)
  · intro b valid
    change q - D *ᵥ b = 0 at valid
    dsimp [moment]
    rw [sub_eq_zero.mp valid]
    abel
end EconometricsGuide.Instruments
