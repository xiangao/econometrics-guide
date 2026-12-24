import FeasibleGLS
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Real Finset
namespace EconometricsGuide.Survival

/-- Conditional on one failure and its risk set, the Cox event score is
centered. Its second moment is the same information as the curvature.
Only the risk set at the current event is conditioned upon. -/
theorem coxConditionalMoments {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) :
    let Z := ∑ i ∈ risk, exp (η i)
    let p := fun i => exp (η i)/Z
    let m := ∑ i ∈ risk, p i*x i
    (∑ i ∈ risk, p i*(x i-m)) = 0 ∧
    (∑ i ∈ risk, p i*(x i-m)^2) = (∑ i ∈ risk, p i*x i^2)-m^2 := by
  intro Z p m
  have nz : Z ≠ 0 := (Finset.sum_pos (fun i (_ : i ∈ risk) => exp_pos _) nonempty).ne'
  have norm : ∑ i ∈ risk, p i = 1 := by
    dsimp only [p]; rw [← Finset.sum_div,div_self nz]
  constructor
  · simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,norm,one_mul]
    exact sub_self _
  · have term i : p i*(x i-m)^2 = p i*x i^2 - (p i*x i)*(2*m) + p i*m^2 := by ring
    simp_rw [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,norm,one_mul]
    change _ - m*(2*m)+m^2 = _
    ring

/-- Along a coefficient direction, differentiating the Cox risk-set
information gives its third central moment, expressed in raw moments. -/
theorem coxInformationSlope {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) (b : ℝ) :
    let w := fun t i => exp (η i+t*x i)
    let Z := fun t => ∑ i ∈ risk, w t i
    let m := fun (k : ℕ) t => (∑ i ∈ risk, w t i*x i^k)/Z t
    HasDerivAt (fun t => m 2 t-(m 1 t)^2)
      (m 3 b-3*m 1 b*m 2 b+2*(m 1 b)^3) b := by
  intro w Z m
  have weight (i) : HasDerivAt (fun t => w t i) (w b i*x i) b := by
    simpa [w] using (((hasDerivAt_id b).mul_const (x i)).const_add (η i)).exp
  have nz : Z b ≠ 0 := (Finset.sum_pos (fun i (_ : i ∈ risk) => exp_pos _) nonempty).ne'
  have dz : HasDerivAt Z (∑ i ∈ risk, w b i*x i) b := HasDerivAt.fun_sum fun i _ => weight i
  have dm (k : ℕ) : HasDerivAt (m k) (m (k+1) b-m k b*m 1 b) b := by
    have term (i) : HasDerivAt (fun t => w t i*x i^k) (w b i*x i^(k+1)) b := by
      convert (weight i).mul_const (x i^k) using 1
      ring
    convert (HasDerivAt.fun_sum (u := risk) (fun i _ => term i)).div dz nz using 1
    dsimp only [m]
    simp only [pow_one]
    field_simp [nz]
  convert (dm 2).sub ((dm 1).pow 2) using 1
  norm_num
  ring

/-- Bounded covariates give a bound on every raw risk-set moment,
uniform in the fitted index and in the choice of nonempty risk set. -/
theorem coxRiskMomentBound {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) (K : ℝ) (bound : ∀ i ∈ risk, |x i| ≤ K) (k : ℕ) :
    |(∑ i ∈ risk, exp (η i)*x i^k)/(∑ i ∈ risk, exp (η i))| ≤ K^k := by
  have pos := Finset.sum_pos (fun i (_ : i ∈ risk) => exp_pos (η i)) nonempty
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_pos (exp_pos _),abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (bound i hi) _) (exp_pos _).le

/-- With bounded directional covariates, changing the scalar coefficient
changes the event information by at most 6K³ times the coefficient change.
The constant is uniform over nonempty risk sets. -/
theorem coxInformationChange {J : Type*} (risk : Finset J) (η x : J → ℝ)
    (nonempty : risk.Nonempty) (K : ℝ) (hk : 0 ≤ K) (bound : ∀ i ∈ risk, |x i| ≤ K)
    (a b : ℝ) :
    let m := fun (k : ℕ) t => (∑ i ∈ risk, exp (η i+t*x i)*x i^k)/(∑ i ∈ risk, exp (η i+t*x i))
    let info := fun t => m 2 t-(m 1 t)^2
    |info b-info a| ≤ (6*K^3)*|b-a| := by
  intro m info
  have mom (k : ℕ) (t : ℝ) : |m k t| ≤ K^k :=
    coxRiskMomentBound risk (fun i => η i+t*x i) x nonempty K bound k
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (coxInformationSlope risk η x nonempty t).hasDerivWithinAt) _ (Set.mem_univ a) (Set.mem_univ b)
  intro t _
  change |m 3 t-3*m 1 t*m 2 t+2*(m 1 t)^3| ≤ _
  have h₁ : |m 1 t| ≤ K := by simpa using mom 1 t
  have h₁₂ := mul_le_mul h₁ (mom 2 t) (abs_nonneg _) hk
  have h₁₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 3
  have tri (u v : ℝ) : |u-v| ≤ |u|+|v| := norm_sub_le u v
  have step := (abs_add_le (m 3 t-3*m 1 t*m 2 t) (2*(m 1 t)^3)).trans
    (add_le_add_left (tri _ _) _)
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at step
  nlinarith only [step,h₁₂,h₁₃,mom 3 t]

/-- Each observed failure contributes its risk-set variance. Normalizing by
the number of subjects preserves the single-event Lipschitz constant. -/
theorem coxSampleInformationChange (n : ℕ) (hn : 0 < n) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (K : ℝ) (hk : 0 ≤ K)
    (bound : ∀ j, |x j| ≤ K) (a b : ℝ) :
    let m := fun i (k : ℕ) t =>
      (∑ j ∈ risk i, exp (η j+t*x j)*x j^k)/(∑ j ∈ risk i, exp (η j+t*x j))
    let V := fun i t => m i 2 t-(m i 1 t)^2
    let I := fun t => (∑ i ∈ events, V i t)/(n:ℝ)
    |I b-I a| ≤ (6*K^3)*|b-a| := by
  intro m V I
  let C := (6*K^3)*|b-a|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have row i (hi : i ∈ events) : |V i b-V i a| ≤ C :=
    coxInformationChange (risk i) η x ⟨i,member i hi⟩ K hk (fun j _ => bound j) a b
  have count : (events.card : ℝ) ≤ n := by exact_mod_cast (events.card_le_univ.trans_eq (Fintype.card_fin n))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp only [I]
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos np]
  apply (div_le_iff₀ np).2
  calc
    _ ≤ ∑ i ∈ events, |V i b-V i a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ events, C := sum_le_sum row
    _ = events.card*C := by simp
    _ ≤ (n:ℝ)*C := mul_le_mul_of_nonneg_right count hC
    _ = _ := mul_comm _ _

/-- The derivative of the normalized sample score at any coefficient is
minus the normalized sum of the observed risk-set variances. -/
theorem coxSampleScoreDerivative (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (b : ℝ) :
    let w := fun t j => exp (η j+t*x j)
    let Z := fun i t => ∑ j ∈ risk i, w t j
    let M := fun i t => ∑ j ∈ risk i, w t j*x j
    let V := fun i t => (∑ j ∈ risk i, w t j*x j^2)/Z i t-(M i t/Z i t)^2
    HasDerivAt (fun t => (∑ i ∈ events, (x i-M i t/Z i t))/(n:ℝ))
      (-((∑ i ∈ events, V i b)/(n:ℝ))) b := by
  intro w Z M V
  have dw j : HasDerivAt (fun t => w t j) (w b j*x j) b := by
    simpa [w] using (((hasDerivAt_id b).mul_const (x j)).const_add (η j)).exp
  have row i (hi : i ∈ events) : HasDerivAt (fun t => x i-M i t/Z i t) (-V i b) b := by
    have nz : Z i b ≠ 0 := (sum_pos (fun j _ => exp_pos _) ⟨i,member i hi⟩).ne'
    have dz : HasDerivAt (Z i) (M i b) b := HasDerivAt.fun_sum fun j _ => dw j
    have dm : HasDerivAt (M i) (∑ j ∈ risk i, w b j*x j^2) b := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa [sq,mul_assoc] using (dw j).mul_const (x j)
    convert ((dm.div dz nz).neg.const_add (x i)) using 1
    · dsimp [V]; field_simp [nz]
  simpa only [sum_neg_distrib,neg_div] using (HasDerivAt.fun_sum row).div_const (n:ℝ)

/-- The normalized observed Cox score is nonincreasing in the coefficient. -/
theorem coxSampleScoreAntitone (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) :
    let w := fun t j => exp (η j+t*x j)
    let Z := fun i t => ∑ j ∈ risk i, w t j
    let M := fun i t => ∑ j ∈ risk i, w t j*x j
    Antitone (fun t => (∑ i ∈ events, (x i-M i t/Z i t))/(n:ℝ)) := by
  intro w Z M
  have der := coxSampleScoreDerivative n events risk η x member
  apply antitone_of_deriv_nonpos (fun t => (der t).differentiableAt)
  intro t
  rw [(der t).deriv]
  apply neg_nonpos.mpr
  apply div_nonneg _ (Nat.cast_nonneg n)
  apply sum_nonneg
  intro i hi
  have h := (coxConditionalMoments (risk i) (fun j => η j+t*x j) x ⟨i,member i hi⟩).2
  simp only [div_mul_eq_mul_div,← sum_div] at h
  dsimp only
  rw [← h]
  exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
    (sum_nonneg fun k _ => (exp_pos _).le)

/-- The mixed Breslow information entry is the sum over failures of
the risk-weighted covariance of two covariates. Repeated event dates
contribute the same risk-set covariance once per failure. -/
theorem coxBreslowMixedInformation (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x y : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (b : ℝ) :
    let w := fun t j => Real.exp (η j+t*y j)
    let Z := fun i t => ∑ j ∈ risk i, w t j
    let M := fun i t (v : Fin n → ℝ) => (∑ j ∈ risk i, w t j*v j)/Z i t
    HasDerivAt (fun t => ∑ i ∈ events, (x i-M i t x))
      (-(∑ i ∈ events, (M i b (fun j => x j*y j)-M i b x*M i b y))) b := by
  intro w Z M
  have dw j : HasDerivAt (fun t => w t j) (w b j*y j) b := by
    simpa [w] using (((hasDerivAt_id b).mul_const (y j)).const_add (η j)).exp
  have row i (hi : i ∈ events) : HasDerivAt (fun t => x i-M i t x)
      (-(M i b (fun j => x j*y j)-M i b x*M i b y)) b := by
    have nz : Z i b ≠ 0 := (sum_pos (fun j _ => exp_pos _) ⟨i,member i hi⟩).ne'
    have dz : HasDerivAt (Z i) (∑ j ∈ risk i, w b j*y j) b := HasDerivAt.fun_sum fun j _ => dw j
    have dn : HasDerivAt (fun t => ∑ j ∈ risk i, w t j*x j)
        (∑ j ∈ risk i, w b j*(x j*y j)) b := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa [mul_assoc,mul_left_comm,mul_comm] using (dw j).mul_const (x j)
    convert ((dn.div dz nz).neg.const_add (x i)) using 1
    dsimp only [M]
    field_simp [nz]
  simpa only [sum_neg_distrib] using HasDerivAt.fun_sum row
end EconometricsGuide.Survival

open Finset Filter
open scoped Topology
namespace EconometricsGuide.Survival
/-- Polarization of the full Breslow information, with arbitrary common
risk weights. The identity also holds at a data-dependent fitted index. -/
theorem coxInformationPolarization (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (w x y : Fin n → ℝ) :
    let M := fun i (v : Fin n → ℝ) => (∑ j ∈ risk i, w j*v j)/(∑ j ∈ risk i, w j)
    let I := fun (u v : Fin n → ℝ) => (∑ i ∈ events,
      (M i (fun j => u j*v j)-M i u*M i v))/(n:ℝ)
    I x y = (I (x+y) (x+y)-I x x-I y y)/2 := by
  intro M I
  have row i : M i (fun j => (x+y) j*(x+y) j)-M i (x+y)*M i (x+y) =
      (M i (fun j => x j*x j)-M i x*M i x) +
      (M i (fun j => y j*y j)-M i y*M i y) +
      2*(M i (fun j => x j*y j)-M i x*M i y) := by
    have expand j : w j*((x+y) j*(x+y) j) =
        w j*(x j*x j)+w j*(y j*y j)+2*(w j*(x j*y j)) := by simp only [Pi.add_apply]; ring
    dsimp only [M]
    simp_rw [expand]
    simp only [Pi.add_apply,mul_add,sum_add_distrib,← mul_sum]
    ring
  dsimp only [I]
  simp_rw [row]
  simp only [sum_add_distrib,← mul_sum]
  ring

/-- Directional information consistency in three directions gives consistency
of the cross-information in a two-covariate fit. -/
theorem coxCrossInformationLimit
    (events : (n : ℕ) → Finset (Fin n)) (risk : (n : ℕ) → Fin n → Finset (Fin n))
    (w x y : (n : ℕ) → Fin n → ℝ) (A B C : ℝ) :
    let M := fun n i (v : Fin n → ℝ) => (∑ j ∈ risk n i, w n j*v j)/(∑ j ∈ risk n i, w n j)
    let I := fun n (u v : Fin n → ℝ) => (∑ i ∈ events n,
      (M n i (fun j => u j*v j)-M n i u*M n i v))/(n:ℝ)
    Tendsto (fun n => I n (x n) (x n)) atTop (𝓝 A) →
    Tendsto (fun n => I n (y n) (y n)) atTop (𝓝 B) →
    Tendsto (fun n => I n (x n+y n) (x n+y n)) atTop (𝓝 C) →
    Tendsto (fun n => I n (x n) (y n)) atTop (𝓝 ((C-A-B)/2)) := by
  intro M I hx hy hxy
  have lim := ((hxy.sub hx).sub hy).div_const 2
  exact lim.congr fun n => (coxInformationPolarization n (events n) (risk n) (w n) (x n) (y n)).symm
end EconometricsGuide.Survival
open Real Finset
namespace EconometricsGuide.Survival
/-- Along a simultaneous change in two Cox coefficients, each Breslow score
coordinate has an exact secant expansion using both information entries.
The intermediate point may depend on the score coordinate. -/
theorem coxTwoCoefficientSecant (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x y u : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (a b : ℝ) :
    let d := fun j => a*x j+b*y j
    let w := fun t j => exp (η j+t*d j)
    let M := fun i t (v : Fin n → ℝ) => (∑ j ∈ risk i, w t j*v j)/(∑ j ∈ risk i, w t j)
    let S := fun t => ∑ i ∈ events, (u i-M i t u)
    let I := fun t (v : Fin n → ℝ) => ∑ i ∈ events,
      (M i t (fun j => u j*v j)-M i t u*M i t v)
    ∃ t ∈ Set.Ioo (0:ℝ) 1, S 0-S 1 = a*I t x+b*I t y := by
  intro d w M S I
  have der t : HasDerivAt S (-(I t d)) t := coxBreslowMixedInformation n events risk η u d member t
  have diff : Differentiable ℝ S := fun t => (der t).differentiableAt
  obtain ⟨t,ht,eqn⟩ := exists_deriv_eq_slope' S (zero_lt_one : (0:ℝ)<1)
    diff.continuous.continuousOn diff.differentiableOn
  rw [(der t).deriv] at eqn
  have lin (i) (f g : Fin n → ℝ) :
      M i t (fun j => a*f j+b*g j) = a*M i t f+b*M i t g := by
    dsimp only [M]
    simp_rw [mul_add, mul_left_comm (w t _) a, mul_left_comm (w t _) b]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    ring
  have prod : (fun j => u j*d j) = fun j => a*(u j*x j)+b*(u j*y j) := by
    funext j; dsimp [d]; ring
  have entry : I t d = a*I t x+b*I t y := by
    dsimp only [I]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [prod,lin,show M i t d = _ from lin i x y]
    ring
  refine ⟨t,ht,?_⟩
  simp [slope_def_field] at eqn
  linarith
end EconometricsGuide.Survival
open Real Finset Matrix
open scoped Matrix
namespace EconometricsGuide.Survival
/-- At a joint Breslow score root, the common path-integrated information
matrix times the coefficient displacement equals the initial score. -/
theorem coxIntegratedRoot (n : ℕ) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η : Fin n → ℝ) (x : Fin 2 → Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (a : Fin 2 → ℝ) :
    let d := fun j => a 0*x 0 j+a 1*x 1 j
    let w := fun t j => exp (η j+t*d j)
    let M := fun i t (v : Fin n → ℝ) => (∑ j ∈ risk i, w t j*v j)/(∑ j ∈ risk i, w t j)
    let S := fun t k => ∑ i ∈ events, (x k i-M i t (x k))
    let I := fun t k l => ∑ i ∈ events, (M i t (fun j => x k j*x l j)-M i t (x k)*M i t (x l))
    let H : Matrix (Fin 2) (Fin 2) ℝ := fun k l => ∫ t in (0:ℝ)..1, I t k l
    S 1 = 0 → H *ᵥ a = S 0 := by
  intro d w M S I H root
  have cm i (hi : i ∈ events) v : Continuous (fun t => M i t v) := by
    dsimp only [M,w]
    apply Continuous.div
    · apply continuous_finsetSum; intro j _; fun_prop
    · apply continuous_finsetSum; intro j _; fun_prop
    · intro t
      exact (sum_pos (fun j _ => exp_pos _) ⟨i,member i hi⟩).ne'
  have ci k l : Continuous (fun t => I t k l) := by
    apply continuous_finsetSum
    intro i hi
    exact (cm i hi _).sub ((cm i hi _).mul (cm i hi _))
  funext k
  let D := fun t => -(a 0*I t k 0+a 1*I t k 1)
  have der t : HasDerivAt (fun s => S s k) (D t) t := by
    convert coxBreslowMixedInformation n events risk η (x k) d member t using 1
    dsimp only [D,I]
    congr 1
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have lin (f g : Fin n → ℝ) :
        M i t (fun j => a 0*f j+a 1*g j) = a 0*M i t f+a 1*M i t g := by
      dsimp only [M]
      simp_rw [mul_add,mul_left_comm (w t _) (a 0),mul_left_comm (w t _) (a 1)]
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      ring
    change _ = M i t (fun j => x k j*d j)-M i t (x k)*M i t d
    have prod : (fun j => x k j*d j) = fun j => a 0*(x k j*x 0 j)+a 1*(x k j*x 1 j) := by
      funext j; dsimp [d]; ring
    rw [prod,lin,show M i t d = _ from lin (x 0) (x 1)]
    ring
  have cd : Continuous D := ((continuous_const.mul (ci k 0)).add (continuous_const.mul (ci k 1))).neg
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) (cd.intervalIntegrable 0 1)
  have zero := congrFun root k
  change S 1 k = 0 at zero
  rw [zero] at ft
  dsimp only [D] at ft
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add (f := fun t => a 0*I t k 0) (g := fun t => a 1*I t k 1)
    ((continuous_const.mul (ci k 0)).intervalIntegrable 0 1) ((continuous_const.mul (ci k 1)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ft
  simp only [mulVec,dotProduct,Fin.sum_univ_two,H]
  linarith
end EconometricsGuide.Survival
open Real Finset
namespace EconometricsGuide.Survival
/-- Uniform perturbation bound for an arbitrary entry of a Breslow
risk-set covariance. The index direction d may differ from both covariates. -/
theorem coxRiskCrossInformationChange {J : Type*} (r : Finset J) (hr : r.Nonempty)
    (η x y d : J → ℝ) (K D : ℝ) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hx : ∀ j ∈ r, |x j| ≤ K) (hy : ∀ j ∈ r, |y j| ≤ K)
    (bd : ∀ j ∈ r, |d j| ≤ D) (a b : ℝ) :
    let w := fun t j => exp (η j+t*d j)
    let M := fun (f : J → ℝ) t => (∑ j ∈ r, w t j*f j)/(∑ j ∈ r, w t j)
    let V := fun t => M (x*y) t - M x t*M y t
    |V b-V a| ≤ (6*K^2*D)*|b-a| := by
  intro w M V
  have bound f B (h : ∀ j ∈ r, |f j| ≤ B) t : |M f t| ≤ B := by
    simpa [M,w] using coxRiskMomentBound r (fun j => η j+t*d j) f hr B h 1
  let derivM := fun f t => M (f*d) t - M f t*M d t
  have der f t : HasDerivAt (M f) (derivM f t) t := by
    have dw j : HasDerivAt (fun s => w s j) (w t j*d j) t := by
      simpa [w] using (((hasDerivAt_id t).mul_const (d j)).const_add (η j)).exp
    have num : HasDerivAt (fun s => ∑ j ∈ r, w s j*f j) (∑ j ∈ r, w t j*(f j*d j)) t := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa [mul_assoc,mul_comm,mul_left_comm] using (dw j).mul_const (f j)
    have den := HasDerivAt.fun_sum (u := r) (fun j _ => dw j)
    have nz := (sum_pos (fun j (_ : j ∈ r) => exp_pos (η j+t*d j)) hr).ne'
    convert num.div den nz using 1
    dsimp only [derivM,M,Pi.mul_apply,w]
    field_simp [nz]
  have db f B (hb : 0 ≤ B) (hf : ∀ j ∈ r, |f j| ≤ B) t :
      |derivM f t| ≤ 2*B*D := by
    have hfd : ∀ j ∈ r, |(f*d) j| ≤ B*D := by
      intro j hj
      rw [Pi.mul_apply,abs_mul]
      exact mul_le_mul (hf j hj) (bd j hj) (abs_nonneg _) hb
    have h : _ ≤ B*D+B*D := (abs_sub (M (f*d) t) (M f t*M d t)).trans
      (add_le_add (bound _ _ hfd t) (by rw [abs_mul]; exact mul_le_mul (bound _ _ hf t) (bound _ _ bd t) (abs_nonneg _) hb))
    dsimp only [derivM]
    linarith
  have hxy : ∀ j ∈ r, |(x*y) j| ≤ K*K := by
    intro j hj
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hx j hj) (hy j hj) (abs_nonneg _) hk
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => ((der (x*y) t).sub ((der x t).mul (der y t))).hasDerivWithinAt) _ (Set.mem_univ a) (Set.mem_univ b)
  intro t _
  have bp := mul_le_mul (db x K hk hx t) (bound y K hy t) (abs_nonneg _) (by positivity)
  have bq := mul_le_mul (bound x K hx t) (db y K hk hy t) (abs_nonneg _) hk
  have tri := (abs_sub (derivM (x*y) t) (derivM x t*M y t+M x t*derivM y t)).trans
    (add_le_add le_rfl (abs_add_le (derivM x t*M y t) (M x t*derivM y t)))
  simp only [abs_mul] at tri
  change |_ - (_ + _)| ≤ _
  nlinarith only [tri,bp,bq,db (x*y) (K*K) (mul_nonneg hk hk) hxy t]
/-- Normalizing by the subject count preserves the cross-information bound,
including when multiple failures share a risk set. -/
theorem coxSampleCrossInformationChange (n : ℕ) (hn : 0 < n) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x y d : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (K D : ℝ) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hx : ∀ j, |x j| ≤ K) (hy : ∀ j, |y j| ≤ K) (bd : ∀ j, |d j| ≤ D) (a b : ℝ) :
    let w := fun t j => exp (η j+t*d j)
    let M := fun i (f : Fin n → ℝ) t => (∑ j ∈ risk i, w t j*f j)/(∑ j ∈ risk i, w t j)
    let V := fun i t => M i (x*y) t - M i x t*M i y t
    let I := fun t => (∑ i ∈ events, V i t)/(n:ℝ)
    |I b-I a| ≤ (6*K^2*D)*|b-a| := by
  intro w M V I
  let C := (6*K^2*D)*|b-a|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have row i (hi : i ∈ events) : |V i b-V i a| ≤ C :=
    coxRiskCrossInformationChange (risk i) ⟨i,member i hi⟩ η x y d K D hk hd
      (fun j _ => hx j) (fun j _ => hy j) (fun j _ => bd j) a b
  have count : (events.card : ℝ) ≤ n := by exact_mod_cast (events.card_le_univ.trans_eq (Fintype.card_fin n))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp only [I]
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos np]
  apply (div_le_iff₀ np).2
  calc
    _ ≤ ∑ i ∈ events, |V i b-V i a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ events, C := sum_le_sum row
    _ = events.card*C := by simp
    _ ≤ (n:ℝ)*C := mul_le_mul_of_nonneg_right count hC
    _ = _ := mul_comm _ _

end EconometricsGuide.Survival

namespace EconometricsGuide.Survival
open Real Finset
/-- The normalized integrated information in a joint score expansion stays
within the same perturbation bound as the normalized event information. -/
theorem coxIntegratedInformationChange (n : ℕ) (hn : 0 < n) (events : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x y d : Fin n → ℝ)
    (member : ∀ i ∈ events, i ∈ risk i) (K D : ℝ) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hx : ∀ j, |x j| ≤ K) (hy : ∀ j, |y j| ≤ K) (bd : ∀ j, |d j| ≤ D) :
    let w := fun t j => exp (η j+t*d j)
    let M := fun i (f : Fin n → ℝ) t => (∑ j ∈ risk i, w t j*f j)/(∑ j ∈ risk i, w t j)
    let V := fun i t => M i (x*y) t - M i x t*M i y t
    let I := fun t => (∑ i ∈ events, V i t)/(n:ℝ)
    |(∫ t in (0:ℝ)..1, I t)-I 0| ≤ 6*K^2*D := by
  intro w M V I
  have cm i (hi : i ∈ events) f : Continuous (M i f) := by
    dsimp only [M,w]
    apply Continuous.div
    · apply continuous_finsetSum; intro j _; fun_prop
    · apply continuous_finsetSum; intro j _; fun_prop
    · intro t
      exact (sum_pos (fun j _ => exp_pos _) ⟨i,member i hi⟩).ne'
  have ci : Continuous I := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i hi
    exact (cm i hi _).sub ((cm i hi _).mul (cm i hi _))
  have step t (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖I t-I 0‖ ≤ 6*K^2*D := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h := coxSampleCrossInformationChange n hn events risk η x y d member K D hk hd hx hy bd 0 t
    apply le_trans h
    rw [sub_zero,abs_of_pos ht.1]
    exact mul_le_of_le_one_right (by positivity) ht.2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const step
  rw [intervalIntegral.integral_sub (f := I) (g := fun _ => I 0)
    (ci.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)] at h
  simpa using h
end EconometricsGuide.Survival
