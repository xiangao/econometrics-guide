import EconometricsLean.OutcomeWeights
import EconometricsLean.Dynamics

/- Results for the revised dynamic-panel passage and the outcome-weight chapter.
The DiD arguments concern the displayed estimating equations, not a package's
optimization routine or its standard errors. -/
namespace EconometricsGuide.Dynamics

/-- Chapter 11. With s+2 lags the covariance at zero persistence vanishes.
For either sign of persistence its absolute value scales by |ρ| per lag. -/
theorem deeperLag (γ ρ v : ℝ) (s : ℕ) :
    ((0:ℝ)-1)*0^(s+1)*v/(1-γ*0) = 0 ∧
    |(ρ-1)*ρ^(s+1)*v/(1-γ*ρ)| = |ρ| * |(ρ-1)*ρ^s*v/(1-γ*ρ)| := by
  constructor
  · simp
  · rw [← abs_mul, pow_succ]
    congr 1
    ring

/-- At every finite lag a difference of adjacent invalid levels is still
invalid under stationary nonzero AR(1) persistence and positive variance. -/
theorem adjacentLagViolation (γ ρ v : ℝ) (s : ℕ) (hp : ρ ≠ 0)
    (hr : |ρ| < 1) (hg : |γ*ρ| < 1) (hv : 0 < v) :
    (ρ-1)*ρ^s*v/(1-γ*ρ) - (ρ-1)*ρ^(s+1)*v/(1-γ*ρ) ≠ 0 := by
  have eq : (ρ-1)*ρ^(s+1)*v/(1-γ*ρ) = ρ*((ρ-1)*ρ^s*v/(1-γ*ρ)) := by
    rw [pow_succ]; ring
  rw [eq, ← one_sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (abs_lt.mp hr).2.ne') (lagViolation γ ρ v s hp hr hg hv)

end EconometricsGuide.Dynamics

namespace EconometricsGuide.DiD
open Matrix
open scoped Matrix
variable {I : Type*} [Fintype I]

/-- Chapter 14, lines 351–387. Push the control trend smoother onto the
signed preliminary group weights. This holds for the realized smoother. -/
theorem changeWeights (a y : I → ℝ) (S : Matrix I I ℝ) :
    a ⬝ᵥ (y - S *ᵥ y) = (a - a ᵥ* S) ⬝ᵥ y := by
  rw [dotProduct_sub, dotProduct_mulVec, sub_dotProduct]

/-- Any column reproduced by the smoother has zero weighted imbalance. -/
theorem exactBalance (a x : I → ℝ) (S : Matrix I I ℝ) (hx : S *ᵥ x = x) :
    (a - a ᵥ* S) ⬝ᵥ x = 0 := by
  rw [← changeWeights, hx, sub_self, dotProduct_zero]

/-- A treated observation with positive preliminary weight keeps that
weight whenever the regression uses only controls. -/
theorem treatedWeight (a : I → ℝ) (S : Matrix I I ℝ) (j : I)
    (hj : ∀ i, S i j = 0) (ha : 0 < a j) :
    (a - a ᵥ* S) j = a j ∧ 0 < (a - a ᵥ* S) j := by
  have h : (a ᵥ* S) j = 0 := by simp [vecMul, dotProduct, hj]
  simp [h, ha]

/-- A control may have a positive final weight even though its preliminary
weight is negative. This characterizes the sign reversal exactly. -/
theorem controlSign (a : I → ℝ) (S : Matrix I I ℝ) (j : I) :
    0 < (a - a ᵥ* S) j ↔ (a ᵥ* S) j < a j := sub_pos

/-- p and q are normalized stratum masses among treated observations and
weighted controls. Under no anticipation and conditional parallel trends
the treated change mean is trend + effect, the control mean is trend. -/
noncomputable def adjusted (p q trend effect fit : I → ℝ) : ℝ :=
  (∑ i, p i * (trend i + effect i - fit i)) - ∑ i, q i * (trend i - fit i)

theorem trendRemainder (p q trend effect fit : I → ℝ) :
    adjusted p q trend effect fit - ∑ i, p i * effect i =
    ∑ i, (p i - q i) * (trend i - fit i) := by
  unfold adjusted
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eitherFit (p q trend effect fit : I → ℝ) (h : p = q ∨ trend = fit) :
    adjusted p q trend effect fit = ∑ i, p i * effect i := by
  apply sub_eq_zero.mp
  rw [trendRemainder]
  rcases h with h | h <;> simp [h]

/-- The normalized control odds reproduce the treated masses with overlap,
the true propensity and no trimming. w is the covariate distribution. -/
theorem oddsNormalize (w e : I → ℝ) (he : ∀ i, e i < 1)
    (hm : 0 < ∑ i, w i * e i) :
    let c := fun i => w i * (1-e i) * (e i / (1-e i))
    0 < ∑ i, c i ∧
    (fun i => c i / ∑ j, c j) = (fun i => w i * e i / ∑ j, w j * e j) := by
  intro c
  have hc : c = fun i => w i * e i := by
    funext i
    dsimp [c]
    field_simp [(sub_pos.mpr (he i)).ne']
    ring
  rw [hc]
  exact ⟨hm, rfl⟩

/-- Two equally likely strata have propensities 1/2 and 499/500. Keep
treated observations but drop controls with e ≥ .995. At zero effects,
trend (0,1) and fit (0,0), even the true odds leave a nonzero contrast. -/
theorem trimmedContrast :
    let e : Bool → ℝ := fun i => if i then 499/500 else 1/2
    let c := fun i => if e i < 995/1000 then (1-e i)*(e i/(1-e i)) else 0
    adjusted (fun i => e i / ∑ j, e j) (fun i => c i / ∑ j, c j)
      (fun i => if i then 1 else 0) (fun _ => 0) (fun _ => 0) = 499/749 := by
  norm_num [adjusted, Fintype.sum_bool]

/-- The exact eight-date design in lines 395–424. Early and late cohort
shares are a and b. Double centering uses the actual shares. The two
unnormalized treated-cell masses sum the residuals over treated dates. -/
theorem treatedMasses (a b : ℝ) :
    let g := (6*a+3*b)/8
    let mid := 1-6/8-a+g
    let last := 1-6/8-(a+b)+g
    let late := 1-3/8-(a+b)+g
    a*(3*mid+3*last) = 3*a*(2-2*a-b)/4 ∧
    b*(3*late) = 3*b*(5-2*a-5*b)/8 ∧ (last < 0 ↔ 2 < 2*a+5*b) := by
  dsimp
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-- With additive untreated means and constant gains x and z within
cohort, the noise-free FWL slope and the treated-cell average can differ.
For positive shares and a never-treated group both masses are positive. -/
theorem cohortGap (a b x z : ℝ) (ha : 0 < a) (hb : 0 < b) (hn : a+b < 1) :
    let E := 3*a*(2-2*a-b)/4
    let L := 3*b*(5-2*a-5*b)/8
    0 < E ∧ 0 < L ∧
    (E*x+L*z)/(E+L) - (2*a*x+b*z)/(2*a+b) =
      3*a*b*(4*b-3)*(x-z)/(4*(E+L)*(2*a+b)) := by
  intro E L
  have hE : 0 < E := by
    have : 0 < 2-2*a-b := by linarith
    dsimp [E]; positivity
  have hL : 0 < L := by
    have : 0 < 5-2*a-5*b := by linarith
    dsimp [L]; positivity
  refine ⟨hE,hL,?_⟩
  have h₁ : E+L ≠ 0 := by positivity
  have h₂ : 2*a+b ≠ 0 := by positivity
  field_simp
  dsimp [E,L]
  ring

/-- Conditional on the three group sizes drawn by the chapter's seed 5.
The coefficient here excludes the realized sampling errors. -/
theorem eightPeriodDesign :
    let a : ℝ := 128/300
    let b : ℝ := 103/300
    let E := 3*a*(2-2*a-b)/4
    let L := 3*b*(5-2*a-5*b)/8
    2 < 2*a+5*b ∧ E/(E+L) = 61696/136783 ∧
    (3*E+L)/(E+L) = 260175/136783 ∧ (6*a+b)/(2*a+b) = 871/359 := by
  norm_num

end EconometricsGuide.DiD

namespace EconometricsGuide.DiD
open Finset
variable {I : Type*} [Fintype I]

/-- Equal weights are the unique maximizer of effective size. The
variance identity here concerns fixed weights on uncorrelated draws
of common variance. -/
theorem fullEffectiveSize [Nonempty I] (w : I → ℝ) (h : ∑ i, w i = 1) :
    1 / (∑ i, w i ^ 2) = (Fintype.card I : ℝ) ↔
    ∀ i, w i = 1 / (Fintype.card I : ℝ) := by
  let n : ℝ := Fintype.card I
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have gap : ∑ i, (w i - 1/n)^2 = (∑ i, w i ^ 2) - 1/n := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h,
      sum_const, card_univ, nsmul_eq_mul]
    change _ - _ + n * _ = _
    field_simp
    ring
  change 1 / (∑ i, w i ^ 2) = n ↔ ∀ i, w i = 1/n
  rw [one_div, inv_eq_iff_eq_inv, ← one_div, ← sub_eq_zero, ← gap,
    sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-- The four cell means. Without equality of the two untreated changes,
the discrepancy from the effect is exactly the trend difference. -/
theorem twoByTwo (t₀ t₁ c₀ c₁ effect : ℝ) :
    (t₁ + effect - t₀) - (c₁ - c₀) = effect ↔ t₁ - t₀ = c₁ - c₀ := by
  constructor <;> intro h <;> linarith

end EconometricsGuide.DiD

namespace EconometricsGuide.Moments
open ProbabilityTheory MeasureTheory Filter
open scoped Topology

/-- Chapter 5, first two displays. Apply the scalar strong law directly
to integrable transformed draws, also for pairwise independence. -/
theorem sampleMomentLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z : ℕ → Ω → ℝ) (hi : Integrable (z 0) μ)
    (hind : ∀ i j, i ≠ j → IndepFun (z i) (z j) μ)
    (hd : ∀ i, IdentDistrib (z i) (z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, z i ω) / n)
      atTop (𝓝 (∫ ω, z 0 ω ∂μ)) := strong_law_ae_real z hi hind hd

end EconometricsGuide.Moments

namespace EconometricsGuide.Dynamics
open Matrix

/-- The coordinates are the coefficients on seven consecutive centered,
orthogonal, unit-variance innovations, newest first. The lag polynomial
is 1 + a L + b L² + c L³. Set γ = 0 and y = ε. Dot products are covariances.
In order, the moments concern AR(2) in differences, level instrument
validity and first-stage relevance. -/
noncomputable def maDiagnostics (a b c : ℝ) : ℝ × ℝ × ℝ :=
  let y₀ : Fin 7 → ℝ := ![1,a,b,c,0,0,0]
  let y₁ : Fin 7 → ℝ := ![0,1,a,b,c,0,0]
  let y₂ : Fin 7 → ℝ := ![0,0,1,a,b,c,0]
  let y₃ : Fin 7 → ℝ := ![0,0,0,1,a,b,c]
  ((y₀ - y₁) ⬝ᵥ (y₂ - y₃), y₂ ⬝ᵥ (y₀ - y₁), y₂ ⬝ᵥ (y₁ - y₂))

theorem maMoments (a b c : ℝ) :
    let g₀ := 1+a^2+b^2+c^2
    let g₁ := a+a*b+b*c
    let g₂ := b+a*c
    maDiagnostics a b c = (2*g₂-g₁-c, g₂-g₁, g₁-g₀) := by
  simp [maDiagnostics, dotProduct, Fin.sum_univ_succ]
  all_goals ring_nf <;> simp

/-- Neither zero moment implies the other, even with a relevant lag. -/
theorem arTwoDistinction :
    maDiagnostics (1/2) 0 1 = (-1/2,0,-7/4) ∧
    maDiagnostics (2/3) (1/2) 0 = (0,-1/2,-25/36) := by
  norm_num [maMoments]
end EconometricsGuide.Dynamics
