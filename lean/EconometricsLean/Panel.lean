import EconometricsLean.Efficiency
import EconometricsLean.LinearEstimators
import EconometricsLean.Selection
open Finset MeasureTheory
namespace EconometricsGuide.Panel
variable {ι : Type*} [Fintype ι]

/-- Chapter 9. The part of the unit's SSR depending on a time-invariant
prediction is its squared mean residual weighted by the number of dates. -/
theorem collapseSSR (y : ι → ℝ) (fit : ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    let m := (∑ t, y t) / Fintype.card ι
    (∑ t, (y t - fit)^2) =
    (∑ t, (y t - m)^2) + Fintype.card ι * (m - fit)^2 := by
  intro m
  have zero : ∑ t, (y t-m) = 0 := by
    simp [Finset.sum_sub_distrib, m, hn, mul_div_cancel₀, mul_div_assoc']
  have id (t : ι) : (y t-fit)^2 = (y t-m)^2 + (2*(m-fit))*(y t-m) + (m-fit)^2 := by ring
  simp_rw [id, Finset.sum_add_distrib, ← Finset.mul_sum, zero]
  simp

/-- Equations 4–6. For each unit and slope vector, the residual sum of
squares equals the within sum of squares plus a nonnegative intercept
penalty. The minimizing intercept is the mean residual. Apply the
identity on each unit's own nonempty set of observed dates. -/
theorem withinProfileSSR {T k : Type*} [Fintype T] [Nonempty T] [Fintype k]
    (X : Matrix T k ℝ) (y : T → ℝ) (b : k → ℝ) (α : ℝ) :
    let mean := fun f : T → ℝ => (∑ t, f t) / Fintype.card T
    let xbar := fun j => mean (fun t => X t j)
    let c := mean y - dotProduct xbar b
    (∑ t, (y t - dotProduct (X t) b - α)^2) =
      (∑ t, (y t - mean y - dotProduct (fun j => X t j - xbar j) b)^2) +
      Fintype.card T * (c - α)^2 := by
  intro mean xbar c
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have prediction : mean (fun t => dotProduct (X t) b) = dotProduct xbar b := by
    dsimp [mean, xbar, dotProduct]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    ring
  have center : mean (fun t => y t - dotProduct (X t) b) = c := by
    dsimp only [mean, c]
    rw [Finset.sum_sub_distrib, sub_div, ← prediction]
  have id := collapseSSR (fun t => y t - dotProduct (X t) b) α hn
  change _ = (∑ t, (y t - dotProduct (X t) b - mean (fun v => y v - dotProduct (X v) b))^2) +
    Fintype.card T * (mean (fun v => y v - dotProduct (X v) b) - α)^2 at id
  rw [center] at id
  rw [id]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have split : dotProduct (fun j => X t j - xbar j) b =
      dotProduct (X t) b - dotProduct xbar b := by
    simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [split]
  dsimp only [c]
  ring

/-- Chapter 11. The difference between two adjacent-window means is
determined by the endpoints; this permits distinct means for the lag and outcome. -/
theorem windowMeanGap (y : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ range T, y (t+1))/(T:ℝ) - (∑ t ∈ range T, y t)/(T:ℝ) =
    (y T - y 0)/(T:ℝ) := by
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub]

/-- Chapter 11. For Anderson–Hsiao or Arellano–Bond, a lag orthogonal
to both adjacent innovations is orthogonal to the differenced innovation. -/
theorem differencedMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z u prev : Ω → ℝ) (h : Integrable (z*u) μ) (hp : Integrable (z*prev) μ)
    (now : ∫ ω, (z*u) ω ∂μ = 0) (lag : ∫ ω, (z*prev) ω ∂μ = 0) :
    ∫ ω, z ω*(u ω - prev ω) ∂μ = 0 := by
  simp_rw [mul_sub]
  change (∫ ω, (z*u) ω - (z*prev) ω ∂μ) = 0
  rw [integral_sub h hp, now, lag, sub_zero]

/-- Ch. 12. Mean imputation at the observed mean preserves the point mean
but divides the observed sum of squared deviations by the larger degrees of freedom. -/
theorem meanImputation_variance (ss : ℝ) (observed missing : ℕ)
    (hs : ss > 0) (ho : 1 < observed) (hm : 0 < missing) :
    ss / ((observed:ℝ) + missing - 1) < ss / ((observed:ℝ) - 1) := by
  have o : 1 < (observed : ℝ) := by exact_mod_cast ho
  have m : 0 < (missing : ℝ) := by exact_mod_cast hm
  apply div_lt_div_of_pos_left hs <;> linarith

/-- Within a unit, the centered composite errors at two dates share the
unit-effect variance. The idiosyncratic variance adds only on the diagonal.
Orthogonality suffices for the cross terms to vanish. -/
theorem randomEffectsCovariance {Ω t : Type*} [MeasurableSpace Ω] [DecidableEq t]
    (P : Measure Ω) [IsProbabilityMeasure P] (a : Ω → ℝ) (e : t → Ω → ℝ)
    (A E : ℝ) (aa : Integrable (a*a) P)
    (ae : ∀ s, Integrable (a*e s) P) (ee : ∀ s u, Integrable (e s*e u) P)
    (unit : (∫ ω, (a*a) ω ∂P) = A) (orth : ∀ s, (∫ ω, (a*e s) ω ∂P) = 0)
    (dates : ∀ s u, (∫ ω, (e s*e u) ω ∂P) = if s=u then E else 0) (s u : t) :
    (∫ ω, (a ω+e s ω)*(a ω+e u ω) ∂P) = A + if s=u then E else 0 := by
  have decomp (ω) : (a ω+e s ω)*(a ω+e u ω) =
      ((a*a) ω+(a*e u) ω)+((a*e s) ω+(e s*e u) ω) := by simp; ring
  simp_rw [decomp]
  change (∫ ω, (a*a + a*e u) ω + (a*e s + e s*e u) ω ∂P) = _
  rw [integral_add (aa.add (ae u)) ((ae s).add (ee s u))]
  simp only [Pi.add_apply]
  rw [integral_add aa (ae u),
    integral_add (ae s) (ee s u), unit, orth, orth, dates]
  simp

open Matrix
open scoped Matrix

/-- Quasi-demeaning whitens the random-effects covariance up to the
idiosyncratic variance. P averages over the dates of one unit. -/
theorem randomEffectsGLS {t : Type*} [Fintype t] [Nonempty t] [DecidableEq t]
    (A E : ℝ) (ha : 0 ≤ A) (he : 0 < E) :
    let T : ℝ := Fintype.card t
    let P : Matrix t t ℝ := fun _ _ => T⁻¹
    let θ := 1-Real.sqrt (E/(E+T*A))
    let W := (1 : Matrix t t ℝ)-θ • P
    let V := E • (1 : Matrix t t ℝ)+(T*A) • P
    W*V*Wᵀ = E • (1 : Matrix t t ℝ) := by
  intro T P θ W V
  have ht : 0 < T := Nat.cast_pos.mpr Fintype.card_pos
  have denom : 0 < E+T*A := by positivity
  have idempotent : P*P = P := by
    ext i j
    simp [Matrix.mul_apply,P]
    change T*(T⁻¹*T⁻¹) = T⁻¹
    field_simp [ht.ne']
  have sym : Wᵀ = W := by
    simp [W,Matrix.transpose_sub,Matrix.transpose_smul,show Pᵀ = P from rfl]
  have root := Real.sq_sqrt (div_nonneg he.le denom.le)
  have norm := (eq_div_iff denom.ne').mp root
  rw [sym]
  dsimp only [W,V]
  simp only [sub_mul,mul_sub,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,idempotent,smul_smul,smul_add,smul_sub]
  match_scalars <;> dsimp [θ] <;> nlinarith only [norm]

/-- For centered FE and RE limits, efficiency makes the FE-minus-RE
contrast orthogonal to RE. Under those two cross-moment restrictions its
covariance is the FE covariance minus the RE covariance, entry by entry. -/
theorem hausmanCovarianceDifference {Ω k : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f r : k → Ω → ℝ) (a b : k)
    (ff : Integrable (f a*f b) P) (fr : Integrable (f a*r b) P)
    (rf : Integrable (r a*f b) P) (rr : Integrable (r a*r b) P)
    (orth₁ : (∫ ω, ((f a-r a)*r b) ω ∂P) = 0)
    (orth₂ : (∫ ω, (r a*(f b-r b)) ω ∂P) = 0) :
    (∫ ω, ((f a-r a)*(f b-r b)) ω ∂P) =
      (∫ ω, (f a*f b) ω ∂P) - ∫ ω, (r a*r b) ω ∂P := by
  rw [sub_mul] at orth₁
  rw [mul_sub] at orth₂
  simp only [Pi.sub_apply,integral_sub fr rr,integral_sub rf rr] at orth₁ orth₂
  rw [sub_mul,mul_sub,mul_sub]
  change (∫ ω, (f a*f b-f a*r b) ω - (r a*f b-r a*r b) ω ∂P) = _
  rw [integral_sub (ff.sub fr) (rf.sub rr)]
  simp only [Pi.sub_apply, integral_sub ff fr, integral_sub rf rr]
  linarith

/-- In the regression augmented by the unit mean, its coefficient is the
between-minus-within contrast. This is the restriction tested by the
regression-based Hausman test. -/
theorem mundlakWithinBetween (x mean withinSlope betweenSlope : ℝ) :
    withinSlope*(x-mean)+betweenSlope*mean =
      withinSlope*x+(betweenSlope-withinSlope)*mean := by ring

/-- FE regresses the demeaned outcome on the demeaned design. Its map is
a left inverse of the level design whenever the within Gram is invertible.
Under efficient RE GLS the difference of covariance matrices is exactly
the covariance of FE minus RE. M is the within transformation. -/
theorem withinGLSHausman {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (M S : Matrix n n ℝ) (D : Matrix n k ℝ)
    (hs : IsUnit S.det) (symm : Sᵀ = S) (hg : IsUnit (Dᵀ*S⁻¹*D).det)
    (hw : IsUnit ((M*D)ᵀ*(M*D)).det) :
    let F := LinearEstimators.leftInverse (M*D)*M
    let R := Efficiency.optimalMap D S
    F*S*Fᵀ-R*S*Rᵀ = (F-R)*S*(F-R)ᵀ := by
  intro F R
  apply Efficiency.hausmanCovariance D S F hs hg symm
  exact (Matrix.mul_assoc _ _ _).trans (LinearEstimators.leftInverse_design _ hw)

open Filter ProbabilityTheory
open scoped Topology

/-- Estimate the unit-effect variance by a fitted cross-date residual product
and the idiosyncratic variance by a fitted squared residual minus that product.
Units are independent in pairs; the two dates in a unit may be dependent. -/
theorem fittedPanelComponents {Θ Ω T : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace C(Θ, ℝ)] [BorelSpace C(Θ, ℝ)]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ a b, a ≠ b → IndepFun (X a) (X b) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (u v : T → C(Θ, ℝ)) (est : ℕ → Ω → Θ) (θ : Θ)
    (consistent : TendstoInMeasure P est atTop (fun _ => θ)) (A E : ℝ) :
    let m := fun (diag : Bool) z => if diag then u z*u z else u z*v z
    let avg := fun (n : ℕ) ω j => (n:ℝ)⁻¹ * ∑ i ∈ range n, m j (X i ω) (est n ω)
    let components := fun (z : Bool → ℝ) => (z false,z true-z false)
    (∀ j, Measurable (m j)) → (∀ j, Integrable (fun ω => m j (X 0 ω)) P) →
    (∫ ω, m false (X 0 ω) θ ∂P) = A → (∫ ω, m true (X 0 ω) θ ∂P) = A+E →
    (∀ n, AEStronglyMeasurable (avg n) P) →
    TendstoInMeasure P (fun n ω => components (avg n ω)) atTop (fun _ => (A,E)) := by
  intro m avg components mm env cross diag hm
  have joint := Selection.fittedJointMoments P X ind ident m mm env est θ consistent hm
  have cc : Continuous components :=
    (continuous_apply false).prodMk ((continuous_apply true).sub (continuous_apply false))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => cc.comp_aestronglyMeasurable (hm n))).2
  intro ns hn
  obtain ⟨ms,hs,h⟩ := (joint.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hs,h.mono fun ω hω => ?_⟩
  have lim := cc.continuousAt.tendsto.comp hω
  have target : components (fun j => ∫ ω, m j (X 0 ω) θ ∂P) = (A,E) := by
    simp [components,cross,diag]
  rwa [target] at lim

/-- Plugging the fitted components into quasi-demeaning is consistent even
at zero unit-effect variance. The population denominator must be positive. -/
theorem fittedQuasiDemeaning {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (fit : ℕ → Ω → ℝ × ℝ) (A E T : ℝ)
    (den : 0 < E+T*A) (hm : ∀ n, AEStronglyMeasurable (fit n) P)
    (consistent : TendstoInMeasure P fit atTop (fun _ => (A,E))) :
    let factor := fun z : ℝ × ℝ => 1-Real.sqrt (z.2/(z.2+T*z.1))
    TendstoInMeasure P (fun n ω => factor (fit n ω)) atTop (fun _ => factor (A,E)) := by
  intro factor
  have cc : ContinuousAt factor (A,E) := by
    dsimp [factor]
    fun_prop (disch := exact den.ne')
  have meas : Measurable factor := by dsimp [factor]; fun_prop
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (meas.comp_aemeasurable (hm n).aemeasurable).aestronglyMeasurable)).2
  intro ns hn
  obtain ⟨ms,hs,h⟩ := (consistent.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hs,h.mono fun ω hω => cc.tendsto.comp hω⟩

end EconometricsGuide.Panel
open Finset
namespace EconometricsGuide.Panel
/-- In the long regression on levels and unit means, the level slope
minimizes within SSR and the sum of slopes minimizes date-count-weighted
between SSR. This characterizes all minimizers on unbalanced panels. -/
theorem mundlakFit {I k : Type*} [Fintype I] [Fintype k]
    (T : I → Type*) [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (X : ∀ i, Matrix (T i) k ℝ) (y : ∀ i, T i → ℝ) :
    let avg := fun i (v : T i → ℝ) => (∑ t, v t)/(Fintype.card (T i):ℝ)
    let xb := fun i j => avg i (fun t => X i t j)
    let loss := fun b d => ∑ i, ∑ t, (y i t-dotProduct (X i t) b-dotProduct (xb i) d)^2
    let W := fun b => ∑ i, ∑ t, (y i t-avg i (y i)-dotProduct (fun j => X i t j-xb i j) b)^2
    let B := fun c => ∑ i, (Fintype.card (T i):ℝ)*(avg i (y i)-dotProduct (xb i) c)^2
    ∀ b d, (∀ b' d', loss b d ≤ loss b' d') ↔
      (∀ b', W b ≤ W b') ∧ (∀ c, B (b+d) ≤ B c) := by
  intro avg xb loss W B
  have split (b d : k → ℝ) : loss b d = W b + B (b+d) := by
    dsimp only [loss,W,B]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [withinProfileSSR (X i) (y i) b (dotProduct (xb i) d), dotProduct_add]
    change _ + _ * ((avg i (y i) - dotProduct (xb i) b) - dotProduct (xb i) d)^2 = _
    ring
  intro b d
  simp_rw [split]
  constructor
  · intro h
    constructor
    · intro b'
      have hh := h b' ((b+d)-b')
      simpa using hh
    · intro c
      have hh := h b (c-b)
      simpa using hh
  · rintro ⟨hw,hb⟩ b' d'
    exact add_le_add (hw b') (hb (b'+d'))
end EconometricsGuide.Panel

namespace EconometricsGuide.Panel
/-- Chapter 9, collapsing a balanced panel. For any coefficient contrast
with a constant observation weight within each unit, sum the covariance
entries contributed by the shared unit effect and the individual shocks.
Independent units have no cross-unit terms. -/
theorem pooledClusterInflation {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]
    (a : I → ℝ) (c u : ℝ) (total : 0 < c+u) :
    let n := (Fintype.card T : ℝ)
    let actual := ∑ i, ∑ t : T, ∑ s : T, (a i)^2*(c + if t = s then u else 0)
    let naive := ∑ i, ∑ _ : T, (a i)^2*(c+u)
    actual = (1+(n-1)*(c/(c+u)))*naive := by
  classical
  intro n actual naive
  have row i t : (∑ s : T, (a i)^2*(c + if t = s then u else 0)) =
      n*((a i)^2*c)+(a i)^2*u := by
    simp [mul_add, mul_ite, sum_add_distrib,n,nsmul_eq_mul]
  change (∑ i, ∑ t : T, ∑ s : T, _) = _*(∑ i, ∑ _ : T, _)
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [row, sum_const, card_univ, nsmul_eq_mul]
  dsimp [n]
  field_simp [total.ne']
  <;> ring

/-- One observation can always be matched by its unit intercept for every
slope. Such a unit contributes zero to the profiled fixed-effects SSR. -/
theorem singletonUnitProfile (y prediction : ℝ) :
    (∃ intercept, (y-prediction-intercept)^2 = 0) ∧
    (∀ intercept : ℝ, (y-prediction-intercept)^2 = 0 ↔ intercept = y-prediction) := by
  refine ⟨⟨y-prediction, by simp⟩, ?_⟩
  intro intercept
  rw [sq_eq_zero_iff, sub_eq_zero, eq_comm]
end EconometricsGuide.Panel

namespace EconometricsGuide.Panel
open RealInnerProductSpace
/-- Chapter 9 simulation. After centering, x = μ + v and the omitted
unit effect is μ + a. The structural slope is one. The covariance ratio
depends on the variance of v; averaging six independent unit-variance
shocks replaces it by 1/6. Orthogonality suffices for the calculation. -/
theorem correlatedUnitSlope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ v a e : H) (s : ℝ) (unitVar : ⟪μ,μ⟫ = 1) (noiseVar : ⟪v,v⟫ = s)
    (orth : ⟪μ,v⟫ = 0) (unitNoise : ⟪μ+v,a⟫ = 0) (error : ⟪μ+v,e⟫ = 0) :
    let x := μ+v
    let y := x+(μ+a)+e
    ⟪x,y⟫/⟪x,x⟫ = 1+1/(1+s) := by
  intro x y
  have rev : ⟪v,μ⟫ = 0 := by rw [real_inner_comm,orth]
  have gram : ⟪x,x⟫ = 1+s := by simp [x,inner_add_left,inner_add_right,unitVar,noiseVar,orth,rev]
  have cov : ⟪x,μ⟫ = 1 := by simp [x,inner_add_left,unitVar,rev]
  have ns : 0 ≤ s := by rw [← noiseVar]; exact real_inner_self_nonneg
  dsimp only [y]
  rw [inner_add_right x (x+(μ+a)) e,inner_add_right x x (μ+a),inner_add_right x μ a,gram,cov,unitNoise,error]
  field_simp [show (1:ℝ)+s ≠ 0 by linarith]
  <;> ring
end EconometricsGuide.Panel
