import Mathlib
import EconometricsLean.Population
open Finset Matrix
open scoped Matrix
namespace EconometricsGuide.Weights
variable {ι : Type*} [Fintype ι]

/-- Eq. weight-gap. Gap from the unweighted ATE is empirical covariance
divided by the mean weight (covariance uses denominator n). -/
theorem effectGap (w β : ι → ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) (hw : ∑ i, w i ≠ 0) :
    let n := (Fintype.card ι : ℝ)
    let mw := (∑ i, w i)/n
    let mb := (∑ i, β i)/n
    (∑ i, w i*β i)/(∑ i, w i) - mb = ((∑ i, w i*β i)/n - mw*mb)/mw := by
  dsimp only
  field_simp
  ring

/-- Eq. sloc-main. The derivative holds the two conditional variances fixed. -/
theorem treatedShareDerivative (ρ v₀ v₁ : ℝ) (h : ρ*v₁ + (1-ρ)*v₀ ≠ 0) :
    HasDerivAt (fun p => (1-p)*v₀/(p*v₁ + (1-p)*v₀))
      (-v₀*v₁/(ρ*v₁ + (1-ρ)*v₀)^2) ρ := by
  have hn := ((hasDerivAt_const ρ (1:ℝ)).sub (hasDerivAt_id ρ)).mul_const v₀
  have hd := ((hasDerivAt_id ρ).mul_const v₁).add hn
  convert hn.div hd h using 1
  simp
  ring

/-- Eqs. 4–5. A centered direction splits into two equal masses. Taking the ratio
of the two centroid differences recovers the slope. -/
theorem centroidSlope (d x y : ι → ℝ) (hc : ∑ i, d i = 0)
    (positive : (∑ i, max (d i) 0) ≠ 0) :
    let W := ∑ i, max (d i) 0
    let L := ∑ i, max (-d i) 0
    let gap := fun v : ι → ℝ =>
      (∑ i, max (d i) 0 * v i)/W - (∑ i, max (-d i) 0 * v i)/L
    d ⬝ᵥ y / (d ⬝ᵥ x) = gap y / gap x := by
  have split (i : ι) : max (d i) 0 - max (-d i) 0 = d i := by
    rcases le_total 0 (d i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have balance : (∑ i, max (d i) 0) = ∑ i, max (-d i) 0 := by
    apply sub_eq_zero.mp
    simpa only [← sum_sub_distrib, split] using hc
  have parts (v : ι → ℝ) : (∑ i, max (d i) 0*v i) - (∑ i, max (-d i) 0*v i) = d ⬝ᵥ v := by
    simp only [← sum_sub_distrib, ← sub_mul, split, dotProduct]
  dsimp only
  rw [← balance, ← sub_div, ← sub_div, parts, parts, div_div_div_cancel_right₀ positive]

/-- Eq. ess. Normalized weights have effective sample size at most the sample size. -/
theorem effectiveCountBound (w : ι → ℝ) (h : ∑ i, w i = 1) :
    1/(∑ i, w i^2) ≤ Fintype.card ι := by
  have cs : (∑ i, w i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, w i^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := w))
  rw [h,one_pow] at cs
  have nonneg : 0 ≤ ∑ i, w i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have positive : 0 < ∑ i, w i^2 := by
    by_contra! z
    rw [le_antisymm z nonneg, mul_zero] at cs
    norm_num at cs
  exact (div_le_iff₀ positive).mpr cs

/-- Eq. moment. With m₂ and m₃ the second and third raw moments of the
propensity, the overlap-weighted mean propensity is a convex combination
of the two group means when the variance weights are nondegenerate. -/
theorem overlapPropensityMoment (ρ m₂ m₃ : ℝ) (ht : ρ ≠ 0) (hc : 1-ρ ≠ 0)
    (overlap : ρ-m₂ ≠ 0) :
    let μ₁ := m₂/ρ
    let μ₀ := (ρ-m₂)/(1-ρ)
    let V₁ := m₃/ρ-μ₁^2
    let V₀ := (m₂-m₃)/(1-ρ)-μ₀^2
    let w := (1-ρ)*V₀/(ρ*V₁+(1-ρ)*V₀)
    ρ*V₁+(1-ρ)*V₀ ≠ 0 → (m₂-m₃)/(ρ-m₂) = w*μ₁+(1-w)*μ₀ := by
  intro μ₁ μ₀ V₁ V₀ w nondeg
  have cross : (m₂-m₃)*(ρ*V₁+(1-ρ)*V₀) =
      (ρ-m₂)*((1-ρ)*V₀*μ₁+ρ*V₁*μ₀) := by
    dsimp [μ₁,μ₀,V₁,V₀]
    field_simp
    ring
  dsimp only [w]
  field_simp [nondeg,overlap]
  linear_combination cross

/-- Eq. sloc-main. If the conditional causal mean contrast is affine in
propensity, the overlap-weighted effect is the variance-weighted mixture
of its treated and untreated averages. -/
theorem affineEffectMixture (ρ m₂ m₃ intercept slope : ℝ) (ht : ρ ≠ 0)
    (hc : 1-ρ ≠ 0) (overlap : ρ-m₂ ≠ 0) :
    let μ₁ := m₂/ρ
    let μ₀ := (ρ-m₂)/(1-ρ)
    let V₁ := m₃/ρ-μ₁^2
    let V₀ := (m₂-m₃)/(1-ρ)-μ₀^2
    let w := (1-ρ)*V₀/(ρ*V₁+(1-ρ)*V₀)
    ρ*V₁+(1-ρ)*V₀ ≠ 0 →
      intercept+slope*((m₂-m₃)/(ρ-m₂)) =
        w*(intercept+slope*μ₁)+(1-w)*(intercept+slope*μ₀) := by
  intro μ₁ μ₀ V₁ V₀ w nondeg
  rw [overlapPropensityMoment ρ m₂ m₃ ht hc overlap nondeg]
  change intercept+slope*(w*μ₁+(1-w)*μ₀) = _
  ring

/-- Finite-stratum causal version of eq. sloc-main. The effect function is
the common treated and untreated conditional mean effect under conditional
mean exchangeability. The mass of stratum i is q i and its propensity is p i. -/
theorem stratumEffectMixture {ι : Type*} [Fintype ι] (q p τ : ι → ℝ)
    (total : ∑ i, q i = 1) (intercept slope : ℝ)
    (affine : ∀ i, τ i = intercept+slope*p i) :
    let ρ := ∑ i, q i*p i
    let m₂ := ∑ i, q i*(p i)^2
    let m₃ := ∑ i, q i*(p i)^3
    let V₁ := m₃/ρ-(m₂/ρ)^2
    let V₀ := (m₂-m₃)/(1-ρ)-((ρ-m₂)/(1-ρ))^2
    let w := (1-ρ)*V₀/(ρ*V₁+(1-ρ)*V₀)
    ρ ≠ 0 → 1-ρ ≠ 0 → ρ-m₂ ≠ 0 → ρ*V₁+(1-ρ)*V₀ ≠ 0 →
    (∑ i, q i*p i*(1-p i)*τ i)/(ρ-m₂) =
      w*((∑ i, q i*p i*τ i)/ρ)+(1-w)*((∑ i, q i*(1-p i)*τ i)/(1-ρ)) := by
  intro ρ m₂ m₃ V₁ V₀ w ht hc ho hv
  have avg (z : ι → ℝ) (mass first : ℝ) (hm : ∑ i, z i = mass)
      (hf : ∑ i, z i*p i = first) (hn : mass ≠ 0) :
      (∑ i, z i*τ i)/mass = intercept+slope*(first/mass) := by
    have terms (i) : z i*τ i = z i*intercept + (z i*p i)*slope := by rw [affine]; ring
    simp only [terms,Finset.sum_add_distrib,← Finset.sum_mul,hm,hf]
    field_simp
    ring
  have split (f g : ι → ℝ) : ∑ i, f i*(1-g i) = (∑ i, f i)-(∑ i, f i*g i) := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  have prod (i) : q i*p i*p i = q i*(p i)^2 := by ring
  have triple (i) : q i*p i*(1-p i)*p i = q i*(p i)^2-q i*(p i)^3 := by ring
  have double (i) : q i*(1-p i)*p i = q i*p i-q i*(p i)^2 := by ring
  rw [avg (fun i => q i*p i*(1-p i)) (ρ-m₂) (m₂-m₃)
    (by simp only [split,prod,ρ,m₂]) (by simp only [triple,Finset.sum_sub_distrib,m₂,m₃]) ho,
    avg (fun i => q i*p i) ρ m₂ rfl (by simp only [prod,m₂]) ht,
    avg (fun i => q i*(1-p i)) (1-ρ) (ρ-m₂) (by rw [split,total])
      (by simp only [double,Finset.sum_sub_distrib,ρ,m₂]) hc]
  exact affineEffectMixture ρ m₂ m₃ intercept slope ht hc ho hv

/-- Eq. reversed. When the two within-group variances are equal and
positive, the exact ATT weight is the untreated share. -/
theorem equalVarianceTreatedWeight (ρ V : ℝ) (hv : 0 < V) :
    (1-ρ)*V/(ρ*V+(1-ρ)*V) = 1-ρ := by
  rw [show ρ*V+(1-ρ)*V = V by ring]
  exact mul_div_cancel_right₀ _ hv.ne'

/-- The exact projection-group mixture minus its reversed-share
approximation depends on the variance imbalance and the group effect gap.
The group effects here are those in the projection decomposition. -/
theorem reversedShareApproximationError (ρ v₀ v₁ att atu : ℝ)
    (h : ρ*v₁ + (1-ρ)*v₀ ≠ 0) :
    let d := ρ*v₁ + (1-ρ)*v₀
    let w := (1-ρ)*v₀/d
    (w*att + (1-w)*atu) - ((1-ρ)*att + ρ*atu) =
      ρ*(1-ρ)*(v₀-v₁)*(att-atu)/d := by
  dsimp only
  field_simp [h]
  ring

/-- Chapter 13, reversed-share approximation. Three equally frequent
strata with treatment propensities 1/4, 1/2 and 3/4 have equal positive
within-group propensity variances. Under random assignment within strata,
a causal effect of one in the middle stratum and zero elsewhere produces
an overlap target of 2/5 and a reversed-share effect of 1/3. -/
theorem reversedShareNonlinearExample :
    let p : Fin 3 → ℝ := ![1/4, 1/2, 3/4]
    let effect : Fin 3 → ℝ := ![0, 1, 0]
    let avg := fun (w f : Fin 3 → ℝ) => (∑ i, w i * f i) / ∑ i, w i
    let variance := fun (w : Fin 3 → ℝ) => avg w (fun i => (p i - avg w p)^2)
    let control := fun i => 1 - p i
    let share := (∑ i, p i) / 3
    share = 1/2 ∧ variance p = 5/144 ∧ variance control = 5/144 ∧
    avg (fun i => p i * control i) effect = 2/5 ∧
    (1-share)*avg p effect + share*avg control effect = 1/3 := by
  norm_num [Fin.sum_univ_succ]

/-- Within one stratum, consistency, overlap and conditional mean
exchangeability identify the effect for both treatment groups by the same
observed contrast. The finite distribution q is conditional on the stratum. -/
theorem stratumCausalContrast {ι : Type*} [Fintype ι]
    (q D Y Y₀ Y₁ : ι → ℝ) (p : ℝ) (treated : 0 < p) (control : p < 1)
    (binary : ∀ i, D i = 0 ∨ D i = 1)
    (observed : ∀ i, Y i = D i*Y₁ i+(1-D i)*Y₀ i)
    (ex₁ : ∑ i, q i*D i*Y₁ i = p*(∑ i, q i*Y₁ i))
    (ex₀ : ∑ i, q i*D i*Y₀ i = p*(∑ i, q i*Y₀ i)) :
    let diff := (∑ i, q i*D i*Y i)/p - (∑ i, q i*(1-D i)*Y i)/(1-p)
    diff = (∑ i, q i*D i*(Y₁ i-Y₀ i))/p ∧
      diff = (∑ i, q i*(1-D i)*(Y₁ i-Y₀ i))/(1-p) := by
  intro diff
  have obs₁ (i) : q i*D i*Y i = q i*D i*Y₁ i := by
    rw [observed]; rcases binary i with h | h <;> simp [h]
  have obs₀ (i) : q i*(1-D i)*Y i = q i*(1-D i)*Y₀ i := by
    rw [observed]; rcases binary i with h | h <;> simp [h]
  have comp (y : ι → ℝ) (ex : ∑ i, q i*D i*y i = p*(∑ i, q i*y i)) :
      ∑ i, q i*(1-D i)*y i = (1-p)*(∑ i, q i*y i) := by
    have eqn (i) : q i*(1-D i)*y i = q i*y i-q i*D i*y i := by ring
    simp only [eqn,Finset.sum_sub_distrib,ex]
    ring
  dsimp only [diff]
  have delta (w : ι → ℝ) : (∑ i, w i*(Y₁ i-Y₀ i)) = (∑ i, w i*Y₁ i)-(∑ i, w i*Y₀ i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
  simp only [obs₁,obs₀,delta (fun i => q i*D i),delta (fun i => q i*(1-D i)),ex₁,ex₀,comp Y₁ ex₁,comp Y₀ ex₀]
  constructor <;> field_simp [treated.ne', (sub_pos.mpr control).ne'] <;> ring

open MeasureTheory ProbabilityTheory

/-- For square-integrable population variables, the expected conditional
covariance plus the covariance of group means equals pooled covariance. -/
theorem totalGroupCrossMoment {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (x y : Ω → ℝ) (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    let mx := P[x|g]
    let my := P[y|g]
    let within := ∫ ω, P[fun t => x t*y t|g] ω-mx ω*my ω ∂P
    let between := (∫ ω, mx ω*my ω ∂P)-(∫ ω, mx ω ∂P)*(∫ ω, my ω ∂P)
    within+between = (∫ ω, x ω*y ω ∂P)-(∫ ω, x ω ∂P)*(∫ ω, y ω ∂P) := by
  dsimp only
  have prod : Integrable (fun ω => P[x|g] ω * P[y|g] ω) P :=
    (hx.condExp (m := g)).integrable_mul (hy.condExp (m := g))
  rw [integral_sub (integrable_condExp (m := g) (f := fun t => x t*y t)) prod]
  simp only [integral_condExp hg]
  ring

/-- Eq. pooled. Under positive within and between regressor variation,
the pooled population slope averages the two projection slopes in proportion
to their contributions to the variance of the regressor. -/
theorem pooledPopulationSlope {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (x y : Ω → ℝ) (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    let mx := P[x|g]
    let my := P[y|g]
    let vw := ∫ ω, (condVar g x P) ω ∂P
    let vb := variance mx P
    let cw := ∫ ω, P[fun t => x t*y t|g] ω-mx ω*my ω ∂P
    let cb := (∫ ω, mx ω*my ω ∂P)-(∫ ω, mx ω ∂P)*(∫ ω, my ω ∂P)
    0 < vw → 0 < vb →
    ((∫ ω, x ω*y ω ∂P)-(∫ ω, x ω ∂P)*(∫ ω, y ω ∂P))/variance x P =
      (vw*(cw/vw)+vb*(cb/vb))/(vw+vb) := by
  intro mx my vw vb cw cb hw hb
  have cross : cw+cb = _ := @totalGroupCrossMoment Ω m₀ P _ g hg x y hx hy
  have var : vw+vb = @variance Ω m₀ x P := integral_condVar_add_variance_condExp hg hx
  rw [← var,← cross]
  congr 1
  field_simp [hw.ne',hb.ne']

/-- Eq. fe-target for a balanced panel, retaining the realized disturbance
score. Group-constant regression weights allow inverse-variation reweighting. -/
theorem weightedWithinSlope {I T : Type*} [Fintype I] [Fintype T] [Nonempty T]
    (x u : I → T → ℝ) (α β w : I → ℝ) :
    let μ := fun i => (∑ t, x i t)/(Fintype.card T : ℝ)
    let d := fun i t => x i t-μ i
    let W := fun i => ∑ t, (d i t)^2
    let y := fun i t => α i+β i*x i t+u i t
    (∑ i, w i*(∑ t, d i t*y i t))/(∑ i, w i*W i) =
      (∑ i, w i*W i*β i)/(∑ i, w i*W i) +
      (∑ i, w i*(∑ t, d i t*u i t))/(∑ i, w i*W i) := by
  intro μ d W y
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have centered (i) : ∑ t, d i t = 0 := by
    simp [d,μ,Finset.sum_sub_distrib,hn,mul_div_assoc']
  have term (i t) : d i t*y i t = d i t*(α i+β i*μ i)+(d i t)^2*β i+d i t*u i t := by
    dsimp [d,y]
    ring
  simp_rw [term,Finset.sum_add_distrib,← Finset.sum_mul,centered,zero_mul,zero_add]
  simp only [W,mul_add,Finset.sum_add_distrib,mul_assoc,add_div]

/-- Inverse within-variation weights recover the unit-average slope
component whenever every unit has positive within variation. -/
theorem inverseWithinVariationTarget {I : Type*} [Fintype I]
    (W β : I → ℝ) (moves : ∀ i, 0 < W i) :
    (∑ i, (W i)⁻¹*W i*β i)/(∑ i, (W i)⁻¹*W i) =
      (∑ i, β i)/(Fintype.card I : ℝ) := by
  simp [fun i => inv_mul_cancel₀ (moves i).ne']

/-- Conditional target of fixed-design FE under zero conditional error means,
including group-constant WLS weights. -/
theorem conditionalWithinTarget {I T Ω : Type*} [Fintype I] [Fintype T] [Nonempty T]
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (x : I → T → ℝ) (α β w : I → ℝ) (u : I → T → Ω → ℝ)
    (hi : ∀ i t, Integrable (u i t) P) (hz : ∀ i t, P[u i t|g] =ᵐ[P] 0) :
    let d := fun i t => x i t-(∑ s, x i s)/(Fintype.card T : ℝ)
    let W := fun i => ∑ t, (d i t)^2
    let den := ∑ i, w i*W i
    let y := fun i t ω => α i+β i*x i t+u i t ω
    P[fun ω => (∑ i, w i*(∑ t, d i t*y i t ω))/den|g] =ᵐ[P]
      fun _ => (∑ i, w i*W i*β i)/den := by
  intro d W den y
  let target := (∑ i, w i*W i*β i)/den
  let a := fun (j : I × T) (_ : Ω) => w j.1*d j.1 j.2/den
  let err := fun j : I × T => u j.1 j.2
  have unb := Population.unbiased_linearEstimate (m₀ := m₀) hg target a err
    (fun _ => stronglyMeasurable_const) (fun j => hi j.1 j.2)
    (fun j => (hi j.1 j.2).const_mul _) (fun j => hz j.1 j.2)
  convert unb using 2
  funext ω
  change (∑ i, w i*(∑ t, d i t*y i t ω))/den = target + (∑ j, a j*err j) ω
  rw [show (∑ i, w i*(∑ t, d i t*y i t ω))/den =
      target + (∑ i, w i*(∑ t, d i t*u i t ω))/den from
        weightedWithinSlope x (fun i t => u i t ω) α β w]
  simp only [Finset.sum_apply,Pi.mul_apply,Fintype.sum_prod_type,a,err,Finset.mul_sum,
    Finset.sum_div,mul_assoc,div_mul_eq_mul_div]

open Filter

/-- Under pairwise independent, identically distributed observation pairs,
the sample pooled OLS slope with intercept converges almost surely to its
population projection slope. -/
theorem pooledSlopeStrongLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (z : ℕ → Ω → ℝ × ℝ)
    (ind : ∀ i j, i ≠ j → IndepFun (z i) (z j) P)
    (ident : ∀ i, IdentDistrib (z i) (z 0) P P)
    (hx : MemLp (fun ω => (z 0 ω).1) 2 P) (hy : MemLp (fun ω => (z 0 ω).2) 2 P)
    (varpos : 0 < variance (fun ω => (z 0 ω).1) P) :
    let avg := fun (f : ℝ × ℝ → ℝ) (n : ℕ) ω => (∑ i ∈ Finset.range n, f (z i ω))/(n:ℝ)
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (avg (fun t => t.1*t.2) n ω-avg Prod.fst n ω*avg Prod.snd n ω)/
      (avg (fun t => t.1^2) n ω-(avg Prod.fst n ω)^2)) atTop
      (nhds (((∫ ω, (z 0 ω).1*(z 0 ω).2 ∂P)-
        (∫ ω, (z 0 ω).1 ∂P)*(∫ ω, (z 0 ω).2 ∂P))/variance (fun ω => (z 0 ω).1) P)) := by
  intro avg
  have law (f : ℝ × ℝ → ℝ) (mf : Measurable f) (hi : Integrable (fun ω => f (z 0 ω)) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => avg f n ω) atTop (nhds (∫ ω, f (z 0 ω) ∂P)) :=
    strong_law_ae_real _ hi (fun i j h => (ind i j h).comp mf mf) (fun i => (ident i).comp mf)
  have ve := variance_def' hx
  filter_upwards [law Prod.fst measurable_fst (hx.integrable one_le_two),
    law Prod.snd measurable_snd (hy.integrable one_le_two),
    law (fun t => t.1*t.2) (by fun_prop) (hx.integrable_mul hy),
    law (fun t => t.1^2) (by fun_prop) hx.integrable_sq] with ω h₁ h₂ hp hs
  rw [ve] at varpos ⊢
  exact (hp.sub (h₁.mul h₂)).div (hs.sub (h₁.pow 2)) varpos.ne'

/-- Pooled OLS sampled by cluster. Each cluster supplies its own mass and
four raw totals. Ratios of expected totals weight clusters by observation
mass, also for unequal cluster sizes. Dependence inside clusters is unrestricted. -/
theorem pooledClusterSlopeStrongLaw {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : ℕ → Ω → C)
    (ind : ∀ i j, i ≠ j → IndepFun (z i) (z j) P)
    (ident : ∀ i, IdentDistrib (z i) (z 0) P P)
    (mass sx sy sxx sxy : C → ℝ)
    (mm : Measurable mass) (mx : Measurable sx) (my : Measurable sy)
    (mxx : Measurable sxx) (mxy : Measurable sxy)
    (im : Integrable (mass ∘ z 0) P) (ix : Integrable (sx ∘ z 0) P)
    (iy : Integrable (sy ∘ z 0) P) (ixx : Integrable (sxx ∘ z 0) P)
    (ixy : Integrable (sxy ∘ z 0) P) :
    let E := fun f : C → ℝ => ∫ ω, f (z 0 ω) ∂P
    let avg := fun (f : C → ℝ) n ω => (∑ i ∈ Finset.range n, f (z i ω))/(n:ℝ)
    let M := fun f => E f / E mass
    let sample := fun f n ω => avg f n ω / avg mass n ω
    0 < E mass → 0 < M sxx-(M sx)^2 →
    ∀ᵐ ω ∂P, Tendsto (fun n => (sample sxy n ω-sample sx n ω*sample sy n ω)/
      (sample sxx n ω-(sample sx n ω)^2)) atTop
      (nhds ((M sxy-M sx*M sy)/(M sxx-(M sx)^2))) := by
  intro E avg M sample hm hv
  have law (f : C → ℝ) (mf : Measurable f) (hi : Integrable (f ∘ z 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => avg f n ω) atTop (nhds (E f)) :=
    strong_law_ae_real _ hi (fun i j h => (ind i j h).comp mf mf) (fun i => (ident i).comp mf)
  filter_upwards [law mass mm im,law sx mx ix,law sy my iy,law sxx mxx ixx,law sxy mxy ixy]
    with ω den x y xx xy
  have xbar := x.div den hm.ne'
  exact ((xy.div den hm.ne').sub (xbar.mul (y.div den hm.ne'))).div
    ((xx.div den hm.ne').sub (xbar.pow 2)) hv.ne'

/-- Balanced-panel specialization, with primitive square-integrability
conditions on each period's regressor and outcome. -/
theorem pooledPanelSlopeStrongLaw {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : ℕ → Ω → T → ℝ × ℝ)
    (ind : ∀ i j, i ≠ j → IndepFun (z i) (z j) P)
    (ident : ∀ i, IdentDistrib (z i) (z 0) P P)
    (hx : ∀ t, MemLp (fun ω => (z 0 ω t).1) 2 P) (hy : ∀ t, MemLp (fun ω => (z 0 ω t).2) 2 P) :
    let row := fun (f : ℝ × ℝ → ℝ) (c : T → ℝ × ℝ) => (∑ t, f (c t))/(Fintype.card T : ℝ)
    let M := fun f => ∫ ω, row f (z 0 ω) ∂P
    let sample := fun f (n : ℕ) ω => (∑ i ∈ Finset.range n, row f (z i ω))/(n:ℝ)
    let xx := fun t : ℝ × ℝ => t.1^2
    let xy := fun t : ℝ × ℝ => t.1*t.2
    0 < M xx-(M Prod.fst)^2 →
    ∀ᵐ ω ∂P, Tendsto (fun n => (sample xy n ω-sample Prod.fst n ω*sample Prod.snd n ω)/
      (sample xx n ω-(sample Prod.fst n ω)^2)) atTop
      (nhds ((M xy-M Prod.fst*M Prod.snd)/(M xx-(M Prod.fst)^2))) := by
  intro row M sample xx xy hv
  have law (f : ℝ × ℝ → ℝ) (mf : Measurable f) (hi : ∀ t, Integrable (fun ω => f (z 0 ω t)) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => sample f n ω) atTop (nhds (M f)) := by
    have mr : Measurable (row f) := by dsimp [row]; fun_prop
    have ir : Integrable (fun ω => row f (z 0 ω)) P :=
      (integrable_finset_sum Finset.univ fun t _ => hi t).div_const _
    exact strong_law_ae_real _ ir (fun i j h => (ind i j h).comp mr mr) (fun i => (ident i).comp mr)
  filter_upwards [law Prod.fst measurable_fst (fun t => (hx t).integrable one_le_two),
    law Prod.snd measurable_snd (fun t => (hy t).integrable one_le_two),
    law xy (by dsimp [xy]; fun_prop) (fun t => (hx t).integrable_mul (hy t)),
    law xx (by dsimp [xx]; fun_prop) (fun t => (hx t).integrable_sq)] with ω x y hxy hxx
  exact (hxy.sub (x.mul y)).div (hxx.sub (x.pow 2)) hv.ne'

/-- As the number of independently sampled units grows, the realized FE
slope tends to E[W β]/E[W]. Periods in a unit may be dependent. The model
requires a zero expected within error score. -/
theorem panelWithinSlopeStrongLaw {Ω C T : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [Fintype T] [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P] (z : ℕ → Ω → C)
    (ind : ∀ i j, i ≠ j → IndepFun (z i) (z j) P)
    (ident : ∀ i, IdentDistrib (z i) (z 0) P P)
    (x u : T → C → ℝ) (α β : C → ℝ)
    (mx : ∀ t, Measurable (x t)) (mu : ∀ t, Measurable (u t)) (mb : Measurable β) :
    let mean := fun c => (∑ t, x t c)/(Fintype.card T : ℝ)
    let d := fun t c => x t c-mean c
    let W := fun c => ∑ t, (d t c)^2
    let err := fun c => ∑ t, d t c*u t c
    let y := fun t c => α c+β c*x t c+u t c
    Integrable (W ∘ z 0) P → Integrable (fun ω => W (z 0 ω)*β (z 0 ω)) P →
    Integrable (err ∘ z 0) P → (∫ ω, err (z 0 ω) ∂P) = 0 → 0 < ∫ ω, W (z 0 ω) ∂P →
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n, ∑ t, d t (z i ω)*y t (z i ω))/
      (∑ i ∈ Finset.range n, W (z i ω))) atTop
      (nhds ((∫ ω, W (z 0 ω)*β (z 0 ω) ∂P)/(∫ ω, W (z 0 ω) ∂P))) := by
  intro mean d W err y iw ib ie zero pos
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have centered (c) : ∑ t, d t c = 0 := by
    simp [d,mean,Finset.sum_sub_distrib,hn,mul_div_assoc']
  have score (c) : ∑ t, d t c*y t c = W c*β c+err c := by
    have term (t) : d t c*y t c = d t c*(α c+β c*mean c)+(d t c)^2*β c+d t c*u t c := by
      dsimp [d,y]; ring
    simp only [term,Finset.sum_add_distrib,← Finset.sum_mul,centered,zero_mul,zero_add,W,err]
  have mw : Measurable W := by dsimp [W,d,mean]; fun_prop
  have me : Measurable err := by dsimp [err,d,mean]; fun_prop
  have law (f : C → ℝ) (mf : Measurable f) (hi : Integrable (f ∘ z 0) P) :=
    strong_law_ae_real (μ := P) (fun i => f ∘ z i) hi
      (fun i j h => (ind i j h).comp mf mf) (fun i => (ident i).comp mf)
  filter_upwards [law W mw iw,law (fun c => W c*β c) (mw.mul mb) ib,law err me ie]
    with ω hw hb he
  have h := (hb.add he).div hw pos.ne'
  simp only [Function.comp_apply,zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [score,Finset.sum_add_distrib, ← add_div]
  exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) _ _

/-- Population counterpart of the finite-stratum effect mixture. The
propensity may have a continuous law. Under conditional mean exchangeability,
τ is the common conditional effect, so weighting by p and 1-p gives ATT and ATU. -/
theorem populationEffectMixture {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p τ : Ω → ℝ) (a b : ℝ)
    (fit : ∀ᵐ ω ∂P, τ ω = a+b*p ω) (ip : Integrable p P)
    (i₂ : Integrable (fun ω => (p ω)^2) P) (i₃ : Integrable (fun ω => (p ω)^3) P) :
    let ρ := ∫ ω, p ω ∂P
    let m₂ := ∫ ω, (p ω)^2 ∂P
    let m₃ := ∫ ω, (p ω)^3 ∂P
    let V₁ := m₃/ρ-(m₂/ρ)^2
    let V₀ := (m₂-m₃)/(1-ρ)-((ρ-m₂)/(1-ρ))^2
    let w := (1-ρ)*V₀/(ρ*V₁+(1-ρ)*V₀)
    ρ ≠ 0 → 1-ρ ≠ 0 → ρ-m₂ ≠ 0 → ρ*V₁+(1-ρ)*V₀ ≠ 0 →
    (∫ ω, p ω*(1-p ω)*τ ω ∂P)/(ρ-m₂) =
      w*((∫ ω, p ω*τ ω ∂P)/ρ)+(1-w)*((∫ ω, (1-p ω)*τ ω ∂P)/(1-ρ)) := by
  intro ρ m₂ m₃ V₁ V₀ w ht hc ho hv
  have avg (z : Ω → ℝ) (iz : Integrable z P) (izp : Integrable (fun ω => z ω*p ω) P)
      (mass first : ℝ) (hm : (∫ ω, z ω ∂P) = mass)
      (hf : (∫ ω, z ω*p ω ∂P) = first) (hn : mass ≠ 0) :
      (∫ ω, z ω*τ ω ∂P)/mass = a+b*(first/mass) := by
    have eqn : (fun ω => z ω*τ ω) =ᵐ[P] fun ω => z ω*a+(z ω*p ω)*b := by
      filter_upwards [fit] with ω h
      rw [h]; ring
    rw [integral_congr_ae eqn,integral_add (iz.mul_const a) (izp.mul_const b)]
    simp only [integral_mul_const,hm,hf]
    field_simp
    ring
  have c (ω) : (1-p ω)*p ω = p ω-(p ω)^2 := by ring
  have o (ω) : p ω*(1-p ω) = p ω-(p ω)^2 := by ring
  have q (ω) : p ω*(1-p ω)*p ω = (p ω)^2-(p ω)^3 := by ring
  have con : Integrable (fun ω => 1-p ω) P := (integrable_const 1).sub ip
  have ov : Integrable (fun ω => p ω-(p ω)^2) P := ip.sub i₂
  rw [avg (fun ω => p ω*(1-p ω)) (by simpa only [o] using ov)
        (by simpa only [q] using i₂.sub i₃) (ρ-m₂) (m₂-m₃)
        (by simp only [o,integral_sub ip i₂,ρ,m₂])
        (by simp only [q,integral_sub i₂ i₃,m₂,m₃]) ho,
      avg p ip (by simpa only [← sq] using i₂) ρ m₂ rfl (by simp [sq,m₂]) ht,
      avg (fun ω => 1-p ω) con (by simpa only [c] using ov) (1-ρ) (ρ-m₂)
        (by simp [integral_sub (integrable_const 1) ip,ρ])
        (by simp only [c,integral_sub ip i₂,ρ,m₂]) hc]
  exact affineEffectMixture ρ m₂ m₃ a b ht hc ho hv

/-- The group projection normal equations eliminate both residuals from
the overlap-weighted outcome contrast even for nonlinear group means. -/
theorem populationProjectionContrast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p m₁ m₀ r₁ r₀ : Ω → ℝ) (a₁ a₀ b₁ b₀ : ℝ)
    (fit₁ : ∀ᵐ ω ∂P, m₁ ω = a₁+b₁*p ω+r₁ ω)
    (fit₀ : ∀ᵐ ω ∂P, m₀ ω = a₀+b₀*p ω+r₀ ω)
    (i₁ : Integrable (fun ω => p ω*r₁ ω) P)
    (i₂ : Integrable (fun ω => p ω*p ω*r₁ ω) P)
    (i₀ : Integrable (fun ω => (1-p ω)*p ω*r₀ ω) P)
    (normal₁ : (∫ ω, p ω*r₁ ω ∂P) = 0)
    (normal₂ : (∫ ω, p ω*p ω*r₁ ω ∂P) = 0)
    (normal₀ : (∫ ω, (1-p ω)*p ω*r₀ ω ∂P) = 0) :
    let weighted := fun ω => p ω*(1-p ω)*((a₁-a₀)+(b₁-b₀)*p ω)
    Integrable weighted P →
    (∫ ω, p ω*(1-p ω)*(m₁ ω-m₀ ω) ∂P) = ∫ ω, weighted ω ∂P := by
  intro weighted iw
  have eqn : (fun ω => p ω*(1-p ω)*(m₁ ω-m₀ ω)) =ᵐ[P] fun ω =>
      weighted ω + ((p ω*r₁ ω-p ω*p ω*r₁ ω)-(1-p ω)*p ω*r₀ ω) := by
    filter_upwards [fit₁,fit₀] with ω h₁ h₀
    rw [h₁,h₀]; dsimp [weighted]; ring
  have idiff : Integrable (fun ω => p ω*r₁ ω-p ω*p ω*r₁ ω) P := i₁.sub i₂
  have ir : Integrable (fun ω => p ω*r₁ ω-p ω*p ω*r₁ ω-(1-p ω)*p ω*r₀ ω) P := idiff.sub i₀
  rw [integral_congr_ae eqn,integral_add iw ir,
    integral_sub idiff i₀,integral_sub i₁ i₂,normal₁,normal₂,normal₀]
  ring

/-- Conditional mean exchangeability identifies both group effect
numerators. Here Δ is the potential-outcome difference and p the conditional
treatment probability for the binary indicator D. -/
theorem populationGroupEffectNumerators {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (D Δ : Ω → ℝ) (iΔ : Integrable Δ P) (iDΔ : Integrable (fun ω => D ω*Δ ω) P)
    (exchange : P[fun ω => D ω*Δ ω|g] =ᵐ[P] fun ω => P[D|g] ω*P[Δ|g] ω) :
    (∫ ω, D ω*Δ ω ∂P) = (∫ ω, P[D|g] ω*P[Δ|g] ω ∂P) ∧
    (∫ ω, (1-D ω)*Δ ω ∂P) = ∫ ω, (1-P[D|g] ω)*P[Δ|g] ω ∂P := by
  have it : Integrable (fun ω => P[D|g] ω*P[Δ|g] ω) P := integrable_condExp.congr exchange
  have eqn := (integral_condExp hg (f := fun ω => D ω*Δ ω) (μ := P)).symm.trans
    (integral_congr_ae exchange)
  refine ⟨eqn,?_⟩
  simp only [sub_mul,one_mul,integral_sub iΔ iDΔ,integral_sub integrable_condExp it,
    integral_condExp hg,eqn]

/-- The population saturated-regression numerator is the overlap-weighted
difference of the treated and untreated conditional outcome means. -/
theorem populationOverlapScore {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    (D Y m₁ m₀y : Ω → ℝ) (iy : Integrable Y P)
    (idy : Integrable (fun ω => D ω*Y ω) P) :
    let p := P[D|g]
    Integrable (fun ω => p ω*Y ω) P →
    P[fun ω => D ω*Y ω|g] =ᵐ[P] (fun ω => p ω*m₁ ω) →
    P[Y|g] =ᵐ[P] (fun ω => p ω*m₁ ω+(1-p ω)*m₀y ω) →
    (∫ ω, (D ω-p ω)*Y ω ∂P) = ∫ ω, p ω*(1-p ω)*(m₁ ω-m₀y ω) ∂P := by
  intro p ipy treated mixed
  have pull := condExp_mul_of_stronglyMeasurable_left (m := g)
    (f := p) (g := Y) stronglyMeasurable_condExp ipy iy
  have split := condExp_sub (m := g) idy ipy
  have eqn : P[fun ω => D ω*Y ω-p ω*Y ω|g] =ᵐ[P] fun ω => p ω*(1-p ω)*(m₁ ω-m₀y ω) := by
    filter_upwards [split,treated,pull,mixed] with ω hs ht hp hm
    change P[fun ω => D ω*Y ω-p ω*Y ω|g] ω = _ at hs
    change P[fun ω => p ω*Y ω|g] ω = p ω*P[Y|g] ω at hp
    simp only [Pi.sub_apply,ht,hp,hm] at hs
    rw [hs]; ring
  simp_rw [sub_mul (D _) (p _) (Y _)]
  exact (integral_condExp hg (f := fun ω => D ω*Y ω-p ω*Y ω) (μ := P)).symm.trans
    (integral_congr_ae eqn)

end EconometricsGuide.Weights

namespace EconometricsGuide.Weights
/-- Chapter 13. Equality with the sample average effect is equivalent to
zero centered cross product. Individual weights may be negative. -/
theorem weightedEffectEqualsAverage {I : Type*} [Fintype I] [Nonempty I]
    (w b : I → ℝ) (hw : ∑ i, w i ≠ 0) :
    let avg := fun f : I → ℝ => (∑ i, f i)/(Fintype.card I : ℝ)
    (∑ i, w i*b i)/(∑ i, w i) = avg b ↔
      (∑ i, (w i-avg w)*(b i-avg b)) = 0 := by
  intro avg
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have center : ∑ i, (b i-avg b) = 0 := by
    simp [avg, sum_sub_distrib, nsmul_eq_mul, hn]
    field_simp
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum, center, mul_zero, sub_zero]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, sub_eq_zero, div_eq_iff hw, mul_comm (avg b)]
end EconometricsGuide.Weights

namespace EconometricsGuide.Weights
open MeasureTheory
/-- Chapter 13, population ATE decomposition. The treated and untreated
means partition the population even when treatment is selected on gains. -/
theorem ateFromGroupMeans {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) (meas : MeasurableSet A)
    (gain : Ω → ℝ) (hi : Integrable gain P)
    (treated : P.real A ≠ 0) (untreated : P.real Aᶜ ≠ 0) :
    let att := (∫ ω in A, gain ω ∂P)/P.real A
    let atu := (∫ ω in Aᶜ, gain ω ∂P)/P.real Aᶜ
    (∫ ω, gain ω ∂P) = P.real A*att+(1-P.real A)*atu := by
  intro att atu
  have mass : P.real Aᶜ = 1-P.real A := by simp [measureReal_compl meas]
  rw [← mass]
  dsimp only [att,atu]
  field_simp [treated,untreated]
  have split := integral_add_compl meas hi
  linarith
end EconometricsGuide.Weights
