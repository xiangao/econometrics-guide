import Mathlib.Probability.StrongLaw
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.CentralLimitTheorem
open scoped Classical Topology
open Finset
namespace EconometricsGuide.Survival

/-- With bounded failure marks, the reciprocal-risk remainder is controlled by
the average squared risk error. Risk lower bounds are needed only at failures. -/
theorem hazardAverageRiskRemainder (n : ℕ) (mark p q : Fin n → ℝ)
    (c : ℝ) (hc : 0 < c) (hm : ∀ i, mark i ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i, mark i ≠ 0 → c ≤ p i) (hq : ∀ i, mark i ≠ 0 → c ≤ q i) :
    let R := (∑ i, (mark i / p i - mark i / q i + mark i*(p i-q i)/(q i)^2))/(n:ℝ)
    0 ≤ R ∧ R ≤ ((∑ i, (p i-q i)^2)/(n:ℝ))/c^3 := by
  intro R
  let d := fun i => mark i / p i - mark i / q i + mark i*(p i-q i)/(q i)^2
  have bounds i : 0 ≤ d i ∧ d i ≤ (p i-q i)^2/c^3 := by
    by_cases hz : mark i = 0
    · simp only [d,hz,zero_div,sub_zero,zero_mul,add_zero]
      exact ⟨le_rfl, by positivity⟩
    have pi := hc.trans_le (hp i hz)
    have qi := hc.trans_le (hq i hz)
    have eq : d i = mark i*((p i-q i)^2/(p i*(q i)^2)) := by
      dsimp [d]
      field_simp [pi.ne',qi.ne']
      ring
    rw [eq]
    constructor
    · exact mul_nonneg (hm i).1 (by positivity)
    · apply (mul_le_of_le_one_left (by positivity) (hm i).2).trans
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      rw [pow_succ, mul_comm (c^2)]
      exact mul_le_mul (hp i hz) (pow_le_pow_left₀ hc.le (hq i hz) 2) (sq_nonneg _) pi.le
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (bounds i).1) (Nat.cast_nonneg _)
  · calc
      R ≤ (∑ i, (p i-q i)^2/c^3)/(n:ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => (bounds i).2) (Nat.cast_nonneg _)
      _ = _ := by rw [← sum_div]; ring

/-- Linearizing the empirical risk denominator in Nelson–Aalen gives a
nonnegative remainder bounded by the squared uniform risk error / c³. -/
theorem hazardRiskLinearization {I : Type*} (s : Finset I) (w p q : I → ℝ)
    (c δ : ℝ) (hc : 0 < c) (hw : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i ≤ 1) (hp : ∀ i ∈ s, c ≤ p i) (hq : ∀ i ∈ s, c ≤ q i)
    (err : ∀ i ∈ s, |p i-q i| ≤ δ) :
    let R := (∑ i ∈ s, w i/p i) - (∑ i ∈ s, w i/q i) +
      ∑ i ∈ s, w i*(p i-q i)/(q i)^2
    0 ≤ R ∧ R ≤ δ^2/c^3 := by
  intro R
  have expansion : R = ∑ i ∈ s, w i*((p i-q i)^2/(p i*(q i)^2)) := by
    dsimp [R]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have pp := (hc.trans_le (hp i hi)).ne'
    have qq := (hc.trans_le (hq i hi)).ne'
    field_simp [pp,qq]
    ring
  rw [expansion]
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hw i hi)
      (div_nonneg (sq_nonneg _) (mul_nonneg (hc.trans_le (hp i hi)).le (sq_nonneg _)))
  calc
    _ ≤ ∑ i ∈ s, w i*(δ^2/c^3) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      apply div_le_div₀ (sq_nonneg _)
      · simpa using pow_le_pow_left₀ (abs_nonneg _) (err i hi) 2
      · positivity
      · rw [pow_succ, mul_comm (c^2)]
        exact mul_le_mul (hp i hi) (pow_le_pow_left₀ hc.le (hq i hi) 2)
          (sq_nonneg _) (hc.trans_le (hp i hi)).le
    _ = (∑ i ∈ s, w i)*(δ^2/c^3) := (sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (by positivity) mass

end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- The first-order hazard correction uses all ordered subject pairs,
including the diagonal. Subtracting a one-subject projection leaves the
centered pair average. For the population projection, the latter is the
second-order term in the von Mises expansion. -/
theorem hazardPairProjection (n : ℕ) (hn : 0 < n)
    (failure q a : Fin n → ℝ) (risk : Fin n → Fin n → ℝ) :
    let p := fun i => (∑ j, risk i j)/(n:ℝ)
    let kernel := fun i j => failure i * (risk i j - q i)/(q i)^2
    (∑ i, failure i * (p i-q i)/(q i)^2)/(n:ℝ) =
      (∑ j, a j)/(n:ℝ) + (∑ i, ∑ j, (kernel i j - a j))/(n:ℝ)^2 := by
  intro p kernel
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have row i : failure i * (p i-q i)/(q i)^2 = (∑ j, kernel i j)/(n:ℝ) := by
    simp only [kernel,p, ← sum_div, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    by_cases h : q i = 0
    · simp [h]
    · field_simp [nn,h] <;> ring_nf <;> simp
  simp_rw [row]
  simp only [← sum_div, sum_sub_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [nn]
  ring

end EconometricsGuide.Survival
open MeasureTheory
namespace EconometricsGuide.Survival

/-- Population projection of the hazard denominator correction. Here B(x)
is the failure mark divided by squared population risk and Y(x,y) records
whether subject y is at risk at subject x's exit. -/
theorem hazardKernelDegeneracy {T : Type*} [MeasurableSpace T]
    (P : Measure T) [IsProbabilityMeasure P] (B : T → ℝ) (Y : T → T → ℝ)
    (hY : ∀ x, Integrable (Y x) P) :
    let q := fun x => ∫ y, Y x y ∂P
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    Integrable (Function.uncurry H) (P.prod P) →
    (∫ y, a y ∂P) = 0 ∧
      (∀ᵐ x ∂P, (∫ y, H x y - a y ∂P) = 0) ∧
      (∀ᵐ y ∂P, (∫ x, H x y - a y ∂P) = 0) := by
  intro q H a hH
  have row x : (∫ y, H x y ∂P) = 0 := by
    dsimp only [H]
    rw [integral_const_mul, integral_sub (hY x) (integrable_const _)]
    simp [q]
  have centered : (∫ y, a y ∂P) = 0 := by
    change (∫ y, ∫ x, H x y ∂P ∂P) = 0
    rw [← integral_integral_swap hH]
    simp only [row, integral_zero]
  refine ⟨centered, ?_, ?_⟩
  · filter_upwards [hH.prod_right_ae] with x hx
    rw [integral_sub (f := H x) (g := a) hx hH.integral_prod_right, row, centered, sub_zero]
  · filter_upwards [hH.prod_left_ae] with y hy
    rw [integral_sub (f := fun x => H x y) (g := fun _ => a y) hy (integrable_const _)]
    simp [a]

end EconometricsGuide.Survival
open MeasureTheory Finset
namespace EconometricsGuide.Survival

/-- If unequal unordered pairs have zero cross moment, each ordered pair
has at most two nonzero contributions to the second moment of the sum.
Use zero on the diagonal when applying this to the off-diagonal kernel. -/
theorem pairAverageSecondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (hn : 0 < n) (H : Fin n × Fin n → Ω → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (lp : ∀ a, MemLp (H a) 2 P)
    (bound : ∀ a b, (∫ ω, H a ω * H b ω ∂P) ≤ C)
    (orth : ∀ a b, b ≠ a → b ≠ a.swap → (∫ ω, H a ω * H b ω ∂P) = 0) :
    (∫ ω, ((∑ a, H a ω)/(n:ℝ)^2)^2 ∂P) ≤ 2*C/(n:ℝ)^2 := by
  classical
  let M := fun a b => ∫ ω, H a ω * H b ω ∂P
  have row a : (∑ b, M a b) ≤ 2*C := by
    calc
      _ ≤ ∑ b, ((if b=a then C else 0)+(if b=a.swap then C else 0)) := by
        apply sum_le_sum
        intro b _
        have hb := bound a b
        change M a b ≤ _
        change M a b ≤ C at hb
        by_cases h : b=a
        · rw [if_pos h]
          split_ifs <;> linarith
        · rw [if_neg h,zero_add]
          by_cases k : b=a.swap
          · rwa [if_pos k]
          · rw [if_neg k]; exact (orth a b h k).le
      _ = _ := by simp [sum_add_distrib]; ring
  have expand ω : (∑ a, H a ω)^2 = ∑ a, ∑ b, H a ω*H b ω := by
    rw [pow_two,sum_mul]; simp_rw [mul_sum]
  simp only [div_pow,expand,integral_div]
  rw [integral_finsetSum (f := fun a ω => ∑ b, H a ω * H b ω) _ (fun a _ =>
    integrable_finsetSum _ fun b _ => (lp a).integrable_mul (lp b)),
    ]
  have inner a := integral_finsetSum (μ := P) (f := fun b ω => H a ω * H b ω) univ (fun b _ => (lp a).integrable_mul (lp b))
  simp_rw [inner]
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ _a : Fin n × Fin n, 2*C := sum_le_sum fun a _ => row a
    _ = _ := by simp <;> field_simp <;> ring

/-- With a bounded diagonal kernel, same-subject pairs contribute at most
C/n to the full ordered-pair average. -/
theorem pairDiagonalBound (n : ℕ) (hn : 0 < n) (D : Fin n → ℝ) (C : ℝ)
    (bound : ∀ i, |D i| ≤ C) : |(∑ i, D i)/(n:ℝ)^2| ≤ C/n := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), div_le_iff₀ (sq_pos_of_pos nn)]
  calc
    _ ≤ ∑ i, |D i| := abs_sum_le_sum_abs .. 
    _ ≤ ∑ _i : Fin n, C := sum_le_sum fun i _ => bound i
    _ = _ := by simp <;> field_simp <;> ring

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Survival

/-- Two pair terms with one common subject are orthogonal when one
kernel averages to zero over its unshared subject. Reversing either
kernel covers shared indices in different argument positions. -/
theorem sharedSubjectPairMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (i j k : ℕ) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (H G : T × T → ℝ) (mh : Measurable H) (mg : Measurable G)
    (center : ∀ᵐ x ∂P.map (X i), (∫ y, H (x,y) ∂P.map (X j)) = 0)
    (hi : Integrable (fun z : T × (T × T) => H (z.1,z.2.1)*G (z.1,z.2.2))
      ((P.map (X i)).prod ((P.map (X j)).prod (P.map (X k))))) :
    (∫ ω, H (X i ω,X j ω)*G (X i ω,X k ω) ∂P) = 0 := by
  let Y := fun ω => (X j ω, X k ω)
  have my : Measurable Y := (mx j).prodMk (mx k)
  have pair := (indepFun_iff_map_prod_eq_prod_map_map (mx j).aemeasurable
    (mx k).aemeasurable).1 (ind.indepFun jk)
  have triple := (indepFun_iff_map_prod_eq_prod_map_map (mx i).aemeasurable
    my.aemeasurable).1 (ind.indepFun_prodMk mx j k i ji ki).symm
  let f := fun z : T × (T × T) => H (z.1,z.2.1)*G (z.1,z.2.2)
  have mf : Measurable f := by dsimp [f]; fun_prop
  change (∫ ω, f (X i ω,Y ω) ∂P) = 0
  rw [← integral_map ((mx i).prodMk my).aemeasurable mf.aestronglyMeasurable, triple]
  change (∫ z, f z ∂(P.map (X i)).prod (P.map (fun ω => (X j ω,X k ω)))) = 0
  rw [pair, integral_prod f hi]
  apply integral_eq_zero_of_ae
  filter_upwards [center] with x hx
  change (∫ z, H (x,z.1)*G (x,z.2) ∂(P.map (X j)).prod (P.map (X k))) = 0
  rw [integral_prod_mul (fun y => H (x,y)) (fun y => G (x,y)), hx, zero_mul]

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Survival

/-- When two ordered subject pairs share no index, centering one kernel
over its second argument suffices for the cross moment to vanish. -/
theorem disjointSubjectPairMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (i j k l : ℕ) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (H G : T × T → ℝ) (mh : Measurable H) (mg : Measurable G)
    (hi : Integrable H ((P.map (X i)).prod (P.map (X j))))
    (center : ∀ᵐ x ∂P.map (X i), (∫ y, H (x,y) ∂P.map (X j)) = 0) :
    (∫ ω, H (X i ω,X j ω)*G (X k ω,X l ω) ∂P) = 0 := by
  have pair := (indepFun_iff_map_prod_eq_prod_map_map (mx i).aemeasurable
    (mx j).aemeasurable).1 (ind.indepFun ij)
  have zero : (∫ ω, H (X i ω,X j ω) ∂P) = 0 := by
    rw [← integral_map ((mx i).prodMk (mx j)).aemeasurable mh.aestronglyMeasurable,
      pair,integral_prod H hi]
    exact integral_eq_zero_of_ae center
  have h := (ind.indepFun_prodMk_prodMk mx i j k l ik il jk jl).comp mh mg
  have split := h.integral_mul_eq_mul_integral ((mh.comp ((mx i).prodMk (mx j))).aestronglyMeasurable)
    ((mg.comp ((mx k).prodMk (mx l))).aestronglyMeasurable)
  simpa [Function.comp_def, zero] using split

end EconometricsGuide.Survival
open MeasureTheory Set
open scoped Classical
namespace EconometricsGuide.Survival

/-- For observed failures on the study horizon the centered hazard kernel
is bounded, including on the diagonal, and has zero projections in both
arguments under the subject law. -/
theorem observedHazardKernel {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (time : T → ℝ) (mt : Measurable time)
    (A : Set T) (ma : MeasurableSet A) (c : ℝ) (hc : 0 < c) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂P
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    (∀ x ∈ A, c ≤ q x) →
    (∀ x y, |H x y - a y| ≤ 2/c^2) ∧ (∫ y, a y ∂P) = 0 ∧
      (∀ᵐ x ∂P, (∫ y, H x y - a y ∂P) = 0) ∧
      (∀ᵐ y ∂P, (∫ x, H x y - a y ∂P) = 0) := by
  intro Y q B H a floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have iy x : Integrable (Y x) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono' ((my.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards with y
    simp [Y]; split_ifs <;> norm_num
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have qb x : 0 ≤ q x ∧ q x ≤ 1 := by
    constructor
    · apply integral_nonneg; intro y; simp only [Y]; split_ifs <;> norm_num
    · simpa using integral_mono (iy x) (integrable_const (μ := P) (1:ℝ))
        (fun y => show Y x y ≤ 1 by simp only [Y]; split_ifs <;> norm_num)
  have cap x y : |H x y| ≤ 1/c^2 := by
    change |B x * (Y x y - q x)| ≤ _
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) _).trans
    · by_cases hx : x ∈ A
      · simp only [B,indicator_of_mem hx,abs_of_nonneg (by positivity : 0 ≤ 1/(q x)^2)]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (floor x hx) 2)
      · simp [B,hx,sq_nonneg]
    · apply abs_le.mpr
      have := qb x
      dsimp only [Y]; split_ifs <;> constructor <;> linarith [this.1,this.2]
  have ih : Integrable (Function.uncurry H) (P.prod P) := by
    apply (integrable_const (μ := P.prod P) (1/c^2)).mono' mh.aestronglyMeasurable
    exact .of_forall fun z => cap z.1 z.2
  refine ⟨?_, hazardKernelDegeneracy P B Y iy ih⟩
  intro x y
  have bound := norm_integral_le_of_norm_le_const (μ := P) (C := 1/c^2) (f := fun x => H x y)
    (.of_forall fun x => cap x y)
  calc
    _ ≤ |H x y| + |a y| := abs_sub _ _
    _ ≤ 1/c^2 + 1/c^2 := add_le_add (cap x y) (by simpa [a, Real.norm_eq_abs] using bound)
    _ = _ := by ring

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Survival

/-- All overlap patterns for two distinct unordered off-diagonal subject
pairs. No symmetry of the kernel is required. -/
theorem distinctPairMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (B : ℝ) (bound : ∀ z, |H z| ≤ B)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0)
    (col : ∀ᵐ x ∂μ, (∫ y, H (y,x) ∂μ) = 0)
    (i j k l : ℕ) (ij : i ≠ j) (kl : k ≠ l)
    (distinct : (i,j) ≠ (k,l)) (rev : (i,j) ≠ (l,k)) :
    (∫ ω, H (X i ω,X j ω)*H (X k ω,X l ω) ∂P) = 0 := by
  let S := H ∘ Prod.swap
  have ms : Measurable S := mh.comp measurable_swap
  have bs (z : T × T) : |S z| ≤ B := bound z.swap
  have shared (a b d : ℕ) (ba : b ≠ a) (da : d ≠ a) (bd : b ≠ d)
      (U V : T × T → ℝ) (mu : Measurable U) (mv : Measurable V)
      (bu : ∀ z, |U z| ≤ B) (bv : ∀ z, |V z| ≤ B)
      (zero : ∀ᵐ x ∂μ, (∫ y, U (x,y) ∂μ) = 0) :=
    sharedSubjectPairMoment P X mx ind a b d ba da bd U V mu mv (by simpa [law] using zero)
      (by simp only [law]
          apply (integrable_const (μ := μ.prod (μ.prod μ)) (B*B)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
          exact .of_forall fun z => by
            change |U (z.1,z.2.1)*V (z.1,z.2.2)| ≤ B*B
            rw [abs_mul]
            exact mul_le_mul (bu _) (bv _) (abs_nonneg _) ((abs_nonneg _).trans (bu (z.1,z.2.1))))
  by_cases ik : i=k
  · subst k
    exact shared i j l ij.symm kl.symm (by rintro rfl; exact distinct rfl) H H mh mh bound bound row
  by_cases il : i=l
  · subst l
    exact shared i j k ij.symm kl (by rintro rfl; exact rev rfl) H S mh ms bound bs row
  by_cases jk : j=k
  · subst k
    exact shared j i l ij kl.symm il S H ms mh bs bound col
  by_cases jl : j=l
  · subst l
    exact shared j i k ij kl ik S S ms ms bs bs col
  apply disjointSubjectPairMoment P X mx ind i j k l ij ik il jk jl H H mh mh
  · simp only [law]
    exact (integrable_const (μ := μ.prod μ) B).mono' mh.aestronglyMeasurable (.of_forall bound)
  · simpa [law] using row

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.Survival

/-- Finite-sample second moment of the off-diagonal remainder under iid
sampling. Both argumentwise centering conditions are under the subject law. -/
theorem iidPairRemainderBound {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (B : ℝ) (hb : 0 ≤ B) (cap : ∀ z, |H z| ≤ B)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (col : ∀ᵐ y ∂μ, (∫ x, H (x,y) ∂μ) = 0)
    (n : ℕ) (hn : 0 < n) :
    let F := fun (a : Fin n × Fin n) ω => if a.1 = a.2 then 0 else H (X a.1 ω,X a.2 ω)
    (∫ ω, ((∑ a, F a ω)/(n:ℝ)^2)^2 ∂P) ≤ 2*B^2/(n:ℝ)^2 := by
  intro F
  have bound a ω : |F a ω| ≤ B := by dsimp [F]; split_ifs <;> simp_all
  have lp a : MemLp (F a) 2 P := by
    apply MemLp.of_bound _ B (.of_forall (bound a))
    dsimp [F]; split_ifs <;> exact Measurable.aestronglyMeasurable (by fun_prop)
  apply pairAverageSecondMoment P n hn F (B^2) (sq_nonneg _) lp
  · intro a b
    calc
      _ ≤ ∫ _ : Ω, B^2 ∂P := by
        apply integral_mono ((lp a).integrable_mul (lp b)) (integrable_const _)
        intro ω
        change F a ω * F b ω ≤ B^2
        exact (le_abs_self _).trans (by rw [abs_mul,pow_two]; exact mul_le_mul (bound a ω) (bound b ω) (abs_nonneg _) hb)
      _ = _ := by simp
  · rintro ⟨i,j⟩ ⟨k,l⟩ h1 h2
    by_cases ij : i=j
    · simp [F,ij]
    by_cases kl : k=l
    · simp [F,kl]
    simp only [F, if_neg ij, if_neg kl]
    apply distinctPairMoment P X mx ind μ law H mh B cap row col
    · exact fun h => ij (Fin.ext h)
    · exact fun h => kl (Fin.ext h)
    · intro h
      apply h1
      exact Prod.ext (Fin.ext (congrArg Prod.fst h).symm) (Fin.ext (congrArg Prod.snd h).symm)
    · intro h
      apply h2
      exact Prod.ext (Fin.ext (congrArg Prod.snd h).symm) (Fin.ext (congrArg Prod.fst h).symm)

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical
namespace EconometricsGuide.Survival

/-- Second moment of the off-diagonal Nelson–Aalen projection remainder,
with the failure mark and the at-risk comparison taken from observed data. -/
theorem observedHazardPairRate {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂μ
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂μ
    let F := fun (ij : Fin n × Fin n) ω => if ij.1 = ij.2 then 0 else
      H (X ij.1 ω) (X ij.2 ω) - a (X ij.2 ω)
    (∀ x ∈ A, c ≤ q x) →
    (∫ ω, ((∑ ij, F ij ω)/(n:ℝ)^2)^2 ∂P) ≤ 8/(c^4*(n:ℝ)^2) := by
  intro Y q B H a F floor
  have h := observedHazardKernel μ time mt A ma c hc floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have mproj : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  apply (iidPairRemainderBound P X mx ind μ law (fun z => H z.1 z.2 - a z.2)
    (mh.sub (mproj.comp measurable_snd)) (2/c^2) (by positivity) (fun z => h.1 z.1 z.2)
    h.2.2.1 h.2.2.2 n hn).trans
  exact le_of_eq (by ring)

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.Survival

/-- At a given subject's exit time, the risk errors from the other subjects
are uncorrelated after averaging over that subject. Normalization is by the
full sample size, even though the subject's own term is omitted. -/
theorem leaveOneRiskSecondMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (cap : ∀ z, |H z| ≤ 1)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (n : ℕ) (hn : 0 < n) (i : Fin n) :
    let Z := fun (j : Fin n) ω => if j=i then 0 else H (X i ω,X j ω)
    (∫ ω, ((∑ j, Z j ω)/(n:ℝ))^2 ∂P) ≤ 1/n := by
  intro Z
  have bound j ω : |Z j ω| ≤ 1 := by dsimp [Z]; split_ifs <;> simp_all
  have lp j : MemLp (Z j) 2 P := by
    apply MemLp.of_bound _ 1 (.of_forall (bound j))
    dsimp [Z]; split_ifs <;> exact Measurable.aestronglyMeasurable (by fun_prop)
  have cross j k : (∫ ω, Z j ω*Z k ω ∂P) ≤ if j=k then 1 else 0 := by
    by_cases eq : j=k
    · subst k
      simp only [if_pos rfl]
      apply (integral_mono ((lp j).integrable_mul (lp j)) (integrable_const (μ := P) (1:ℝ)) _).trans_eq (by simp)
      intro ω
      change Z j ω*Z j ω ≤ 1
      simpa [← sq_abs, sq] using mul_le_mul (bound j ω) (bound j ω) (abs_nonneg _) zero_le_one
    rw [if_neg eq]
    by_cases ji : j=i
    · simp [Z,ji]
    by_cases ki : k=i
    · simp [Z,ki]
    simp only [Z,if_neg ji,if_neg ki]
    apply le_of_eq
    apply sharedSubjectPairMoment P X mx ind i j k (fun h => ji (Fin.ext h))
      (fun h => ki (Fin.ext h)) (fun h => eq (Fin.ext h)) H H mh mh
    · simpa [law] using row
    · simp only [law]
      apply (integrable_const (μ := μ.prod (μ.prod μ)) (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      exact .of_forall fun z => by
        change |H (z.1,z.2.1)*H (z.1,z.2.2)| ≤ 1
        rw [abs_mul]; exact mul_le_one₀ (cap _) (abs_nonneg _) (cap _)
  have expand ω : (∑ j, Z j ω)^2 = ∑ j, ∑ k, Z j ω*Z k ω := by
    rw [pow_two,sum_mul]; simp_rw [mul_sum]
  simp only [div_pow,expand,integral_div]
  rw [integral_finsetSum (f := fun j ω => ∑ k, Z j ω*Z k ω) _ (fun j _ =>
    integrable_finsetSum _ fun k _ => (lp j).integrable_mul (lp k))]
  have inner j := integral_finsetSum (μ := P) (f := fun k ω => Z j ω*Z k ω) univ
    (fun k _ => (lp j).integrable_mul (lp k))
  simp_rw [inner]
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (sq_pos_of_pos pos)).2
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, (if j=k then (1:ℝ) else 0) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => cross j k
    _ = _ := by simp <;> field_simp <;> ring

end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.Survival

/-- Restoring the subject's own contribution in the empirical risk row
retains the inverse-sample-size mean-square rate. -/
theorem fullRiskSecondMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (cap : ∀ z, |H z| ≤ 1)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (∫ ω, ((∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ))^2 ∂P) ≤ 2/n + 2/(n:ℝ)^2 := by
  let Z := fun (j : Fin n) ω => if j=i then 0 else H (X i ω,X j ω)
  let S := fun ω => (∑ j, Z j ω)/(n:ℝ)
  have lp j : MemLp (Z j) 2 P := by
    have bound ω : |Z j ω| ≤ 1 := by dsimp [Z]; split_ifs <;> simp_all
    apply MemLp.of_bound _ 1 (.of_forall bound)
    dsimp [Z]; split_ifs <;> exact Measurable.aestronglyMeasurable (by fun_prop)
  have ls : MemLp S 2 P := by
    simpa [S,div_eq_mul_inv,mul_comm] using (memLp_finsetSum univ fun j _ => lp j).const_mul (n:ℝ)⁻¹
  have hs := (memLp_two_iff_integrable_sq ls.aestronglyMeasurable).1 ls
  have total (ω : Ω) : (∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ) =
      S ω + H (X i ω,X i ω)/(n:ℝ) := by
    have split (j : Fin n) : H (X i ω,X j ω) = Z j ω + (if j=i then H (X i ω,X i ω) else 0) := by
      by_cases h : j=i <;> simp [Z,h]
    rw [sum_congr rfl (fun j _ => split j)]
    simp [S,sum_add_distrib,add_div]
  have ld : MemLp (fun ω => H (X i ω,X i ω)/(n:ℝ)) 2 P := by
    have h : MemLp (fun ω => H (X i ω,X i ω)) 2 P :=
      MemLp.of_bound (mh.comp ((mx _).prodMk (mx _))).aestronglyMeasurable 1 (.of_forall fun _ => cap _)
    simpa [div_eq_mul_inv,mul_comm] using h.const_mul (n:ℝ)⁻¹
  simp_rw [total]
  calc
    _ ≤ ∫ ω, 2*(S ω)^2 + 2/(n:ℝ)^2 ∂P := by
      apply integral_mono ((memLp_two_iff_integrable_sq (ls.add ld).aestronglyMeasurable).1 (ls.add ld))
        ((hs.const_mul 2).add (integrable_const _))
      intro ω
      change (S ω + H (X i ω,X i ω)/(n:ℝ))^2 ≤ _
      have bd : (H (X i ω,X i ω)/(n:ℝ))^2 ≤ 1/(n:ℝ)^2 := by
        rw [div_pow]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        simpa using pow_le_pow_left₀ (abs_nonneg _) (cap (X i ω,X i ω)) 2
      change (S ω + H (X i ω,X i ω)/(n:ℝ))^2 ≤ 2*(S ω)^2 + 2/(n:ℝ)^2
      have alg (s d : ℝ) : (s+d)^2 ≤ 2*s^2+2*d^2 := by nlinarith [sq_nonneg (s-d)]
      exact (alg _ _).trans (add_le_add_right (by simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 2)) _)
    _ ≤ _ := by
      rw [integral_add (f := fun ω => 2*(S ω)^2) (hs.const_mul 2) (integrable_const _),integral_const_mul]
      simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      have h : (∫ ω, (S ω)^2 ∂P) ≤ 1/n := leaveOneRiskSecondMoment P X mx ind μ law H mh cap row n hn i
      exact add_le_add_left (by simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) _
/-- Expected average squared error over all sampled risk-set rows. -/
theorem averageRiskSecondMoment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (H : T × T → ℝ) (mh : Measurable H) (cap : ∀ z, |H z| ≤ 1)
    (row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0) (n : ℕ) (hn : 0 < n) :
    (∫ ω, (∑ i : Fin n, ((∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ))^2)/(n:ℝ) ∂P)
      ≤ 2/n + 2/(n:ℝ)^2 := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have integ (i : Fin n) : Integrable
      (fun ω => ((∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ))^2) P := by
    have term (j : Fin n) : MemLp (fun ω => H (X i ω,X j ω)) 2 P :=
      MemLp.of_bound (mh.comp ((mx _).prodMk (mx _))).aestronglyMeasurable 1
        (.of_forall fun _ => cap _)
    have lp := (memLp_finsetSum univ fun j _ => term j).const_mul (n:ℝ)⁻¹
    simpa [div_eq_mul_inv,mul_comm] using
      (memLp_two_iff_integrable_sq lp.aestronglyMeasurable).1 lp
  rw [integral_div, integral_finsetSum _ (fun i _ => integ i), div_le_iff₀ pos]
  calc
    _ ≤ ∑ _i : Fin n, (2/(n:ℝ) + 2/(n:ℝ)^2) :=
      sum_le_sum fun i _ => fullRiskSecondMoment P X mx ind μ law H mh cap row n hn i
    _ = _ := by simp [mul_comm, mul_add]

/-- Mean square error of the empirical risk fraction evaluated at the sample's
own follow-up times, including each subject in their own risk set. -/
theorem observedRiskMeanSquare {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (time : T → ℝ) (mt : Measurable time) (n : ℕ) (hn : 0 < n) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂μ
    let p := fun (i : Fin n) ω => (∑ j : Fin n, Y (X i ω) (X j ω))/(n:ℝ)
    (∫ ω, (∑ i : Fin n, (p i ω - q (X i ω))^2)/(n:ℝ) ∂P) ≤ 2/n + 2/(n:ℝ)^2 := by
  intro Y q p
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have iy x : Integrable (Y x) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' ((my.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards with y
    simp [Y]; split_ifs <;> norm_num
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have qb x : 0 ≤ q x ∧ q x ≤ 1 := by
    constructor
    · apply integral_nonneg; intro y; simp only [Y]; split_ifs <;> norm_num
    · simpa using integral_mono (iy x) (integrable_const (μ := μ) (1:ℝ))
        (fun y => show Y x y ≤ 1 by simp only [Y]; split_ifs <;> norm_num)
  let H := fun z : T × T => Y z.1 z.2 - q z.1
  have mh : Measurable H := my.sub (mq.comp measurable_fst)
  have cap z : |H z| ≤ 1 := by
    obtain ⟨lo,hi⟩ := qb z.1
    apply abs_le.mpr
    dsimp [H,Y]; split_ifs <;> constructor <;> linarith
  have row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0 := by
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [H]
    rw [integral_sub (iy x) (integrable_const _)]
    simp [q]
  have center (i : Fin n) ω :
      (∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ) = p i ω - q (X i ω) := by
    simp [H,p,sum_sub_distrib,sub_div, Nat.ne_of_gt hn]
  simpa only [center] using averageRiskSecondMoment P X mx ind μ law H mh cap row n hn

/-- Markov bound for the root-n reciprocal-risk remainder on the event that
both denominators exceed the risk floor at every marked failure. -/
theorem hazardRemainderTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (p q m : Fin n → Ω → ℝ)
    (hm : ∀ i ω, m i ω ∈ Set.Icc (0:ℝ) 1) (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    let G := {ω | ∀ i, m i ω ≠ 0 → c ≤ p i ω ∧ c ≤ q i ω}
    let D := fun ω => (∑ i, (p i ω-q i ω)^2)/(n:ℝ)
    let R := fun ω => (∑ i, (m i ω/p i ω - m i ω/q i ω +
      m i ω*(p i ω-q i ω)/(q i ω)^2))/(n:ℝ)
    Integrable D P → (∫ ω, D ω ∂P) ≤ 2/n + 2/(n:ℝ)^2 →
    P.real (G ∩ {ω | ε ≤ Real.sqrt n * |R ω|}) ≤
      (2/n + 2/(n:ℝ)^2)/(ε*c^3/Real.sqrt n) := by
  intro G D R integ rate
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have threshold : 0 < ε*c^3/Real.sqrt n := by positivity
  have sub : G ∩ {ω | ε ≤ Real.sqrt n * |R ω|} ⊆ {ω | ε*c^3/Real.sqrt n ≤ D ω} := by
    rintro ω ⟨good,large⟩
    obtain ⟨lo,hi⟩ := hazardAverageRiskRemainder n (fun i => m i ω) (fun i => p i ω)
      (fun i => q i ω) c hc (fun i => hm i ω) (fun i h => (good i h).1)
      (fun i h => (good i h).2)
    change 0 ≤ R ω at lo
    change R ω ≤ D ω/c^3 at hi
    change ε ≤ Real.sqrt n * |R ω| at large
    rw [abs_of_nonneg lo] at large
    apply (div_le_iff₀ sn).2
    have h := mul_le_mul_of_nonneg_right large (pow_nonneg hc.le 3)
    calc
      _ ≤ _ := h
      _ = Real.sqrt n * (R ω*c^3) := by ring
      _ ≤ _ := by rw [mul_comm (D ω)]; exact mul_le_mul_of_nonneg_left
                    ((le_div_iff₀ (pow_pos hc 3)).1 hi) sn.le
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (le_div_iff₀ threshold).2
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (μ := P) (f := D)
    (.of_forall fun ω => div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n))
    integ _).trans rate

/-- Positive survival at the horizon gives a simultaneous eventual lower
bound at all earlier times, including in the presence of ties. -/
theorem horizonRiskFloor {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time : T → ℝ) (mt : Measurable time) (τ c : ℝ) :
    let Y := fun t z => if t ≤ time z then (1:ℝ) else 0
    let q := fun t => ∫ ω, Y t (X 0 ω) ∂P
    let p := fun (n : ℕ) ω t => (∑ i ∈ range n, Y t (X i ω))/(n:ℝ)
    c < q τ → ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ∀ t ≤ τ, c ≤ p n ω t ∧ c ≤ q t := by
  intro Y q p floor
  have my t : Measurable (Y t) := measurable_const.piecewise
    (measurableSet_le measurable_const mt) measurable_const
  have integ t : Integrable (fun ω => Y t (X 0 ω)) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono'
      ((my t).comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
    filter_upwards with ω
    simp only [Function.comp_apply,Y]; split_ifs <;> norm_num
  have monoY t (ht : t ≤ τ) z : Y τ z ≤ Y t z := by
    simp only [Y]; split_ifs <;> (try norm_num) <;> linarith
  have law := strong_law_ae_real (fun i ω => Y τ (X i ω)) (integ τ)
    (fun i j h => (ind i j h).comp (my τ) (my τ)) (fun i => (ident i).comp (my τ))
  filter_upwards [law] with ω h
  filter_upwards [h.eventually (lt_mem_nhds floor)] with n hn
  intro t ht
  exact ⟨le_trans (le_of_lt hn) (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => monoY t ht (X i ω)) (Nat.cast_nonneg n)),
    floor.le.trans (integral_mono (integ τ) (integ t) fun a => monoY t ht (X 0 a))⟩

open Filter Set
open scoped Topology

/-- Removing the eventual risk floor from the root-n tail estimate. -/
theorem hazardRemainderInProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℕ → Set Ω) (R : ℕ → Ω → ℝ)
    (mg : ∀ n, MeasurableSet (G n)) (floor : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ G n)
    (c : ℝ) (hc : 0 < c)
    (tail : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      P.real (G n ∩ {ω | ε ≤ Real.sqrt n * |R n ω|}) ≤
      (2/n + 2/(n:ℝ)^2)/(ε*c^3/Real.sqrt n)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * R n ω) atTop (fun _ => 0) := by
  let bad := fun n => (G n)ᶜ.indicator (fun _ => (1:ℝ))
  have lim : Tendsto (fun n => ∫ ω, bad n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (measurable_const.indicator (mg n).compl).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact .of_forall fun ω => by by_cases h : ω ∈ G n <;> simp [bad,h]
    · filter_upwards [floor] with ω h
      apply tendsto_const_nhds.congr'
      filter_upwards [h] with n hn
      simp [bad,hn]
  have badlim : Tendsto (fun n => P.real (G n)ᶜ) atTop (𝓝 0) := by
    simpa [bad,integral_indicator (mg _).compl] using lim
  rw [tendstoInMeasure_iff_dist]
  intro ε he
  let A := fun n : ℕ => {ω | ε ≤ Real.sqrt n * |R n ω|}
  have invlim := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have rootlim := Real.continuous_sqrt.continuousAt.tendsto.comp invlim
  have rate : Tendsto (fun n : ℕ => (2/n + 2/(n:ℝ)^2)/(ε*c^3/Real.sqrt n)) atTop (𝓝 0) := by
    have h := ((rootlim.const_mul 2).mul (tendsto_const_nhds.add invlim :
      Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 (1+0)))).div_const (ε*c^3)
    have lim0 : Tendsto (fun n : ℕ => 2*(Real.sqrt (1/(n:ℝ)))*(1+1/(n:ℝ))/(ε*c^3)) atTop (𝓝 0) := by simpa using h
    apply lim0.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
    field_simp [pos.ne',he.ne',hc.ne',(Real.sqrt_pos.2 pos).ne']
    ring_nf
    simp [Real.sq_sqrt pos.le] <;> ring
  have realLim : Tendsto (fun n => P.real (A n)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (by simpa using badlim.add rate)
    filter_upwards [tail ε he] with n hn
    calc
      _ ≤ P.real ((G n)ᶜ ∪ (G n ∩ A n)) := measureReal_mono (by
        intro ω ha; by_cases hg : ω ∈ G n
        · exact Or.inr ⟨hg,ha⟩
        · exact Or.inl hg)
      _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add_right hn _)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp realLim
  simpa [A,Function.comp_def,Real.dist_eq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    measureReal_def,ENNReal.ofReal_toReal,measure_ne_top] using h
end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.Survival

/-- Root-n negligibility of the nonlinear denominator correction in the
observed Nelson–Aalen estimator through a fixed horizon. -/
theorem observedHazardRemainder {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (τ c : ℝ)
    (horizon : ∀ z ∈ A, time z ≤ τ) (hc : 0 < c) :
    let Y := fun t z => if t ≤ time z then (1:ℝ) else 0
    let q := fun t => ∫ z, Y t z ∂μ
    let p := fun n ω t => (∑ j : Fin n, Y t (X j ω))/(n:ℝ)
    let m := A.indicator (fun _ => (1:ℝ))
    c < q τ → TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      ((∑ i : Fin n, let z := X i ω
                      let u := p n ω (time z)
                      let v := q (time z)
                      m z/u - m z/v + m z*(u-v)/v^2)/(n:ℝ))) atTop (fun _ => 0) := by
  classical
  intro Y q p m floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le measurable_fst (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have myt t : Measurable (Y t) := my.comp (measurable_const.prodMk measurable_id)
  have eq t : (∫ ω, Y t (X 0 ω) ∂P) = q t := by
    rw [← integral_map (mx 0).aemeasurable (myt t).aestronglyMeasurable,law]
  have ident i : IdentDistrib (X i) (X 0) P P :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩
  have strong := horizonRiskFloor P X (fun i j h => ind.indepFun h) ident time mt τ c
    (by change c < ∫ ω, Y τ (X 0 ω) ∂P; rwa [eq])
  let G := fun n => {ω | c ≤ p n ω τ}
  have mg n : MeasurableSet (G n) := by
    apply measurableSet_le measurable_const
    exact (Finset.measurable_sum _ fun (j : Fin n) _ => (myt τ).comp (mx j)).div_const _
  have good : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ G n := by
    filter_upwards [strong] with ω h
    filter_upwards [h] with n hn
    change c ≤ (∑ j : Fin n, (fun k : ℕ => Y τ (X k ω)) j)/(n:ℝ)
    rw [Fin.sum_univ_eq_sum_range (fun k => Y τ (X k ω)) n]; exact (hn τ le_rfl).1
  apply hazardRemainderInProbability P G _ mg good c hc
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with n hn
  let u := fun (i : Fin n) ω => p n ω (time (X i ω))
  let v := fun (i : Fin n) ω => q (time (X i ω))
  let w := fun (i : Fin n) ω => m (X i ω)
  have lpY (f : Ω → ℝ) (g : Ω → T) (mf : Measurable f) (mg' : Measurable g) :
      MemLp (fun ω => Y (f ω) (g ω)) 2 P := by
    apply MemLp.of_bound (my.comp (mf.prodMk mg')).aestronglyMeasurable 1
    exact .of_forall fun ω => by dsimp [Y]; split_ifs <;> norm_num
  have lpU i : MemLp (u i) 2 P := by
    have h := (memLp_finsetSum univ fun (j : Fin n) _ =>
      lpY _ _ (mt.comp (mx i)) (mx j)).const_mul (n:ℝ)⁻¹
    simpa [u,p,div_eq_mul_inv,mul_comm] using h
  have cap t : ‖q t‖ ≤ 1 := by
    simpa [q] using norm_integral_le_of_norm_le_const (μ := μ) (f := Y t) (C := 1)
        (.of_forall fun z => by change ‖Y t z‖ ≤ 1; dsimp [Y]; split_ifs <;> norm_num)
  have lpV i : MemLp (v i) 2 P := MemLp.of_bound
    ((mq.comp (mt.comp (mx i))).aestronglyMeasurable) 1 (.of_forall fun _ => cap _)
  have rate := observedRiskMeanSquare P X mx ind μ law time mt n hn
  have tail := hazardRemainderTail P n hn u v w
    (fun i ω => by by_cases h : X i ω ∈ A <;> simp [w,m,h]) c ε hc he
    ((integrable_finsetSum _ fun i _ => ((lpU i).sub (lpV i)).integrable_sq).div_const _) rate
  apply (measureReal_mono _ (measure_ne_top _ _)).trans tail
  rintro ω ⟨hg,large⟩
  refine ⟨?_,large⟩
  intro i marked
  have ha : X i ω ∈ A := by by_contra h; simp [w,m,h] at marked
  have mono z : Y τ z ≤ Y (time (X i ω)) z := by
    have := horizon _ ha
    dsimp [Y]; split_ifs <;> (try norm_num) <;> linarith
  have integ t : Integrable (Y t) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (myt t).aestronglyMeasurable
    exact .of_forall fun z => by dsimp [Y]; split_ifs <;> norm_num
  exact ⟨le_trans hg (div_le_div_of_nonneg_right (sum_le_sum fun j _ => mono (X j ω))
    (Nat.cast_nonneg _)), floor.le.trans (integral_mono (integ _) (integ _) mono)⟩
end EconometricsGuide.Survival
open Finset
namespace EconometricsGuide.Survival

/-- Exact centered Nelson–Aalen expansion. Taking a to be the population
projection gives the one-subject influence term; the double sum includes
the diagonal and the last term is the nonlinear reciprocal-risk remainder. -/
theorem centeredHazardExpansion (n : ℕ) (hn : 0 < n) (target : ℝ)
    (failure q a : Fin n → ℝ) (risk : Fin n → Fin n → ℝ) :
    let p := fun i => (∑ j, risk i j)/(n:ℝ)
    let influence := fun i => failure i/q i - target - a i
    let pair := fun i j => failure i*(risk i j-q i)/(q i)^2 - a j
    let remainder := fun i => failure i/p i - failure i/q i + failure i*(p i-q i)/(q i)^2
    (∑ i, failure i/p i)/(n:ℝ) - target =
      (∑ i, influence i)/(n:ℝ) - (∑ i, ∑ j, pair i j)/(n:ℝ)^2 +
      (∑ i, remainder i)/(n:ℝ) := by
  intro p influence pair remainder
  have proj := hazardPairProjection n hn failure q a risk
  change (∑ i, failure i*(p i-q i)/(q i)^2)/(n:ℝ) =
    (∑ i, a i)/(n:ℝ) + (∑ i, ∑ j, pair i j)/(n:ℝ)^2 at proj
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [influence,remainder,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,add_div,sub_div,mul_div_cancel_left₀ _ nn]
  linarith
end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical
namespace EconometricsGuide.Survival
/-- Second moment of the full ordered-pair correction, including repeated subjects. -/
theorem observedHazardFullPairRate {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂μ
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂μ
    (∀ x ∈ A, c ≤ q x) →
    (∫ ω, ((∑ i : Fin n, ∑ j : Fin n, (H (X i ω) (X j ω)-a (X j ω)))/(n:ℝ)^2)^2 ∂P)
      ≤ 24/(c^4*(n:ℝ)^2) := by
  intro Y q B H a floor
  have cap := (observedHazardKernel μ time mt A ma c hc floor).1
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have mproj : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  let k := fun (i j : Fin n) ω => H (X i ω) (X j ω)-a (X j ω)
  let f := fun (ij : Fin n × Fin n) ω => if ij.1 = ij.2 then 0 else k ij.1 ij.2 ω
  let off := fun ω => (∑ ij, f ij ω)/(n:ℝ)^2
  let diag := fun ω => (∑ i, k i i ω)/(n:ℝ)^2
  have split ω : (∑ i, ∑ j, k i j ω)/(n:ℝ)^2 = off ω + diag ω := by
    have term i j : k i j ω = f (i,j) ω + (if j=i then k i i ω else 0) := by
      by_cases h : i=j <;> simp_all [f,eq_comm]
    simp only [off,diag,Fintype.sum_prod_type]
    conv_lhs => enter [1,2,i,2,j]; rw [term i j]
    simp [sum_add_distrib,add_div]
  have lp (ij : Fin n × Fin n) : MemLp (f ij) 2 P := by
    dsimp [f]; split_ifs
    · exact memLp_const 0
    · exact MemLp.of_bound (((mh.comp ((mx _).prodMk (mx _))).sub
        (mproj.comp (mx _))).aestronglyMeasurable) _ (.of_forall fun ω => cap _ _)
  have olp : MemLp off 2 P := by
    simpa [off,div_eq_mul_inv,mul_comm] using
      (memLp_finsetSum univ fun ij _ => lp ij).const_mul ((n:ℝ)^2)⁻¹
  have moment : (∫ ω, (off ω)^2 ∂P) ≤ 8/(c^4*(n:ℝ)^2) :=
    observedHazardPairRate P X mx ind μ law time mt A ma c hc n hn floor
  change (∫ ω, ((∑ i, ∑ j, k i j ω)/(n:ℝ)^2)^2 ∂P) ≤ _
  simp_rw [split]
  calc
    _ ≤ ∫ ω, 2*(off ω)^2 + 2*((2/c^2)/(n:ℝ))^2 ∂P := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        ((olp.integrable_sq.const_mul 2).add (integrable_const _))
      apply Filter.Eventually.of_forall
      intro ω
      have db := pairDiagonalBound n hn (fun i => k i i ω) (2/c^2) (fun i => cap _ _)
      have ds : (diag ω)^2 ≤ ((2/c^2)/(n:ℝ))^2 := by
        simpa [diag] using pow_le_pow_left₀ (abs_nonneg _) db 2
      change (off ω + diag ω)^2 ≤ 2*(off ω)^2 + 2*((2/c^2)/(n:ℝ))^2
      nlinarith [sq_nonneg (off ω-diag ω)]
    _ ≤ _ := by
      rw [integral_add (f := fun ω => 2*(off ω)^2) (olp.integrable_sq.const_mul 2)
        (integrable_const _),integral_const_mul]
      simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      calc
        _ ≤ 2*(8/(c^4*(n:ℝ)^2)) + 2*((2/c^2)/(n:ℝ))^2 := by linarith
        _ = _ := by ring
end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Topology Classical
namespace EconometricsGuide.Survival
/-- The full centered pair correction vanishes at the central-limit scale. -/
theorem observedHazardPairSmall {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (c : ℝ) (hc : 0 < c) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂μ
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂μ
    let pair := fun (n : ℕ) ω =>
      (∑ i : Fin n, ∑ j : Fin n, (H (X i ω) (X j ω)-a (X j ω)))/(n:ℝ)^2
    (∀ x ∈ A, c ≤ q x) → TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * pair n ω)
      atTop (fun _ => 0) := by
  intro Y q B H a pair floor
  have cap := (observedHazardKernel μ time mt A ma c hc floor).1
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mh : Measurable (Function.uncurry H) :=
    (mb.comp measurable_fst).mul (my.sub (mq.comp measurable_fst))
  have mproj : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  have lp (n : ℕ) : MemLp (pair n) 2 P := by
    have term (i j : Fin n) : MemLp (fun ω => H (X i ω) (X j ω)-a (X j ω)) 2 P :=
      MemLp.of_bound (((mh.comp ((mx _).prodMk (mx _))).sub (mproj.comp (mx _))).aestronglyMeasurable)
        _ (.of_forall fun ω => cap _ _)
    simpa [pair,div_eq_mul_inv,mul_comm] using
      (memLp_finsetSum univ fun i _ => memLp_finsetSum univ fun j _ => term i j).const_mul ((n:ℝ)^2)⁻¹
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε he
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _
    (tendsto_const_div_atTop_nhds_zero_nat (24/(c^4*ε^2)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  let Z := fun ω => Real.sqrt n * pair n ω
  have sets : {ω | ε ≤ dist (Z ω) 0} = {ω | ε^2 ≤ (Z ω)^2} := by
    ext ω
    simp only [mem_setOf_eq,Real.dist_eq,sub_zero,sq_le_sq,abs_of_pos he]
  change P.real {ω | ε ≤ dist (Z ω) 0} ≤ _
  rw [sets]
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (Z ω)^2)
    (.of_forall fun _ => sq_nonneg _) (((lp n).const_mul (Real.sqrt n)).integrable_sq) (ε^2)
  have moment : (∫ ω, (pair n ω)^2 ∂P) ≤ 24/(c^4*(n:ℝ)^2) :=
    observedHazardFullPairRate P X mx ind μ law time mt A ma c hc n hn floor
  simp only [Z,mul_pow,Real.sq_sqrt nn.le,integral_const_mul] at mark
  apply (le_div_iff₀ nn).2
  apply (le_div_iff₀ (mul_pos (pow_pos hc 4) (sq_pos_of_pos he))).2
  have h := mark.trans (mul_le_mul_of_nonneg_left moment nn.le)
  field_simp [hc.ne',nn.ne'] at h
  change _ ≤ (24:ℝ)
  simp only [Z,mul_pow,Real.sq_sqrt nn.le]
  nlinarith only [h]
end EconometricsGuide.Survival
open Finset Set
open scoped Classical
namespace EconometricsGuide.Survival

/-- Exact root-n approximation error at the observed failure times, with
the same projected kernel and marks used in the two sampling bounds. -/
theorem observedHazardApproximationError {T : Type*} (x : ℕ → T) (n : ℕ) (hn : 0 < n)
    (time q a : T → ℝ) (A : Set T) (target : ℝ) :
    let Y := fun i j : ℕ => if time (x i) ≤ time (x j) then (1:ℝ) else 0
    let p := fun i => (∑ j : Fin n, Y i j)/(n:ℝ)
    let m := A.indicator (fun _ => (1:ℝ))
    let z := A.indicator (fun u => 1/q u)
    let B := A.indicator (fun u => 1/(q u)^2)
    let ψ := fun i => z (x i) - target - a (x i)
    let est := (∑ i : Fin n, m (x i)/p i)/(n:ℝ)
    let pair := (∑ i : Fin n, ∑ j : Fin n,
      (B (x i)*(Y i j-q (x i)) - a (x j)))/(n:ℝ)^2
    let rem := (∑ i : Fin n, (m (x i)/p i - m (x i)/q (x i) +
      m (x i)*(p i-q (x i))/(q (x i))^2))/(n:ℝ)
    Real.sqrt n*(est-target) - (Real.sqrt n)⁻¹ * ∑ i ∈ range n, ψ i =
      Real.sqrt n*rem - Real.sqrt n*pair := by
  intro Y p m z B ψ est pair rem
  have hz i : m (x i)/q (x i) = z (x i) := by
    by_cases h : x i ∈ A <;> simp [m,z,h]
  have hb i j : m (x i)*(Y i j-q (x i))/(q (x i))^2 =
      B (x i)*(Y i j-q (x i)) := by
    by_cases h : x i ∈ A <;> simp [m,B,h] <;> ring
  have eqn := centeredHazardExpansion n hn target (fun i => m (x i))
    (fun i => q (x i)) (fun i => a (x i)) (fun i j => Y i j)
  change est-target = (∑ i : Fin n, (m (x i)/q (x i)-target-a (x i)))/(n:ℝ) -
    (∑ i : Fin n, ∑ j : Fin n, (m (x i)*(Y i j-q (x i))/(q (x i))^2-a (x j)))/(n:ℝ)^2 + rem at eqn
  simp_rw [hz,hb] at eqn
  change est-target = (∑ i : Fin n, ψ i)/(n:ℝ) - pair + rem at eqn
  rw [Fin.sum_univ_eq_sum_range ψ n] at eqn
  rw [eqn]
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have scale : Real.sqrt n / n = (Real.sqrt n)⁻¹ := by
    field_simp [(Real.sqrt_pos.2 pos).ne',pos.ne']
    nlinarith [Real.sq_sqrt pos.le]
  linear_combination (∑ i ∈ range n, ψ i) * scale
end EconometricsGuide.Survival
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.Survival
private theorem smallDifference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : ℕ → Ω → ℝ}
    (u : TendstoInMeasure P U atTop (fun _ => 0))
    (v : TendstoInMeasure P V atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => U n ω - V n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at *
  simp only [Real.dist_eq,sub_zero] at *
  intro ε he
  have hu := u (ε/2) (half_pos he)
  have hv := v (ε/2) (half_pos he)
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa using hu.add hv)
  intro n
  apply (measureReal_mono _).trans (measureReal_union_le
    {ω | ε/2 ≤ |U n ω|} {ω | ε/2 ≤ |V n ω|})
  intro ω h
  by_contra! bad
  change ¬ (ε/2 ≤ |U n ω| ∨ ε/2 ≤ |V n ω|) at bad
  push_neg at bad
  change ε ≤ |U n ω - V n ω| at h
  linarith [abs_sub (U n ω) (V n ω),bad.1,bad.2]

/-- Fixed-horizon asymptotic linearity of the observed Nelson–Aalen estimator. -/
theorem observedHazardLinear {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (τ c : ℝ) (hc : 0 < c) (horizon : ∀ z ∈ A, time z ≤ τ) :
    let Y := fun t z => if t ≤ time z then (1:ℝ) else 0
    let q := fun t => ∫ z, Y t z ∂μ
    let m := A.indicator (fun _ => (1:ℝ))
    let z := A.indicator (fun x => 1/q (time x))
    let target := ∫ x, z x ∂μ
    let B := A.indicator (fun x => 1/(q (time x))^2)
    let a := fun y => ∫ x, B x*(Y (time x) y-q (time x)) ∂μ
    let p := fun n ω t => (∑ j : Fin n, Y t (X j ω))/(n:ℝ)
    let est := fun n ω => (∑ i : Fin n, m (X i ω)/p n ω (time (X i ω)))/(n:ℝ)
    c < q τ → TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n*(est n ω-target) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n, (z (X i ω)-target-a (X i ω))) atTop (fun _ => 0) := by
  intro Y q m z target B a p est floor
  have iy t : Integrable (Y t) μ := by
    have meas : Measurable (Y t) := measurable_const.piecewise
      (measurableSet_le measurable_const mt) measurable_const
    apply (integrable_const (μ := μ) (1:ℝ)).mono' meas.aestronglyMeasurable
    exact .of_forall fun x => by dsimp [Y]; split_ifs <;> norm_num
  have bound x (hx : x ∈ A) : c ≤ q (time x) := by
    apply floor.le.trans (integral_mono (iy _) (iy _) _)
    intro y
    have := horizon x hx
    dsimp [Y]; split_ifs <;> (try norm_num) <;> linarith
  have r := observedHazardRemainder P X mx ind μ law time mt A τ c horizon hc floor
  have b := observedHazardPairSmall P X mx ind μ law time mt A ma c hc bound
  apply (smallDifference r b).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact .of_forall fun ω => (observedHazardApproximationError (fun i => X i ω) n hn
    time (fun x => q (time x)) a A target).symm
end EconometricsGuide.Survival
