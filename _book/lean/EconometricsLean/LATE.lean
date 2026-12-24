import Mathlib

namespace EconometricsGuide.LATE

/-- Population Wald identification on finite response types. Independent binary
assignment gives type i masses p*w i and (1-p)*w i in the two arms.
Exclusion is encoded by indexing the outcome only by the received treatment. -/
theorem waldComplier {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (d₀ d₁ : ι → Bool) (Y : ι → Bool → ℝ)
    (mono : ∀ i, d₀ i = true → d₁ i = true)
    (relevant : ∃ i, 0 < w i ∧ d₀ i = false ∧ d₁ i = true) :
    let mean := fun (a : ℝ) (v : ι → ℝ) =>
      (∑ i, (a*w i)*v i) / (∑ i, a*w i)
    let C := fun i => d₀ i = false ∧ d₁ i = true
    (mean p (fun i => Y i (d₁ i)) - mean (1-p) (fun i => Y i (d₀ i))) /
      (mean p (fun i => if d₁ i then 1 else 0) -
       mean (1-p) (fun i => if d₀ i then 1 else 0)) =
      (∑ i, if C i then w i * (Y i true - Y i false) else 0) /
      (∑ i, if C i then w i else 0) ∧ 0 < ∑ i, if C i then w i else 0 := by
  intro mean C
  have reduce (a : ℝ) (ha : a ≠ 0) (v : ι → ℝ) : mean a v = ∑ i, w i*v i := by
    simp only [mean, mul_assoc, ← Finset.mul_sum, mass, mul_one]
    field_simp
  simp only [reduce p hp.ne', reduce (1-p) (sub_pos.mpr hp').ne', ← Finset.sum_sub_distrib]
  constructor
  · congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    all_goals
      rcases Bool.eq_false_or_eq_true (d₀ i) with h₀ | h₀ <;> rcases Bool.eq_false_or_eq_true (d₁ i) with h₁ | h₁ <;> simp_all [C, mul_sub]
  · obtain ⟨i,hi,h₀,h₁⟩ := relevant
    apply Finset.sum_pos' (fun j _ => by split <;> simp [hw]) 
    exact ⟨i, Finset.mem_univ _, by simp [C,h₀,h₁,hi]⟩

end EconometricsGuide.LATE
open Filter Topology
namespace EconometricsGuide.LATE
/-- Causal guide supplement, fuzzy RD. Type shares and both potential-outcome means
are continuous at the cutoff. The discontinuity in treatment is generated
by types that switch from untreated on the left to treated on the right. -/
theorem fuzzyCutoffComplier {ι : Type*} [Fintype ι] (c : ℝ)
    (p : ι → ℝ → ℝ) (Y : ι → Bool → ℝ → ℝ)
    (hp : ∀ i, ContinuousAt (p i) c) (hy : ∀ i d, ContinuousAt (Y i d) c)
    (dL dR : ι → Bool) (mono : ∀ i, dL i = true → dR i = true) :
    let outcome := fun (d : ι → Bool) x => ∑ i, p i x * Y i (d i) x
    let uptake := fun (d : ι → Bool) x => ∑ i, if d i then p i x else 0
    let share := ∑ i, if !dL i && dR i then p i c else 0
    let gain := ∑ i, if !dL i && dR i then p i c * (Y i true c - Y i false c) else 0
    0 < share → Tendsto (fun h : ℝ =>
      (outcome dR (c+h) - outcome dL (c-h))/(uptake dR (c+h) - uptake dL (c-h)))
      (𝓝[>] 0) (𝓝 (gain/share)) := by
  intro outcome uptake share gain pos
  have co (d) : ContinuousAt (outcome d) c :=
    tendsto_finset_sum _ fun i _ => (hp i).mul (hy i (d i))
  have cu (d) : ContinuousAt (uptake d) c := by
    apply tendsto_finset_sum
    intro i _
    cases h : d i <;> simp [h,(hp i).tendsto,tendsto_const_nhds]
  have right : Tendsto (fun h : ℝ => c+h) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0))
  have left : Tendsto (fun h : ℝ => c-h) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0))
  have numer : outcome dR c - outcome dL c = gain := by
    dsimp [outcome,gain]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a : dL i <;> cases b : dR i <;> simp_all [mul_sub]
  have denom : uptake dR c - uptake dL c = share := by
    dsimp [uptake,share]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a : dL i <;> cases b : dR i <;> simp_all
  rw [← numer,← denom]
  exact (((co dR).tendsto.comp right).sub ((co dL).tendsto.comp left)).div
    (((cu dR).tendsto.comp right).sub ((cu dL).tendsto.comp left)) (denom ▸ pos.ne')
end EconometricsGuide.LATE
open Filter Topology Set
namespace EconometricsGuide.LATE
/-- Causal guide supplement, sharp RD equation 10. Each side approaches the appropriate potential
mean independently. No condition on the observed outcome at the cutoff. -/
theorem sharpCutoffEffect (c : ℝ) (m m₀ m₁ : ℝ → ℝ)
    (left : m =ᶠ[𝓝[<] c] m₀) (right : m =ᶠ[𝓝[>] c] m₁)
    (h₀ : ContinuousWithinAt m₀ (Iio c) c)
    (h₁ : ContinuousWithinAt m₁ (Ioi c) c) :
    Tendsto m (𝓝[<] c) (𝓝 (m₀ c)) ∧ Tendsto m (𝓝[>] c) (𝓝 (m₁ c)) ∧
    Tendsto (fun p : ℝ × ℝ => m p.1 - m p.2) ((𝓝[>] c) ×ˢ (𝓝[<] c))
      (𝓝 (m₁ c - m₀ c)) := by
  have l := h₀.tendsto.congr' left.symm
  have r := h₁.tendsto.congr' right.symm
  exact ⟨l,r,(r.comp tendsto_fst).sub (l.comp tendsto_snd)⟩
end EconometricsGuide.LATE
open Filter Topology
namespace EconometricsGuide.LATE
/-- Fuzzy RD with decreasing treatment uptake. Reflecting the running variable reverses both jumps, preserving the treatment effect among switchers. -/
theorem fuzzyCutoffDecreasing {ι : Type*} [Fintype ι] (c : ℝ)
    (p : ι → ℝ → ℝ) (Y : ι → Bool → ℝ → ℝ)
    (hp : ∀ i, ContinuousAt (p i) c) (hy : ∀ i d, ContinuousAt (Y i d) c)
    (dL dR : ι → Bool) (mono : ∀ i, dR i = true → dL i = true) :
    let outcome := fun (d : ι → Bool) x => ∑ i, p i x * Y i (d i) x
    let uptake := fun (d : ι → Bool) x => ∑ i, if d i then p i x else 0
    let share := ∑ i, if !dR i && dL i then p i c else 0
    let gain := ∑ i, if !dR i && dL i then p i c * (Y i true c - Y i false c) else 0
    0 < share → Tendsto (fun h : ℝ =>
      (outcome dR (c+h) - outcome dL (c-h))/(uptake dR (c+h) - uptake dL (c-h)))
      (𝓝[>] 0) (𝓝 (gain/share)) := by
  intro outcome uptake share gain pos
  have flip : ContinuousAt (fun t : ℝ => c-t) 0 := continuousAt_const.sub continuousAt_id
  have h := fuzzyCutoffComplier (ι := ι) 0 (fun i t => p i (c-t))
    (fun i d t => Y i d (c-t)) (fun i => (by simpa using hp i : ContinuousAt (p i) (c-0)).comp flip)
    (fun i d => (by simpa using hy i d : ContinuousAt (Y i d) (c-0)).comp flip)
    dR dL mono (by simpa [share] using pos)
  simp only [zero_add,zero_sub,sub_neg_eq_add,sub_zero] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro t
  change (outcome dL (c-t)-outcome dR (c+t))/(uptake dL (c-t)-uptake dR (c+t)) = _
  rw [← neg_sub (outcome dR _) (outcome dL _),← neg_sub (uptake dR _) (uptake dL _),neg_div_neg_eq]
end EconometricsGuide.LATE
