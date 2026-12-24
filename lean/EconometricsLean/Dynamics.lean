import Mathlib
open Real
namespace EconometricsGuide.Dynamics
/-- Ch. 11, eq. dynamic-panel-ar-cov. Sum the stationary lag expansion
given the AR(1) shock autocovariances. The lag here is s+1. -/
theorem lagCovariance (γ ρ variance : ℝ) (s : ℕ) (stable : |γ*ρ| < 1) :
    HasSum (fun j : ℕ => γ^j*(ρ^(s+1+j)*variance - ρ^(s+j)*variance))
      (((ρ-1)*ρ^s*variance)/(1-γ*ρ)) := by
  convert (hasSum_geometric_of_abs_lt_one stable).mul_left ((ρ-1)*ρ^s*variance) using 1
  · funext j
    simp only [mul_pow, pow_add, pow_one]
    ring

/-- Serially correlated shocks invalidate every finite lag in this model. -/
theorem lagViolation (γ ρ variance : ℝ) (s : ℕ) (persistence : ρ ≠ 0) (stationary : |ρ| < 1)
    (stable : |γ*ρ| < 1) (positiveVariance : 0 < variance) :
    ((ρ-1)*ρ^s*variance)/(1-γ*ρ) ≠ 0 := by
  have hr := (abs_lt.mp stationary).2
  have hg := (abs_lt.mp stable).2
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr.ne) (pow_ne_zero _ persistence))
    positiveVariance.ne') (sub_ne_zero.mpr hg.ne')

end EconometricsGuide.Dynamics
open RealInnerProductSpace
namespace EconometricsGuide.Dynamics

/-- Equation 2 in the scalar dynamic model with centered variables.
The initial covariance contributes a transient proportional to γ^t.
With |γ|<1 the pooled lag/composite-error covariance tends to Var(C)/(1−γ). -/
theorem pooledLagCovarianceLimit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : ℝ) (C : H) (Y e : ℕ → H) (stable : |γ| < 1)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ t, ⟪C,e t⟫ = 0) (predetermined : ∀ t, ⟪Y t,e t⟫ = 0) :
    Filter.Tendsto (fun t => ⟪Y t,C+e t⟫) Filter.atTop (nhds (⟪C,C⟫/(1-γ))) := by
  let V := ⟪C,C⟫/(1-γ)
  have steady : γ*V + ⟪C,C⟫ = V := by
    dsimp [V]
    field_simp [sub_ne_zero.mpr (abs_lt.mp stable).2.ne']
    <;> ring
  have drift (t : ℕ) : ⟪Y t,C⟫ = V + γ^t*(⟪Y 0,C⟫-V) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [step, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_comm C (e t),
        unitShock, ih, pow_succ]
      linarith only [steady, show γ*(V+γ^t*(⟪Y 0,C⟫-V)) = γ*V + γ^t*γ*(⟪Y 0,C⟫-V) by ring]
  have form (t : ℕ) : ⟪Y t,C+e t⟫ = V + γ^t*(⟪Y 0,C⟫-V) := by
    rw [inner_add_right, predetermined, add_zero, drift t]
  simp_rw [form]
  simpa [V] using (tendsto_const_nhds (x := V)).add
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one stable).mul_const (⟪Y 0,C⟫-V))

/-- In L² the real inner product is the population cross moment. In the
AR(1) panel, the level moment at lag one propagates initial disequilibrium
by a power of γ. Innovations are orthogonal to the unit effect, initial
outcome and earlier innovations. -/
theorem systemLevelMoment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : ℝ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ t, ⟪C,e t⟫ = 0) (initialShock : ∀ t, ⟪Y 0,e t⟫ = 0)
    (serial : ∀ i j, i < j → ⟪e i,e j⟫ = 0) (t : ℕ) :
    ⟪Y (t+1)-Y t,C+e (t+1)⟫ = γ^t * ((γ-1)*⟪Y 0,C⟫ + ⟪C,C⟫) := by
  have past (i j : ℕ) (h : i ≤ j) : ⟪Y i,e j⟫ = 0 := by
    induction i with
    | zero => exact initialShock j
    | succ i ih =>
      rw [step,inner_add_left,inner_add_left,real_inner_smul_left,ih (by omega),
        unitShock,serial i j (by omega)]
      ring
  have first (i : ℕ) : ⟪Y (i+1),C⟫ = γ*⟪Y i,C⟫+⟪C,C⟫ := by
    rw [step,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_comm C (e i),unitShock]
    ring
  have drift (i : ℕ) : (γ-1)*⟪Y i,C⟫+⟪C,C⟫ = γ^i*((γ-1)*⟪Y 0,C⟫+⟪C,C⟫) := by
    induction i with
    | zero => simp
    | succ i ih => rw [first,pow_succ, mul_right_comm,← ih]; ring
  rw [inner_add_right,inner_sub_left,inner_sub_left,past _ _ le_rfl,past _ _ (by omega),first]
  linarith [drift t]

/-- The initial orthogonality condition restores every level moment.
Multiplying the deviation from the long-run mean by 1−γ avoids division. -/
theorem systemLevelOrthogonality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : ℝ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ t, ⟪C,e t⟫ = 0) (initialShock : ∀ t, ⟪Y 0,e t⟫ = 0)
    (serial : ∀ i j, i < j → ⟪e i,e j⟫ = 0) :
    (∀ t, ⟪Y (t+1)-Y t,C+e (t+1)⟫ = 0) ↔ ⟪(1-γ) • Y 0-C,C⟫ = 0 := by
  simp_rw [systemLevelMoment γ C Y e step unitShock initialShock serial,inner_sub_left,real_inner_smul_left]
  constructor
  · intro h
    have h0 := h 0
    simp only [pow_zero,one_mul] at h0
    linarith
  · intro h t
    rw [show (γ-1)*⟪Y 0,C⟫+⟪C,C⟫ = 0 by linarith,mul_zero]
end EconometricsGuide.Dynamics
open RealInnerProductSpace Finset
namespace EconometricsGuide.Dynamics

/-- The lag regressor contains each earlier innovation with its AR weight.
Here e j is the innovation in the transition from Y j to Y (j+1). -/
theorem lagShockMoment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ v : ℝ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ t, ⟪C,e t⟫ = 0) (initialShock : ∀ t, ⟪Y 0,e t⟫ = 0)
    (shock : ∀ i j, ⟪e i,e j⟫ = if i=j then v else 0) (t j : ℕ) :
    ⟪Y t,e j⟫ = if j<t then γ^(t-1-j)*v else 0 := by
  induction t with
  | zero => simp [initialShock]
  | succ t ih =>
    rw [step,inner_add_left,inner_add_left,real_inner_smul_left,unitShock,shock,ih]
    rcases lt_trichotomy j t with lt | eq | gt
    · simp only [if_pos lt,if_neg (ne_of_gt lt),if_pos (show j<t+1 by omega),show t+1-1-j = (t-1-j)+1 by omega,pow_succ]; ring
    · subst j; simp
    · simp [not_lt.mpr gt.le,show ¬ j<t+1 by omega,ne_of_lt gt]

/-- Equation 7. Row r represents the equation for Y(r+2) after
differencing. Its r+1 available levels Y(0), ..., Y(r) occupy
columns belonging only to that row in the uncollapsed matrix. -/
def differenceInstruments {H : Type*} [Zero H] (m : ℕ) (Y : ℕ → H) :
    Matrix (Fin m) (Σ r : Fin m, Fin (r.val + 1)) H :=
  fun r c => if r = c.1 then Y c.2.val else 0

/-- Each column of the uncollapsed instrument matrix gives a valid
population moment under orthogonal innovations and initial conditions. -/
theorem differenceInstrumentMoments {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ v : ℝ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ t, ⟪C,e t⟫ = 0) (initialShock : ∀ t, ⟪Y 0,e t⟫ = 0)
    (shock : ∀ i j, ⟪e i,e j⟫ = if i=j then v else 0)
    (m : ℕ) (c : Σ r : Fin m, Fin (r.val + 1)) :
    ∑ r : Fin m, ⟪differenceInstruments m Y r c, e (r.val+1) - e r.val⟫ = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : r = c.1
  · subst r
    have earlier := c.2.isLt
    simp [differenceInstruments, inner_sub_right, lagShockMoment γ v C Y e step unitShock
      initialShock shock, show ¬ c.1.val < c.2.val by omega,
      show ¬ c.1.val + 1 < c.2.val by omega]
  · simp [differenceInstruments, h]

/-- With shock autocovariances zero beyond q dates, levels at least
q+2 dates behind the current outcome are orthogonal to the differenced
error. The recursion allows a unit effect and an initial level. -/
theorem finiteMemoryDifferenceMoment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : ℝ) (q : ℕ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ j, ⟪C,e j⟫ = 0) (initialShock : ∀ j, ⟪Y 0,e j⟫ = 0)
    (memory : ∀ i j, i+q < j → ⟪e i,e j⟫ = 0) (s t : ℕ) (lag : s+q ≤ t) :
    ⟪Y s, e (t+1) - e t⟫ = 0 := by
  have remote (a j : ℕ) (old : a+q ≤ j) : ⟪Y a,e j⟫ = 0 := by
    induction a with
    | zero => exact initialShock j
    | succ a ih =>
      rw [step, inner_add_left, inner_add_left, real_inner_smul_left,
        ih (by omega), unitShock, memory _ _ (by omega)]
      ring
  rw [inner_sub_right, remote s (t+1) (by omega), remote s t lag, sub_self]

/-- For m differenced equations the unrestricted matrix has m(m+1)/2
columns. Counting row-specific columns includes every eligible level. -/
theorem differenceInstrumentCount (m : ℕ) :
    Fintype.card (Σ r : Fin m, Fin (r.val + 1)) = m*(m+1)/2 := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => n + 1)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have even := Nat.even_mul_succ_self m
    obtain ⟨a, ha⟩ := even
    have eqn : (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) := by ring
    rw [eqn, ha]
    omega

/-- The expected within score at the true slope for T regression rows.
The negative triangular sum is the finite-T numerator of the Nickell bias. -/
theorem withinScoreMoment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ v : ℝ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ t, ⟪C,e t⟫ = 0) (initialShock : ∀ t, ⟪Y 0,e t⟫ = 0)
    (shock : ∀ i j, ⟪e i,e j⟫ = if i=j then v else 0) (T : ℕ) :
    let mean := (T:ℝ)⁻¹ • ∑ j ∈ range T, e j
    (∑ t ∈ range T, ⟪Y t,e t - mean⟫) =
      -(T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ j ∈ range T, if j<t then γ^(t-1-j)*v else 0 := by
  intro mean
  simp only [mean,inner_sub_right,real_inner_smul_right,inner_sum,
    lagShockMoment γ v C Y e step unitShock initialShock shock,lt_irrefl,if_false,zero_sub,
    sum_neg_distrib,← mul_sum,neg_mul]
end EconometricsGuide.Dynamics
open RealInnerProductSpace Finset
namespace EconometricsGuide.Dynamics

/-- At fixed T the population within slope differs from γ by the exact
within-score moment divided by the within-regressor second moment. -/
theorem populationWithinSlope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ v : ℝ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ t, ⟪C,e t⟫ = 0) (initialShock : ∀ t, ⟪Y 0,e t⟫ = 0)
    (shock : ∀ i j, ⟪e i,e j⟫ = if i=j then v else 0) (T : ℕ) (ht : 0<T) :
    let avg := fun (f : ℕ → H) => (T:ℝ)⁻¹ • ∑ t ∈ range T, f t
    let x := fun t => Y t - avg Y
    let y := fun t => Y (t+1) - avg (fun j => Y (j+1))
    let D := ∑ t ∈ range T, ⟪x t,x t⟫
    D ≠ 0 → (∑ t ∈ range T, ⟪x t,y t⟫)/D - γ =
      (-(T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ j ∈ range T, if j<t then γ^(t-1-j)*v else 0)/D := by
  intro avg x y D hd
  have ht' : (T:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have cancel (f : ℕ → H) : ∑ t ∈ range T, (f t-avg f) = 0 := by
    simp [avg,sum_sub_distrib,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,ht']
  have m : avg (fun t => Y (t+1)) = γ • avg Y + C + avg e := by
    simp only [avg,step,sum_add_distrib,← smul_sum,sum_const,card_range,smul_add]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_comm (T:ℝ)⁻¹ γ,smul_smul (T:ℝ)⁻¹ (T:ℝ),inv_mul_cancel₀ ht',one_smul]
  have row (t : ℕ) : y t = γ • x t + (e t-avg e) := by
    dsimp only [y,x]
    rw [step,m,smul_sub]
    abel
  have sc : (∑ t ∈ range T, ⟪x t,e t-avg e⟫) = ∑ t ∈ range T, ⟪Y t,e t-avg e⟫ := by
    simp only [x,inner_sub_left,sum_sub_distrib,← inner_sum,cancel,inner_zero_right,sub_zero]
  have cross : (∑ t ∈ range T, ⟪x t,y t⟫) = γ*D +
      (-(T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ j ∈ range T, if j<t then γ^(t-1-j)*v else 0) := by
    simp only [row,inner_add_right,real_inner_smul_right,sum_add_distrib,← mul_sum,sc]
    rw [withinScoreMoment γ v C Y e step unitShock initialShock shock T]
  rw [cross]; field_simp; ring

/-- The triangular sum appearing in the bias has a finite geometric
closed form. T counts regression rows after the first lag is formed. -/
theorem nickellTriangularSum (γ v : ℝ) (hγ : γ ≠ 1) (T : ℕ) :
    (∑ t ∈ range T, ∑ j ∈ range T, if j<t then γ^(t-1-j)*v else 0) =
      v/(1-γ)*((T:ℝ)-(1-γ^T)/(1-γ)) := by
  have row (t : ℕ) (ht : t ∈ range T) :
      (∑ j ∈ range T, if j<t then γ^(t-1-j)*v else 0) =
        (1-γ^t)*(v/(1-γ)) := by
    have small : (∑ j ∈ range t, γ^(t-1-j)*v) =
        ∑ j ∈ range T, if j<t then γ^(t-1-j)*v else 0 := by
      calc
        _ = ∑ j ∈ range t, if j<t then γ^(t-1-j)*v else 0 :=
          sum_congr rfl fun j hj => (if_pos (mem_range.mp hj)).symm
        _ = _ := sum_subset (range_mono (mem_range.mp ht).le) fun j _ hj => if_neg (by simpa using hj)
    rw [← small,sum_range_reflect (fun j => γ^j*v),← sum_mul,geom_sum_eq hγ]
    field_simp [sub_ne_zero.mpr hγ,sub_ne_zero.mpr hγ.symm]; ring
  rw [sum_congr rfl row,← sum_mul,sum_sub_distrib,geom_sum_eq hγ]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp [sub_ne_zero.mpr hγ,sub_ne_zero.mpr hγ.symm]; ring

open Filter Topology

/-- The leading fixed-effects slope distortion is −(1+γ) divided by the
number of usable rows when the within second moment per row tends to the
stationary AR variance v/(1−γ²). -/
theorem nickellLeadingBias (γ v : ℝ) (stable : |γ|<1) (pos : 0<v)
    (D bias : ℕ → ℝ)
    (gram : Tendsto (fun n : ℕ => D n/n) atTop (𝓝 (v/(1-γ^2))))
    (score : ∀ᶠ n : ℕ in atTop, bias n =
      (-(n:ℝ)⁻¹ * ∑ t ∈ range n, ∑ j ∈ range n, if j<t then γ^(t-1-j)*v else 0)/D n) :
    Tendsto (fun n : ℕ => n*bias n) atTop (𝓝 (-(1+γ))) := by
  have bounds := abs_lt.mp stable
  have h₁ : 1-γ ≠ 0 := by linarith
  have h₂ : 1-γ^2 ≠ 0 := by
    have := mul_pos (show 0<1-γ by linarith) (show 0<1+γ by linarith)
    nlinarith
  have a := tendsto_pow_atTop_nhds_zero_of_abs_lt_one stable
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have rem := (((tendsto_const_nhds (x := (1:ℝ))).sub a).div_const (1-γ)).mul inv
  have small : Tendsto (fun n : ℕ => (1-γ^n)/(1-γ)*(n:ℝ)⁻¹) atTop (𝓝 0) := by simpa using rem
  have lim := ((tendsto_const_nhds (x := -(v/(1-γ)))).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub small)).div gram (div_ne_zero pos.ne' h₂)
  have target : -(v/(1-γ))*(1-0)/(v/(1-γ^2)) = -(1+γ) := by
    field_simp [pos.ne',h₁,h₂]; ring
  rw [target] at lim
  apply lim.congr'
  filter_upwards [score,eventually_gt_atTop 0] with n hn hb
  rw [hn,nickellTriangularSum γ v (by linarith) n]
  change -(v/(1-γ))*(1-(1-γ^n)/(1-γ)*(n:ℝ)⁻¹)/(D n/n) = _
  by_cases hd : D n = 0
  · simp [hd]
  field_simp [hd,(Nat.cast_ne_zero.mpr hb.ne' : (n:ℝ) ≠ 0),h₁]; ring
end EconometricsGuide.Dynamics
open RealInnerProductSpace Finset Filter Topology
namespace EconometricsGuide.Dynamics

/-- For stationary AR deviations the second moment of their sum satisfies
the covariance recursion obtained by adding the final regression row. -/
theorem arSumSecondMoment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (γ a : ℝ) (hg : γ ≠ 1)
    (cov : ∀ i j, i ≤ j → ⟪X i,X j⟫ = γ^(j-i)*a) (n : ℕ) :
    ⟪∑ i ∈ range n, X i, ∑ i ∈ range n, X i⟫ =
      n*a + 2*γ*a/(1-γ)*(n-(1-γ^n)/(1-γ)) := by
  have row (t : ℕ) : ⟪∑ i ∈ range t, X i,X t⟫ = γ*a*(1-γ^t)/(1-γ) := by
    rw [sum_inner]
    calc
      _ = ∑ i ∈ range t, (γ^(t-1-i)*γ)*a := by
        apply sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        rw [cov i t h.le,show t-i = (t-1-i)+1 by omega,pow_succ]
      _ = _ := by
        rw [← sum_mul,← sum_mul,sum_range_reflect (fun i => γ^i),geom_sum_eq hg]
        field_simp [sub_ne_zero.mpr hg,sub_ne_zero.mpr hg.symm]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,inner_add_left,inner_add_right,inner_add_right,ih,
      real_inner_comm (∑ i ∈ range n, X i) (X n),row,cov n n le_rfl]
    simp only [Nat.sub_self,pow_zero,one_mul,Nat.cast_succ,pow_succ]
    field_simp [sub_ne_zero.mpr hg.symm]; ring

/-- Removing the time mean subtracts its squared L² norm from the average
of the individual second moments. -/
theorem stationaryWithinGram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (γ a : ℝ) (stable : |γ|<1)
    (cov : ∀ i j, i ≤ j → ⟪X i,X j⟫ = γ^(j-i)*a) :
    let avg := fun n : ℕ => (n:ℝ)⁻¹ • ∑ i ∈ range n, X i
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ⟪X i-avg n,X i-avg n⟫)/(n:ℝ))
      atTop (𝓝 a) := by
  intro avg
  have hg : γ ≠ 1 := (abs_lt.mp stable).2.ne
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have rem := (((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one stable)).div_const (1-γ)).mul inv
  have lim := (tendsto_const_nhds (x := a)).sub (inv.mul ((tendsto_const_nhds (x := a)).add
    ((tendsto_const_nhds (x := 2*γ*a/(1-γ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub rem))))
  simp only [mul_zero,sub_zero,zero_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have diag (i : ℕ) : ⟪X i,X i⟫ = a := by simpa using cov i i le_rfl
  simp only [inner_sub_left,inner_sub_right,sum_sub_distrib,diag,← sum_inner,← inner_sum,
    avg,real_inner_smul_left,real_inner_smul_right,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,← sum_mul,arSumSecondMoment X γ a hg cov]
  generalize (2*γ*a/(1-γ)) = b
  generalize ((1-γ^n)/(1-γ)) = d
  field_simp [h]
  ring

/-- The stationary AR covariance follows from a variance-equilibrated
initial deviation and innovations orthogonal to current and earlier states. -/
theorem arDeviationCovariance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X e : ℕ → H) (γ v a : ℝ) (balance : γ^2*a+v=a)
    (init : ⟪X 0,X 0⟫=a) (step : ∀ t, X (t+1)=γ • X t+e t)
    (orth : ∀ i j, i ≤ j → ⟪X i,e j⟫=0) (var : ∀ t, ⟪e t,e t⟫=v) :
    ∀ i j, i≤j → ⟪X i,X j⟫=γ^(j-i)*a := by
  have diag (i : ℕ) : ⟪X i,X i⟫=a := by
    induction i with
    | zero => exact init
    | succ i ih =>
      rw [step,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,ih,var,
        real_inner_comm (X i) (e i),orth i i le_rfl]
      linarith [balance]
  intro i j ij
  induction j,ij using Nat.le_induction with
  | base => simp [diag]
  | succ j ij ih =>
    rw [step,inner_add_right,real_inner_smul_right,orth i j ij,ih,
      show j+1-i = (j-i)+1 by omega,pow_succ]
    ring

/-- Nickell's leading bias for states expressed as deviations from the
unit's long-run mean, with stationary initial variance and orthogonal shocks. -/
theorem stationaryNickellBias {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X e : ℕ → H) (γ v : ℝ) (stable : |γ|<1) (pos : 0<v)
    (init : ⟪X 0,X 0⟫ = v/(1-γ^2)) (step : ∀ t, X (t+1)=γ • X t+e t)
    (initialShock : ∀ t, ⟪X 0,e t⟫=0)
    (shock : ∀ i j, ⟪e i,e j⟫=if i=j then v else 0) :
    let avg := fun (f : ℕ → H) (n : ℕ) => (n:ℝ)⁻¹ • ∑ i ∈ range n, f i
    let x := fun n i => X i - avg X n
    let y := fun n i => X (i+1) - avg (fun j => X (j+1)) n
    let D := fun n => ∑ i ∈ range n, ⟪x n i,x n i⟫
    let beta := fun n => (∑ i ∈ range n, ⟪x n i,y n i⟫)/D n
    Tendsto (fun n : ℕ => n*(beta n-γ)) atTop (𝓝 (-(1+γ))) := by
  intro avg x y D beta
  have st (t : ℕ) : X (t+1)=γ • X t+0+e t := by simpa using step t
  have z (t : ℕ) : ⟪(0:H),e t⟫=0 := inner_zero_left _
  have bounds := abs_lt.mp stable
  have hden : 0<1-γ^2 := by
    have := mul_pos (show 0<1-γ by linarith) (show 0<1+γ by linarith)
    nlinarith
  have bal : γ^2*(v/(1-γ^2))+v=v/(1-γ^2) := by field_simp [hden.ne']; ring
  have cov := arDeviationCovariance X e γ v _ bal init step (fun i j hij => by
    simpa [not_lt.mpr hij] using lagShockMoment γ v 0 X e st z initialShock shock i j)
    (fun t => by simpa using shock t t)
  have gram := stationaryWithinGram X γ _ stable cov
  apply nickellLeadingBias γ v stable pos D _ gram
  filter_upwards [eventually_gt_atTop 0,gram.eventually_ne (div_pos pos hden).ne'] with n hn hd
  apply populationWithinSlope γ v 0 X e st z initialShock shock n hn
  intro eqn
  apply hd
  change D n / (n:ℝ) = 0
  change D n = 0 at eqn
  simp [eqn]
end EconometricsGuide.Dynamics

namespace EconometricsGuide.Dynamics
open Finset
/-- Equation 3 on a nonempty estimation window. The outcome and its lag
are averaged over their respective observed values on that window. -/
theorem dynamicWithinEquation {T K : Type*} [Fintype T] [Nonempty T] [Fintype K]
    (y lag e : T → ℝ) (X : T → K → ℝ) (β : K → ℝ) (γ C : ℝ)
    (model : ∀ t, y t = γ*lag t + (∑ j, X t j*β j) + C + e t) (t : T) :
    let avg := fun f : T → ℝ => (∑ s, f s)/(Fintype.card T : ℝ)
    y t - avg y = γ*(lag t-avg lag) +
      (∑ j, (X t j - avg (fun s => X s j))*β j) + (e t - avg e) := by
  intro avg
  have n : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have sums := congrArg (fun f : T → ℝ => ∑ s, f s) (funext model)
  dsimp only at sums
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at sums
  rw [sum_comm (f := fun s j => X s j*β j)] at sums
  simp_rw [← sum_mul] at sums
  simp only [avg, sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div]
  rw [model t]
  field_simp [n]
  linear_combination -sums

/-- The Anderson–Hsiao lagged difference is valid whenever both levels
are sufficiently old for the finite-memory shock process. -/
theorem laggedDifferenceInstrument {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : ℝ) (q : ℕ) (C : H) (Y e : ℕ → H)
    (step : ∀ t, Y (t+1) = γ • Y t + C + e t)
    (unitShock : ∀ j, ⟪C,e j⟫ = 0) (initialShock : ∀ j, ⟪Y 0,e j⟫ = 0)
    (memory : ∀ i j, i+q < j → ⟪e i,e j⟫ = 0) (s t : ℕ) (old : s+1+q ≤ t) :
    ⟪Y (s+1)-Y s, e (t+1)-e t⟫ = 0 := by
  have valid := finiteMemoryDifferenceMoment γ q C Y e step unitShock initialShock memory
  rw [inner_sub_left, valid (s+1) t old, valid s t (by omega), sub_self]
end EconometricsGuide.Dynamics

namespace EconometricsGuide.Dynamics
/-- Directional derivative of the larger real AR(2) root used for the
EmplUK delta-method interval. A positive discriminant separates the roots. -/
theorem largerRootDerivative (a b da db : ℝ) (distinct : 0 < a^2 + 4*b) :
    let root := (a + Real.sqrt (a^2 + 4*b))/2
    HasDerivAt (fun t : ℝ => ((a+t*da) +
      Real.sqrt ((a+t*da)^2 + 4*(b+t*db)))/2)
      ((root*da + db)/(2*root-a)) 0 := by
  intro root
  have first := (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).mul_const da)
  have second := (hasDerivAt_const (0:ℝ) b).add ((hasDerivAt_id (0:ℝ)).mul_const db)
  have disc := (first.pow 2).add (second.const_mul 4)
  have h := (first.add (disc.sqrt (by simpa using distinct.ne'))).div_const 2
  convert h using 1 <;> simp [root] <;>
    field_simp [ne_of_gt (Real.sqrt_pos.2 distinct)] <;> ring
end EconometricsGuide.Dynamics

namespace EconometricsGuide.Dynamics
/-- Moving any multiple of a time-invariant regressor into the unit
effect leaves the entire level path unchanged at all units and dates. -/
theorem invariantRegressorShift {I T : Type*} (x C : I → ℝ)
    (other : I → T → ℝ) (β h : ℝ) (i : I) (t : T) :
    other i t + (β+h)*x i + (C i-h*x i) = other i t + β*x i + C i := by ring

/-- For a scalar coefficient after removing the other terms in the
level equation, valid instruments identify the slope exactly when
at least one has a nonzero inner product with the remaining regressor.
The inner product represents the population cross moment in L². -/
theorem levelInstrumentIdentification {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y x : H) (z : J → H) (β : ℝ)
    (valid : ∀ j, ⟪z j, y - β • x⟫ = 0) :
    (∀ b : ℝ, (∀ j, ⟪z j, y - b • x⟫ = 0) → b = β) ↔
      ∃ j, ⟪z j, x⟫ ≠ 0 := by
  simp only [inner_sub_right, real_inner_smul_right] at valid ⊢
  constructor
  · intro unique
    by_contra! absent
    have alternative := unique (β+1) (fun j => by simpa [absent j] using valid j)
    linarith
  · rintro ⟨j, relevant⟩ b fits
    have zero : (b-β)*⟪z j,x⟫ = 0 := by linarith [fits j, valid j]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right relevant)
end EconometricsGuide.Dynamics

namespace EconometricsGuide.Dynamics
/-- First-stage population R² for one lagged level predicting the next
difference. Inputs are centered stationary AR(1) deviations. At distance
k from the start of the difference the extra attenuation is γ^(2*k). -/
theorem laggedLevelFirstStage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X e : ℕ → H) (γ v a : ℝ) (ha : 0 < a) (stable : |γ| < 1)
    (balance : γ^2*a+v=a) (init : ⟪X 0,X 0⟫=a)
    (step : ∀ t, X (t+1)=γ • X t+e t)
    (orth : ∀ i j, i ≤ j → ⟪X i,e j⟫=0) (var : ∀ t, ⟪e t,e t⟫=v)
    (i k : ℕ) :
    let d := X (i+k+1)-X (i+k)
    ⟪X i,d⟫^2 / (⟪X i,X i⟫ * ⟪d,d⟫) = (γ^k)^2*(1-γ)/2 := by
  intro d
  have cov := arDeviationCovariance X e γ v a balance init step orth var
  have diag t : ⟪X t,X t⟫ = a := by simpa using cov t t le_rfl
  have cross t : ⟪X t,X (t+1)⟫ = γ*a := by simpa using cov t (t+1) (by omega)
  have num : ⟪X i,d⟫ = γ^k*(γ-1)*a := by
    rw [inner_sub_right, cov i (i+k+1) (by omega), cov i (i+k) (by omega)]
    rw [show i+k+1-i = k+1 by omega, show i+k-i = k by omega, pow_succ]
    ring
  have den : ⟪d,d⟫ = 2*a*(1-γ) := by
    simp only [d,inner_sub_left,inner_sub_right,diag,cross]
    rw [← real_inner_comm (X (i+k+1)) (X (i+k)), cross]
    ring
  rw [num, den, diag]
  field_simp [ha.ne', sub_ne_zero.mpr (abs_lt.mp stable).2.ne']
  <;> ring
end EconometricsGuide.Dynamics
