import Mathlib

/- Chapter 14. A finite risk comparison for four synthetic DiD fits.
Two donor paths are (-1,1,m) and (1,-1,-m). The treated path without
treatment is (u,v,w). The last date is post-treatment. A constant gain
cancels from the estimation error. This example is a separate design. -/
namespace EconometricsGuide.FittedMargins

/-- z encodes a pair of simplex weights via their difference. -/
def simplexPair (z : ℝ) : Prop :=
  0 ≤ (1+z)/2 ∧ 0 ≤ (1-z)/2 ∧ (1+z)/2 + (1-z)/2 = 1

theorem admissible (u v m : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hm : |m| ≤ 1) :
    simplexPair ((v-u)/3) ∧ simplexPair (2*m/3) := by
  rcases abs_le.mp hu with ⟨_,_⟩
  rcases abs_le.mp hv with ⟨_,_⟩
  rcases abs_le.mp hm with ⟨_,_⟩
  unfold simplexPair
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith

noncomputable def penalty (z : ℝ) := 2*(((1+z)/2)^2 + ((1-z)/2)^2)
noncomputable def unitLoss (u v a q : ℝ) :=
  (u+q-a)^2 + (v-q-a)^2 + penalty q
noncomputable def timeLoss (m b r : ℝ) :=
  (m-r-b)^2 + (-m+r-b)^2 + penalty r

/-- The exact excess losses establish optimality with intercepts, including
against any other feasible weight on the simplex. -/
theorem unitExcess (u v a q : ℝ) :
    unitLoss u v a q - unitLoss u v ((u+v)/2) ((v-u)/3) =
      2*(a-(u+v)/2)^2 + 3*(q-(v-u)/3)^2 := by unfold unitLoss penalty; ring

theorem timeExcess (m b r : ℝ) :
    timeLoss m b r - timeLoss m 0 (2*m/3) = 2*b^2 + 3*(r-2*m/3)^2 := by
  unfold timeLoss penalty; ring

theorem bothMinima (u v m a b q r : ℝ) :
    unitLoss u v ((u+v)/2) ((v-u)/3) ≤ unitLoss u v a q ∧
    timeLoss m 0 (2*m/3) ≤ timeLoss m b r := by
  constructor <;> apply sub_nonneg.mp
  · rw [unitExcess]; positivity
  · rw [timeExcess]; positivity

/-- The fitted counterfactual includes the pre-period gap. -/
noncomputable def prediction (u v m q r : ℝ) :=
  ((1+q)/2*m+(1-q)/2*(-m)) +
    (1-r)/2*(u+q) + (1+r)/2*(v-q)

noncomputable def rule (u v k : ℝ) := (u+v)/2 + k*(v-u)

theorem fourRules (u v m : ℝ) :
    prediction u v m 0 0 = rule u v 0 ∧
    prediction u v m ((v-u)/3) 0 = rule u v (m/3) ∧
    prediction u v m 0 (2*m/3) = rule u v (m/3) ∧
    prediction u v m ((v-u)/3) (2*m/3) = rule u v (4*m/9) := by
  unfold prediction rule
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- A fair initial sign and a symmetric stay probability of 3/4.
The next observation has conditional mean x/2 and innovation variance 3/4.
The innovations are martingale differences, not Gaussian draws. -/
theorem serialLaw (x : ℝ) (hx : x^2 = 1) :
    3/4*x + 1/4*(-x) = x/2 ∧
    3/4*(x-x/2)^2 + 1/4*(-x-x/2)^2 = 3/4 := by
  constructor
  · ring
  · nlinarith

/-- Enumerate all eight paths with their Markov probabilities. -/
noncomputable def risk (k : ℝ) :=
  let err := fun u v w => (w - rule u v k)^2
  (9*err 1 1 1 + 3*err 1 1 (-1) + err 1 (-1) 1 + 3*err 1 (-1) (-1) +
   9*err (-1) (-1) (-1) + 3*err (-1) (-1) 1 + err (-1) 1 (-1) +
   3*err (-1) 1 1)/32

theorem serialRisk (k : ℝ) : risk k = 1 - k/2 + k^2 := by
  unfold risk rule
  ring

/-- Fitting both margins beats fitting one exactly below the threshold
9/14 for 0 < m ≤ 1. Neither fit dominates over this family. -/
theorem compareMargins (m : ℝ) (hm : 0 < m) :
    risk (4*m/9) < risk (m/3) ↔ m < 9/14 := by
  rw [← sub_neg, serialRisk, serialRisk,
    show 1 - 4*m/9/2 + (4*m/9)^2 - (1 - m/3/2 + (m/3)^2) =
      m/162 * (14*m-9) by ring,
    ← mul_zero (m/162), mul_lt_mul_left (by positivity : 0 < m/162)]
  constructor <;> intro h <;> linarith

theorem oppositeOrderings :
    risk (4*(1/2)/9) < risk ((1/2)/3) ∧ risk ((1/2)/3) < risk 0 ∧
    risk (1/3) < risk (4/9) ∧ risk (4/9) < risk 0 := by
  simp only [serialRisk]
  norm_num

end EconometricsGuide.FittedMargins
