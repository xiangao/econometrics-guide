import EconometricsLean.DiDReview
import EconometricsLean.FittedMargins
import EconometricsLean.LATE
import EconometricsLean.LogVariance
import EconometricsLean.WeightedTarget
import EconometricsLean.SerialGLS
import EconometricsLean.HAC
import EconometricsLean.Chow
import EconometricsLean.HessianLimit
import EconometricsLean.ScoreEstimator
import EconometricsLean.Slutsky
import EconometricsLean.ConditionalModels
import EconometricsLean.Covariance
import EconometricsLean.Linearization
import EconometricsLean.Scores
import EconometricsLean.OutcomeWeights
import EconometricsLean.Autoregression
import EconometricsLean.Efficiency
import EconometricsLean.GmmEquality
import EconometricsLean.Mtcars
import EconometricsLean.Dynamics
import EconometricsLean.Responses
import EconometricsLean.Instruments
import EconometricsLean.Survival
import EconometricsLean.Weights
import EconometricsLean.Selection
import EconometricsLean.Counts
import EconometricsLean.Inference
import EconometricsLean.MissingData
import EconometricsLean.OLSConsequences
import EconometricsLean.BestLinearPredictor
import EconometricsLean.Panel
import EconometricsLean.Extremum
import EconometricsLean.Moments
import EconometricsLean.Likelihood
import EconometricsLean.Consistency
import EconometricsLean.Population
import EconometricsLean.PartialRegression
import EconometricsLean.Chapters
import EconometricsLean.OLS

namespace EconometricsGuide.OLS

/- Equations 4–5. Take gram to be multiplication by X'X and rhs to be X'y.
   The two inverse laws spell out what invertibility contributes. -/
theorem normalEquation_iff {B : Type} (gram inv : B → B)
    (leftInv : ∀ b, inv (gram b) = b) (rightInv : ∀ v, gram (inv v) = v)
    (b rhs : B) : gram b = rhs ↔ b = inv rhs := by
  constructor
  · intro h
    rw [← h, leftInv]
  · intro h
    rw [h, rightInv]

/- A fit minimizes loss among the attainable predictions of a model. -/
def Minimizes {Y S : Type} [LE S] (loss : Y → S) (model : Y → Prop)
    (fit : Y) : Prop :=
  model fit ∧ ∀ y, model y → loss fit ≤ loss y

/- The paragraph following equation 9. Use the same sample and SSR loss.
   Setting an added coefficient to zero preserves every old prediction. -/
theorem nestedLoss_le {Y S : Type} [LE S] (loss : Y → S)
    {small large : Y → Prop} (nested : ∀ y, small y → large y)
    {oldFit newFit : Y} (oldFeasible : small oldFit)
    (newOptimal : Minimizes loss large newFit) : loss newFit ≤ loss oldFit :=
  newOptimal.2 oldFit (nested oldFit oldFeasible)

end EconometricsGuide.OLS
