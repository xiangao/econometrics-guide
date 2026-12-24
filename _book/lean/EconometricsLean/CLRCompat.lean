import Mathlib
import Mathlib.Probability.CDF
namespace EconometricsGuide.Instruments
/-- Name for the null-singleton hypothesis in the pinned mathlib version. -/
abbrev CLRNullSingleton (μ : MeasureTheory.Measure ℝ) := MeasureTheory.NoAtoms μ
end EconometricsGuide.Instruments
