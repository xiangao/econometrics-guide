import Mathlib
namespace EconometricsGuide.Mtcars

/-- Chapter 1 sample, from datasets::mtcars in its original row order.
Each row stores 10 mpg, 10 disp, hp, and 1000 wt. -/
def sample : List (ℕ × ℕ × ℕ × ℕ) := [
  (210, 1600, 110, 2620),
  (210, 1600, 110, 2875),
  (228, 1080, 93, 2320),
  (214, 2580, 110, 3215),
  (187, 3600, 175, 3440),
  (181, 2250, 105, 3460),
  (143, 3600, 245, 3570),
  (244, 1467, 62, 3190),
  (228, 1408, 95, 3150),
  (192, 1676, 123, 3440),
  (178, 1676, 123, 3440),
  (164, 2758, 180, 4070),
  (173, 2758, 180, 3730),
  (152, 2758, 180, 3780),
  (104, 4720, 205, 5250),
  (104, 4600, 215, 5424),
  (147, 4400, 230, 5345),
  (324, 787, 66, 2200),
  (304, 757, 52, 1615),
  (339, 711, 65, 1835),
  (215, 1201, 97, 2465),
  (155, 3180, 150, 3520),
  (152, 3040, 150, 3435),
  (133, 3500, 245, 3840),
  (192, 4000, 175, 3845),
  (273, 790, 66, 1935),
  (260, 1203, 91, 2140),
  (304, 951, 113, 1513),
  (158, 3510, 264, 3170),
  (197, 1450, 175, 2770),
  (150, 3010, 335, 3570),
  (214, 1210, 109, 2780)]

def design (r : ℕ × ℕ × ℕ × ℕ) : Fin 4 → ℚ := ![1, r.2.1 / 10, r.2.2.1, r.2.2.2 / 1000]

def coefficient : Fin 4 → ℚ := ![23623042108127093052286/636645207681428268045, -39769489418957774/42443013845428551203, -26447558365023555541/848860276908571024060, -483963754871541514000/127329041536285653609]

def residual (r : ℕ × ℕ × ℕ × ℕ) : ℚ := (r.1 : ℚ)/10 - dotProduct (design r) coefficient

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- All four scores vanish in exact arithmetic on the original 32 observations. -/
theorem sampleNormal : ∀ j : Fin 4, (sample.map (fun r => design r j * residual r)).sum = 0 := by
  decide +kernel

/-- Coefficients match the six-decimal display, within half a last digit. -/
theorem reported : ∀ j : Fin 4, |coefficient j -
    (![37105505,-937,-31157,-3800891] j : ℚ)/1000000| < 1/2000000 := by decide +kernel

def sumSquaredResiduals : ℚ := (sample.map fun r => (residual r)^2).sum
def sumSquaredTotal : ℚ :=
  let mean := (sample.map fun r => (r.1:ℚ)/10).sum / sample.length
  (sample.map fun r => ((r.1:ℚ)/10 - mean)^2).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- The displayed R² and adjusted R² each round to four decimal places. -/
theorem fitStatistics :
    |1 - sumSquaredResiduals/sumSquaredTotal - 8268/10000| < 1/20000 ∧
    |1 - (sumSquaredResiduals/28)/(sumSquaredTotal/31) - 8083/10000| < 1/20000 := by
  decide +kernel

end EconometricsGuide.Mtcars

namespace EconometricsGuide.Mtcars
/-- Inverse of the four-column sample Gram, certified against the raw rows below. -/
def inverseGram : Fin 4 → Fin 4 → ℚ :=
  ![![81465195433415975503/127329041536285653609, 84837491887529470/42443013845428551203, -54872042136362307/42443013845428551203, -34831185154569392000/127329041536285653609],
  ![84837491887529470/42443013845428551203, 652844413119000/42443013845428551203, -429463056646310/42443013845428551203, -53606687961400000/42443013845428551203],
  ![-54872042136362307/42443013845428551203, -429463056646310/42443013845428551203, 1594090852813571/84886027690857102406, 11513548161624000/42443013845428551203],
  ![-34831185154569392000/127329041536285653609, -53606687961400000/42443013845428551203, 11513548161624000/42443013845428551203, 20784586539335500000/127329041536285653609]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem inverseGramCheck : ∀ i j : Fin 4,
    (∑ k, (sample.map fun r => design r i*design r k).sum * inverseGram k j) =
      (if i = j then 1 else 0) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- The usual OLS standard errors lie in the printed six-decimal rounding
intervals. Comparing squares keeps the computation rational. -/
theorem reportedStandardErrors : ∀ j : Fin 4,
    let printed := (![2110815,10350,11436,1066191] j : ℚ)/1000000
    let variance := (sumSquaredResiduals/28)*inverseGram j j
    (printed-1/2000000)^2 < variance ∧ variance < (printed+1/2000000)^2 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem residualScaleAndF :
    (2.639-0.0005 : ℚ)^2 < sumSquaredResiduals/28 ∧
    sumSquaredResiduals/28 < (2.639+0.0005 : ℚ)^2 ∧
    |((sumSquaredTotal-sumSquaredResiduals)/3)/(sumSquaredResiduals/28)-44.57| < 0.005 := by
  decide +kernel
end EconometricsGuide.Mtcars
