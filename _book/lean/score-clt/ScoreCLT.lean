import Mathlib.Analysis.Calculus.DSlope
import HazardSampling
import CoxCurvature
import EconometricsLean.CoxSampling
import Mathlib.Probability.IdentDistribIndep
import FeasibleGLS
import ChowLaw
import Wald
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology

namespace EconometricsGuide.ScoreCLT
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]

set_option maxHeartbeats 1000000

/-- Chapter 2. The score of a finite-dimensional model has a Gaussian limit
under iid sampling, square integrability and centering. S specifies the covariance
by its quadratic form, including singular S. -/
theorem iidScore (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
      atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have mX (i : ℕ) := (ident i).aemeasurable_fst
  apply TendstoInDistribution.of_inner aemeasurable_id (by fun_prop)
  intro t
  have test : Measurable (fun z : EuclideanSpace ℝ ι => ⟪z,t⟫) := by fun_prop
  have m : ∫ ω, ⟪X 0 ω,t⟫ ∂P = 0 := by
    calc
      _ = ∫ ω, (innerSL ℝ t) (X 0 ω) ∂P := integral_congr_ae (Filter.Eventually.of_forall fun ω => real_inner_comm _ _)
      _ = (innerSL ℝ t) (∫ ω, X 0 ω ∂P) := (innerSL ℝ t).integral_comp_comm (hx.integrable (by norm_num))
      _ = 0 := by rw [centered, map_zero]
  have gaussian : HasLaw (fun z : EuclideanSpace ℝ ι => ⟪z,t⟫)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω,t⟫; P]).toNNReal) G := by
    refine ⟨test.aemeasurable, ?_⟩
    have law := IsGaussian.map_eq_gaussianReal (μ := G) (innerSL ℝ t)
    have mean : ∫ z, (innerSL ℝ t) z ∂G = 0 := by
      rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
      simp [G]
    have v : Var[⇑(innerSL ℝ t); G] = t ⬝ᵥ S *ᵥ t := by
      change Var[fun z => ⟪t,z⟫; G] = _
      rw [← covariance_self, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian psd]
      · exact IsGaussian.memLp_two_id
      · fun_prop
    rw [mean, v] at law
    rw [covar]
    convert law using 2
    exact funext fun z => real_inner_comm t z
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω => ⟪X i ω,t⟫) gaussian (hx.inner_const t)
    (indep.comp (fun _ z => ⟪z,t⟫) (fun _ => test))
    (fun i => (ident i).comp test)
  simpa only [id_eq, real_inner_smul_left, sum_inner, m, mul_zero, sub_zero] using h


/-- A dependent score can differ from an iid innovation by the first
difference of a bounded process. The difference telescopes; no independence
between this process and the innovations is required. -/
theorem boundedDifferenceScore (X B : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (hm : ∀ n, AEMeasurable (B n) P) (bounded : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ‖B n ω‖ ≤ C) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ •
      ∑ i ∈ Finset.range n, (X i ω + (B (i+1) ω - B i ω)))
      atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let rem := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • (B n ω - B 0 ω)
  have meas (n : ℕ) : AEMeasurable (rem n) P := ((hm n).sub (hm 0)).const_smul ((Real.sqrt n)⁻¹)
  have shrink : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have small : TendstoInMeasure P rem atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (meas n).aestronglyMeasurable)
    filter_upwards [bounded] with ω ⟨C,hC⟩
    apply squeeze_zero_norm (fun n => ?_) (by simpa using shrink.mul_const (C+C))
    rw [show rem n ω = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (hC n) (hC 0))) (by positivity)
  have limit := (iidScore P X hx centered indep ident S psd covar).add_of_tendstoInMeasure_const small meas
  apply limit.congr _ (Filter.Eventually.of_forall fun z => add_zero z)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  simp [rem, Finset.sum_add_distrib, Finset.sum_range_sub, smul_add]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => B i ω)]

/-- Differences of disturbances with identical marginal laws preserve the
innovation CLT even if their sample paths are unbounded and they lack moments. -/
theorem commonMarginalDifferenceScore (X B : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (law : ∀ n, IdentDistrib (B n) (B 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ •
      ∑ i ∈ Finset.range n, (X i ω + (B (i+1) ω - B i ω)))
      atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let a := fun n : ℕ => (Real.sqrt n)⁻¹
  have shrink : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have fixed (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
      TendstoInMeasure P (fun n ω => c n • B 0 ω) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => ((law 0).aemeasurable_fst.const_smul (c n)).aestronglyMeasurable)
    exact .of_forall fun ω => by simpa using hc.smul_const (B 0 ω)
  have moving : TendstoInMeasure P (fun n ω => a n • B n ω) atTop (fun _ => 0) := by
    apply tendstoInMeasure_iff_dist.2
    intro ε hε
    apply (tendstoInMeasure_iff_dist.1 (fixed a shrink) ε hε).congr
    intro n
    exact ((law n).measure_mem_eq (s := {x | ε ≤ dist (a n • x) 0})
      (measurableSet_le measurable_const (by fun_prop))).symm
  have step := (iidScore P X hx centered indep ident S psd covar).add_of_tendstoInMeasure_const
    moving (fun n => (law n).aemeasurable_fst.const_smul (a n))
  have limit := step.add_of_tendstoInMeasure_const (fixed (fun n => -a n) (by simpa using shrink.neg))
    (fun n => (law 0).aemeasurable_fst.const_smul (-a n))
  apply limit.congr _ (.of_forall fun z => by simp)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, show (∑ i ∈ Finset.range n, (B (i+1) ω - B i ω)) =
    B n ω - B 0 ω from Finset.sum_range_sub (fun i => B i ω) n]
  simp [a, smul_add, smul_sub, sub_eq_add_neg, add_assoc]

/-- Given an asymptotic linear expansion, the normalized estimation error
converges to the linear image of the Gaussian score. For likelihood roots,
A is minus the inverse population score derivative. -/
theorem iidEstimator (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (est rem : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (expansion : ∀ n : ℕ, ∀ᵐ ω ∂P, A ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
      + rem n ω = Real.sqrt n • (est n ω - target))
    (small : TendstoInMeasure P rem atTop (fun _ => 0))
    (meas : ∀ n, AEMeasurable (rem n) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop A (fun _ => P) (multivariateGaussian 0 S) := by
  have score := iidScore P X hx centered indep ident S psd covar
  have linear := score.continuous_comp A.continuous
  have limit := linear.add_of_tendstoInMeasure_const small meas
  exact limit.congr expansion (Filter.Eventually.of_forall fun z => add_zero (A z))

/-- The gradient of the negative log likelihood vanishes at a stationary
estimate. Integrating its derivative along the coefficient segment gives
the exact score equation, without a common intermediate point. -/
theorem likelihoodScoreEquation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (gradient : E → E) (target est : E) (H : ℝ → E →L[ℝ] E)
    (stationary : gradient est = 0)
    (derivative : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasFDerivAt gradient (H t) (target + t • (est - target)))
    (cont : ContinuousOn H (Set.uIcc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, H t) (est - target) = -gradient target := by
  have line (t : ℝ) : HasDerivAt (fun s : ℝ => target + s • (est - target))
      (est - target) t := by
    simpa using ((hasDerivAt_id t).smul_const (est - target)).const_add target
  have path (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :=
    (derivative t ht).comp_hasDerivAt t (line t)
  rw [ContinuousLinearMap.intervalIntegral_apply cont.intervalIntegrable]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt path
    (cont.clm_apply continuousOn_const).intervalIntegrable
  simpa [Function.comp_def, add_comm target, stationary] using ft

/-- Propagate a limit for an accumulated score through an estimating equation.
Successive risk sets can depend on earlier events. Only the limit curvature
is required to be invertible. -/
theorem accumulatedScoreRoot (U : ℕ → Ω → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (score : TendstoInDistribution U atTop id (fun _ => P) (multivariateGaussian 0 S))
    (H : ℕ → Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ)
    (hH : TendstoInMeasure P H atTop (fun _ => ↑J))
    (hm : ∀ n, AEMeasurable (H n) P)
    (him : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P)
    (est : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (mest : ∀ n, AEMeasurable (est n) P)
    (root : ∀ n : ℕ, ∀ᵐ ω ∂P, H n ω (Real.sqrt n • (est n ω - target)) =
      U n ω) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop (fun z => (Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) z)
      (fun _ => P) (multivariateGaussian 0 S) := by
  have hi : TendstoInMeasure P (fun n ω => Ring.inverse (H n ω)) atTop
      (fun _ => Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (him n).aestronglyMeasurable)).2
    intro ns hs
    obtain ⟨ms, hms, ha⟩ := (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => (hm n).aestronglyMeasurable)).1 hH ns hs
    exact ⟨ms, hms, ha.mono fun ω hω => (NormedRing.inverse_continuousAt J).tendsto.comp hω⟩
  have law := score.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun (p : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) => p.2 p.1)
    (by fun_prop) hi him
  let Y := fun (n : ℕ) ω => Real.sqrt n • (est n ω - target)
  have my (n : ℕ) : AEMeasurable (Y n) P := by unfold Y; fun_prop
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y _ law _ my
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((my n).sub (law.forall_aemeasurable n)).aestronglyMeasurable)).2
  intro ns hs
  obtain ⟨ms, hms, ha⟩ := (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hm n).aestronglyMeasurable)).1 hH ns hs
  refine ⟨ms, hms, ?_⟩
  filter_upwards [ha, ae_all_iff.2 root] with ω hω hr
  apply tendsto_const_nhds.congr'
  filter_upwards [hω.eventually (Units.isOpen.mem_nhds J.isUnit)] with k hk
  change 0 = Y _ ω - (Ring.inverse (H _ ω)) _
  rw [← hr, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel _ hk]
  simp [Y]

/-- A normalized score equation and convergence of its average curvature give
the Gaussian limit when the population curvature is invertible. H
uses the negative Hessian convention. -/
theorem iidScoreRoot (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (H : ℕ → Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ)
    (hH : TendstoInMeasure P H atTop (fun _ => ↑J))
    (hm : ∀ n, AEMeasurable (H n) P)
    (him : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P)
    (est : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (mest : ∀ n, AEMeasurable (est n) P)
    (root : ∀ n : ℕ, ∀ᵐ ω ∂P, H n ω (Real.sqrt n • (est n ω - target)) =
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop (fun z => (Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) z)
      (fun _ => P) (multivariateGaussian 0 S) := by
  exact accumulatedScoreRoot P _ S (iidScore P X hx centered indep ident S psd covar)
    H J hH hm him est target mest root

/-- Gaussian limit for a stationary likelihood estimate from differentiability
of the gradient and convergence of its integrated negative-log-likelihood Hessian. -/
theorem iidLikelihoodRoot (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (H : ℕ → Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ)
    (hH : TendstoInMeasure P H atTop (fun _ => ↑J))
    (hm : ∀ n, AEMeasurable (H n) P)
    (him : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P)
    (est : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (mest : ∀ n, AEMeasurable (est n) P)
    (gradient : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (pathH : ℕ → Ω → ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (fit : ∀ n, ∀ᵐ ω ∂P, gradient n ω (est n ω) = 0)
    (derivative : ∀ n, ∀ᵐ ω ∂P, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasFDerivAt (gradient n ω) (pathH n ω t) (target + t • (est n ω - target)))
    (cont : ∀ n, ∀ᵐ ω ∂P, ContinuousOn (pathH n ω) (Set.uIcc (0 : ℝ) 1))
    (average : ∀ n, ∀ᵐ ω ∂P, H n ω = ∫ t in (0 : ℝ)..1, pathH n ω t)
    (sample : ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt n • (-gradient n ω target) =
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop (fun z => (Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) z)
      (fun _ => P) (multivariateGaussian 0 S) := by
  apply iidScoreRoot P X hx centered indep ident S psd covar H J hH hm him est target mest
  intro n
  filter_upwards [fit n, derivative n, cont n, average n, sample n] with ω hf hd hc ha hs
  rw [map_smul, ha, likelihoodScoreEquation _ _ _ _ hf hd hc]
  exact hs

open Finset

/-- Moving from the true parameter along the fitted segment changes the
integrated average of operator-valued Hessians by at most the average
Lipschitz envelope times the length of the segment. -/
theorem curvatureBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : ℕ → ℝ → F) (L : ℕ → ℝ) (n : ℕ) (d : ℝ)
    (hc : ∀ i ∈ range n, ContinuousOn (h i) (Set.uIcc 0 1))
    (bound : ∀ i ∈ range n, ∀ t ∈ Set.uIcc 0 1, ‖h i t - h i 0‖ ≤ L i * d) :
    ‖(∫ t in (0:ℝ)..1, (n:ℝ)⁻¹ • ∑ i ∈ range n, h i t) -
      (n:ℝ)⁻¹ • ∑ i ∈ range n, h i 0‖ ≤ ((∑ i ∈ range n, L i)/n)*d := by
  let f := fun t => (n:ℝ)⁻¹ • ∑ i ∈ range n, h i t
  have hf : IntervalIntegrable f volume 0 1 :=
    (continuousOn_const.smul (continuousOn_finsetSum _ hc)).intervalIntegrable
  have sub : (∫ t in (0:ℝ)..1, f t) - f 0 = ∫ t in (0:ℝ)..1, f t - f 0 := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const]
    simp
  change ‖(∫ t in (0:ℝ)..1, f t) - f 0‖ ≤ _
  rw [sub]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((∑ i ∈ range n,L i)/n)*d) ?_) (by simp)
  intro t ht
  dsimp [f]
  rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  calc
    _ ≤ (n:ℝ)⁻¹ * ∑ i ∈ range n, L i*d := by
      gcongr
      exact (norm_sum_le ..).trans (sum_le_sum fun i hi => bound i hi t (Set.uIoc_subset_uIcc ht))
    _ = _ := by rw [← sum_mul]; ring

/-- Operator-valued path Hessian law of large numbers under a local integrable Lipschitz bound. -/
theorem curvatureLLN {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    (h : ℕ → Ω → E → F) (L : ℕ → Ω → ℝ) (est : ℕ → Ω → E) (θ : E)
    (radius : ℝ) (positive : 0 < radius)
    (consistent : TendstoInMeasure μ est atTop (fun _ => θ))
    (LL : ∀ᵐ ω ∂μ, ∀ i x, ‖x-θ‖ ≤ radius →
      ‖h i ω x - h i ω θ‖ ≤ L i ω * ‖x-θ‖)
    (nonneg : ∀ i ω, 0 ≤ L i ω)
    (cont : ∀ i ω, Continuous (h i ω))
    (hi : Integrable (fun ω => h 0 ω θ) μ) (li : Integrable (L 0) μ)
    (hind : ∀ s t, s ≠ t → IndepFun (fun ω => h s ω θ) (fun ω => h t ω θ) μ)
    (lind : ∀ s t, s ≠ t → IndepFun (L s) (L t) μ)
    (hd : ∀ t, IdentDistrib (fun ω => h t ω θ) (fun ω => h 0 ω θ) μ μ)
    (ld : ∀ t, IdentDistrib (L t) (L 0) μ μ)
    (meas : ∀ n : ℕ, AEStronglyMeasurable (fun ω => ∫ t in (0:ℝ)..1, (n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (θ+t • (est n ω-θ))) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => ∫ t in (0:ℝ)..1, (n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (θ+t • (est n ω-θ)))
      atTop (fun _ => ∫ w, h 0 w θ ∂μ) := by
  have lawH := strong_law_ae (fun i ω => h i ω θ) hi (fun s t h => hind s t h) hd
  have lawL := strong_law_ae_real L li (fun s t h => lind s t h) ld
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro s hs
  obtain ⟨b,hb,subseq⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨b,hb,?_⟩
  let m := s ∘ b
  have hm := (hs.comp hb).tendsto_atTop
  filter_upwards [subseq,lawH,lawL,LL] with ω e hl ll lip
  have gap : Tendsto (fun j => ‖est (m j) ω-θ‖) atTop (𝓝 0) := by
    simpa [m] using (e.sub_const θ).norm
  have bound := (ll.comp hm).mul gap
  rw [mul_zero] at bound
  have small := gap.eventually_lt_const positive
  have diff : Tendsto (fun j => (∫ t in (0:ℝ)..1, (m j:ℝ)⁻¹ • ∑ i ∈ range (m j), h i ω (θ+t • (est (m j) ω-θ))) -
      (m j:ℝ)⁻¹ • ∑ i ∈ range (m j), h i ω θ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ bound
    filter_upwards [small] with j near
    apply le_trans _ (le_refl _)
    simpa only [zero_smul,add_zero,Real.norm_eq_abs, m, Function.comp_apply] using
      curvatureBound (fun i t => h i ω (θ+t • (est (m j) ω-θ))) (fun i => L i ω) (m j) ‖est (m j) ω-θ‖
        (fun i _ => ((cont i ω).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
        (by
          intro i _ t ht
          have t01 : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
          have shrink : ‖(θ+t • (est (m j) ω-θ))-θ‖ ≤ ‖est (m j) ω-θ‖ := by
            rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t01.1]
            exact mul_le_of_le_one_left (norm_nonneg _) t01.2
          simpa using (lip i _ (shrink.trans near.le)).trans
            (mul_le_mul_of_nonneg_left shrink (nonneg i ω)))
  simpa [m] using diff.add (hl.comp hm)

/-- A consistent stationary estimator has the Gaussian inverse-curvature limit
under the iid score assumptions and local Hessian law of large numbers. -/
theorem likelihoodLimit (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (est : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (mest : ∀ n, AEMeasurable (est n) P)
    (h : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → Ω → ℝ)
    (radius : ℝ) (positive : 0 < radius)
    (consistent : TendstoInMeasure P est atTop (fun _ => target))
    (LL : ∀ᵐ ω ∂P, ∀ i x, ‖x-target‖ ≤ radius →
      ‖h i ω x - h i ω target‖ ≤ L i ω * ‖x-target‖)
    (nonneg : ∀ i ω, 0 ≤ L i ω)
    (hc : ∀ i ω, Continuous (h i ω))
    (hi : Integrable (fun ω => h 0 ω target) P) (li : Integrable (L 0) P)
    (hind : ∀ s t, s ≠ t → IndepFun (fun ω => h s ω target) (fun ω => h t ω target) P)
    (lind : ∀ s t, s ≠ t → IndepFun (L s) (L t) P)
    (hd : ∀ t, IdentDistrib (fun ω => h t ω target) (fun ω => h 0 ω target) P P)
    (ld : ∀ t, IdentDistrib (L t) (L 0) P P)
    (J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ)
    (population : (∫ ω, h 0 ω target ∂P) = ↑J)
    (gradient : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (fit : ∀ n, ∀ᵐ ω ∂P, gradient n ω (est n ω) = 0)
    (derivative : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasFDerivAt (gradient n ω) ((n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (target+t • (est n ω-target)))
        (target+t • (est n ω-target)))
    (hm : ∀ n : ℕ, AEMeasurable (fun ω => ∫ t in (0:ℝ)..1,
      (n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (target+t • (est n ω-target))) P)
    (him : ∀ n : ℕ, AEMeasurable (fun ω => Ring.inverse (∫ t in (0:ℝ)..1,
      (n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (target+t • (est n ω-target)))) P)
    (sample : ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt n • (-gradient n ω target) =
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop (fun z => (Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) z)
      (fun _ => P) (multivariateGaussian 0 S) := by
  have ll := curvatureLLN h L est target radius positive consistent LL nonneg hc hi li hind lind hd ld
    (fun n => (hm n).aestronglyMeasurable)
  rw [population] at ll
  apply iidLikelihoodRoot P X hx centered indep ident S psd covar _ J ll hm him est target mest
    gradient (fun (n : ℕ) ω t => (n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (target+t • (est n ω-target))) fit derivative _ (fun _ => Filter.Eventually.of_forall fun _ => rfl) sample
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  have c : ContinuousOn (fun t : ℝ => ∑ i ∈ range n, h i ω (target+t • (est n ω-target))) (Set.uIcc 0 1) :=
    continuousOn_finsetSum _ fun i _ =>
      ((hc i ω).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  exact (continuousOn_const (c := (n:ℝ)⁻¹)).smul c

private theorem iidWhitenedMoments (m : ℕ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hx : MemLp (X 0) 2 P) (center : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (cov : ∀ t : EuclideanSpace ℝ (Fin m), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (H : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (white : ∀ t, (H.adjoint t) ⬝ᵥ S *ᵥ (H.adjoint t) = t ⬝ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, H (X i ω))
      atTop id (fun _ => P) (stdGaussian _) := by
  have hc : ∫ ω, H (X 0 ω) ∂P = 0 := by
    rw [H.integral_comp_comm (hx.integrable (by norm_num)), center, map_zero]
  have whitened := iidScore P (fun i => H ∘ X i) (H.comp_memLp' hx) hc
    (ind.comp (fun _ => H) (fun _ => H.continuous.measurable))
    (fun i => (ident i).comp H.continuous.measurable) 1 Matrix.PosSemidef.one
    (fun t => by simpa only [Function.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      Matrix.one_mulVec] using (cov (H.adjoint t)).trans (white t))
  simpa only [multivariateGaussian_zero_one, Function.comp_apply] using whitened

/-- Chapter 5. For iid raw moments, a fixed map whitening their covariance
gives the standard Gaussian moment limit. The minimized squared distance
to a consistent fitted moment space then has the overidentification law. -/
theorem iidWhitenedJ (m : ℕ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hx : MemLp (X 0) 2 P) (center : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (cov : ∀ t : EuclideanSpace ℝ (Fin m), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (H : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (white : ∀ t, (H.adjoint t) ⬝ᵥ S *ᵥ (H.adjoint t) = t ⬝ᵥ t)
    (V : ℕ → Ω → Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (consistent : TendstoInMeasure P (fun n ω => (V n ω).starProjection) atTop
      (fun _ => U.starProjection))
    (meas : ∀ n, AEMeasurable (fun ω => (V n ω).starProjection) P) :
    TendstoInDistribution (fun (n : ℕ) ω => (⨅ v : V n ω,
      ‖(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, H (X i ω) - v‖)^2)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare (Module.finrank ℝ Uᗮ)) := by
  exact EconometricsGuide.ChowLaw.feasibleOveridentification P m _ V U
    (iidWhitenedMoments P m X hx center ind ident S cov H white) consistent meas

/-- Feasible J with a same-sample estimated whitening operator and estimated
fitted moment space. Both may be dependent on the iid raw score. -/
theorem iidEstimatedWhiteningJ (m : ℕ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hx : MemLp (X 0) 2 P) (center : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (cov : ∀ t : EuclideanSpace ℝ (Fin m), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (H : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (white : ∀ t, (H.toContinuousLinearMap.adjoint t) ⬝ᵥ S *ᵥ (H.toContinuousLinearMap.adjoint t) = t ⬝ᵥ t)
    (B : ℕ → Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (stable : TendstoInMeasure P B atTop (fun _ => H.toContinuousLinearMap))
    (mB : ∀ n, AEMeasurable (B n) P)
    (V : ℕ → Ω → Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (consistent : TendstoInMeasure P (fun n ω => (V n ω).starProjection) atTop
      (fun _ => U.starProjection))
    (meas : ∀ n, AEMeasurable (fun ω => (V n ω).starProjection) P) :
    TendstoInDistribution (fun (n : ℕ) ω => (⨅ v : V n ω,
      ‖B n ω ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) - v‖)^2)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare (Module.finrank ℝ Uᗮ)) := by
  have oracle := iidWhitenedMoments P m X hx center ind ident S cov H.toContinuousLinearMap white
  have feasible := oracle.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin m) ×
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) => p.2 (H.symm p.1))
    (by fun_prop) stable mB
  apply EconometricsGuide.ChowLaw.feasibleOveridentification P m _ V U _ consistent meas
  simpa [map_sum, map_smul, id_def] using! feasible


open EconometricsGuide.FeasibleGLS
open scoped Matrix Matrix.Norms.Elementwise

/-- Feasible linear J in raw moment coordinates. Only the population
limit is whitened to identify its law. The statistic itself uses the
sample Jacobian and weight in its quadratic form. -/
theorem feasibleRawJ {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (q k : ℕ) (score : ℕ → Ω → Fin q → ℝ) (Z : Ω' → Fin q → ℝ)
    (clt : TendstoInDistribution score atTop Z (fun _ => P) Q)
    (D : Matrix (Fin q) (Fin k) ℝ) (H : Matrix (Fin q) (Fin q) ℝ)
    (rank : ((H * D)ᵀ * (H * D)).det ≠ 0)
    (normal : HasLaw (fun ω => WithLp.toLp 2 (H *ᵥ Z ω)) (stdGaussian _) Q)
    (fit : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ)
    (cons : TendstoInMeasure P fit atTop (fun _ => (D,Hᵀ * H)))
    (meas : ∀ n, AEStronglyMeasurable (fun ω => jMatrix (fit n ω).1 (fit n ω).2) P) :
    TendstoInDistribution (fun n ω => score n ω ⬝ᵥ (jMatrix (fit n ω).1 (fit n ω).2 *ᵥ score n ω))
      atTop id (fun _ => P)
      (EconometricsGuide.Wald.chiSquare (Module.finrank ℝ (Matrix.toLpLin 2 2 (H * D)).rangeᗮ)) := by
  let U := (Matrix.toLpLin 2 2 (H * D)).range
  have r : (Dᵀ * (Hᵀ * H) * D).det ≠ 0 := by
    simpa only [transpose_mul, Matrix.mul_assoc] using rank
  have lim := feasibleJQuadraticLimit P Q q k score Z clt D _ r fit cons meas
  have law := (EconometricsGuide.ChowLaw.overidentificationLaw U).comp normal
  have eqn (ω : Ω') : Z ω ⬝ᵥ (jMatrix D (Hᵀ * H) *ᵥ Z ω) =
      ‖WithLp.toLp 2 (H *ᵥ Z ω) - U.starProjection (WithLp.toLp 2 (H *ᵥ Z ω))‖^2 := by
    rw [jWhitenedResidual, whitenedJacobianProjection _ (isUnit_iff_ne_zero.mpr rank),
      sub_mulVec, one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have nullLaw : HasLaw (fun ω => Z ω ⬝ᵥ (jMatrix D (Hᵀ * H) *ᵥ Z ω))
      (EconometricsGuide.Wald.chiSquare (Module.finrank ℝ Uᗮ)) Q :=
    law.congr (Filter.Eventually.of_forall eqn)
  refine ⟨lim.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert lim.tendsto using 1
  simp [nullLaw.map_eq, U]

/-- With iid centered square-integrable moment contributions, a population
whitening equivalence transports the standard score CLT back to the raw
coordinates of the sample J statistic. -/
theorem iidRawJ (q k : ℕ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin q))
    (hx : MemLp (X 0) 2 P) (center : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin q) (Fin q) ℝ)
    (cov : ∀ t : EuclideanSpace ℝ (Fin q), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (L : EuclideanSpace ℝ (Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin q))
    (white : ∀ t, (L.toContinuousLinearMap.adjoint t) ⬝ᵥ S *ᵥ
      (L.toContinuousLinearMap.adjoint t) = t ⬝ᵥ t)
    (D : Matrix (Fin q) (Fin k) ℝ) :
    let H := (Matrix.toLpLin 2 2).symm L.toLinearMap
    let score := fun (n : ℕ) ω => ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω).ofLp
    ∀ (rank : ((H * D)ᵀ * (H * D)).det ≠ 0)
      (fit : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ),
      TendstoInMeasure P fit atTop (fun _ => (D,Hᵀ * H)) →
      (∀ n, AEStronglyMeasurable (fun ω => jMatrix (fit n ω).1 (fit n ω).2) P) →
      TendstoInDistribution (fun n ω => score n ω ⬝ᵥ (jMatrix (fit n ω).1 (fit n ω).2 *ᵥ score n ω))
        atTop id (fun _ => P)
        (EconometricsGuide.Wald.chiSquare (Module.finrank ℝ (Matrix.toLpLin 2 2 (H * D)).rangeᗮ)) := by
  intro H score rank fit cons meas
  let Z := fun z : EuclideanSpace ℝ (Fin q) => (L.symm z).ofLp
  have oracle := iidWhitenedMoments P q X hx center ind ident S cov L.toContinuousLinearMap white
  have raw := oracle.continuous_comp (g := Z) (by dsimp [Z]; fun_prop)
  apply feasibleRawJ P (stdGaussian _) q k score Z _ D H rank _ fit cons meas
  · simpa [score,Z,Function.comp_def,map_smul,map_sum,id_def] using! raw
  · have eqn (z : EuclideanSpace ℝ (Fin q)) : WithLp.toLp 2 (H *ᵥ Z z) = z := by
      change Matrix.toLpLin 2 2 H (L.symm z) = z
      simp [H]
    simpa [eqn] using (show HasLaw id (stdGaussian (EuclideanSpace ℝ (Fin q))) (stdGaussian _) from
      ⟨aemeasurable_id, Measure.map_id⟩)

/-- Two-step linear IV-GMM J test with the actual empirical Jacobian and
inverse residual moment covariance. δ is the first-step coefficient error. -/
theorem residualWeightedJ {T : Type*} [MeasurableSpace T] (q k : ℕ)
    (X : ℕ → Ω → T) (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (z : T → EuclideanSpace ℝ (Fin q)) (x : T → EuclideanSpace ℝ (Fin k)) (u : T → ℝ)
    (mz : Measurable z) (mx : Measurable x) (mu : Measurable u)
    (δ : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (md : ∀ n, AEMeasurable (δ n) P)
    (first : TendstoInMeasure P δ atTop (fun _ => 0))
    (L : EuclideanSpace ℝ (Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin q)) :
    let f := fun t => u t • z t
    let g := fun (i : Fin q) (j : Fin k) t => z t i * x t j
    let w := fun (i j : Fin q) t => z t i * z t j
    let D := Matrix.of fun i j => ∫ ω, g i j (X 0 ω) ∂P
    let S := Matrix.of fun i j => ∫ ω, w i j (X 0 ω)*u (X 0 ω)^2 ∂P
    let H := (Matrix.toLpLin 2 2).symm L.toLinearMap
    let A := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ Finset.range n,
      w i j (X t ω)*(u (X t ω)-⟪x (X t ω),δ n ω⟫)^2)/n
    let G := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ Finset.range n, g i j (X t ω))/n
    let s := fun (n : ℕ) ω => ((Real.sqrt n)⁻¹ • ∑ t ∈ Finset.range n, f (X t ω)).ofLp
    MemLp (f ∘ X 0) 2 P → (∫ ω, f (X 0 ω) ∂P) = 0 →
    (∀ t : EuclideanSpace ℝ (Fin q), Var[fun ω => ⟪f (X 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t) →
    (∀ t, (L.toContinuousLinearMap.adjoint t) ⬝ᵥ S *ᵥ (L.toContinuousLinearMap.adjoint t) = t ⬝ᵥ t) →
    S.det ≠ 0 → Hᵀ * H = S⁻¹ → ((H * D)ᵀ * (H * D)).det ≠ 0 →
    (∀ i j, Integrable (g i j ∘ X 0) P) →
    (∀ i j, Integrable (fun ω => w i j (X 0 ω)*u (X 0 ω)^2) P) →
    (∀ i j, Integrable (fun ω => |w i j (X 0 ω)| * |u (X 0 ω)| * ‖x (X 0 ω)‖) P) →
    (∀ i j, Integrable (fun ω => |w i j (X 0 ω)| * ‖x (X 0 ω)‖^2) P) →
    (∀ n, AEStronglyMeasurable (fun ω => (A n ω)⁻¹) P) →
    (∀ n, AEStronglyMeasurable (fun ω => jMatrix (G n ω) (A n ω)⁻¹) P) →
    TendstoInDistribution (fun n ω => s n ω ⬝ᵥ (jMatrix (G n ω) (A n ω)⁻¹ *ᵥ s n ω))
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare
        (Module.finrank ℝ (Matrix.toLpLin 2 2 (H * D)).rangeᗮ)) := by
  intro f g w D S H A G s h2 center cov white det factor rank ig ia ib ic mi mj
  have mf : Measurable f := mu.smul mz
  have pair := fun i j (h : i ≠ j) => ind.indepFun h
  have entries (i j) := gmmVectorResidualCovariance P X pair ident k (w i j) u x
    (by unfold w; fun_prop) mu mx (ia i j) (ib i j) (ic i j) δ first md
  have fit := gmmJointFit P X pair ident q k g (by intro i j; unfold g; fun_prop)
    ig A S det entries mi
  apply iidRawJ P q k (fun n => f ∘ X n) h2 center (ind.comp (fun _ => f) (fun _ => mf))
    (fun n => (ident n).comp mf) S cov L white D rank (fun n ω => (G n ω,(A n ω)⁻¹)) _ mj
  change TendstoInMeasure P _ atTop (fun _ => (D,Hᵀ * H))
  rw [factor]
  exact fit

/-- The Jacobian at a consistent estimate and its average along the
target-to-estimate segment converge jointly under a local integrable
Lipschitz envelope. F can be a finite rectangular matrix space. -/
theorem gmmJacobianLLN {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    (h : ℕ → Ω → E → F) (L : ℕ → Ω → ℝ) (est : ℕ → Ω → E) (θ : E)
    (radius : ℝ) (positive : 0 < radius)
    (consistent : TendstoInMeasure μ est atTop (fun _ => θ))
    (LL : ∀ᵐ ω ∂μ, ∀ i x, ‖x-θ‖ ≤ radius →
      ‖h i ω x - h i ω θ‖ ≤ L i ω * ‖x-θ‖)
    (nonneg : ∀ i ω, 0 ≤ L i ω)
    (cont : ∀ i ω, Continuous (h i ω))
    (hi : Integrable (fun ω => h 0 ω θ) μ) (li : Integrable (L 0) μ)
    (hind : ∀ s t, s ≠ t → IndepFun (fun ω => h s ω θ) (fun ω => h t ω θ) μ)
    (lind : ∀ s t, s ≠ t → IndepFun (L s) (L t) μ)
    (hd : ∀ t, IdentDistrib (fun ω => h t ω θ) (fun ω => h 0 ω θ) μ μ)
    (ld : ∀ t, IdentDistrib (L t) (L 0) μ μ)
    (meas : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
      ((n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (est n ω),
       ∫ t in (0:ℝ)..1, (n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (θ+t • (est n ω-θ)))) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (est n ω),
       ∫ t in (0:ℝ)..1, (n:ℝ)⁻¹ • ∑ i ∈ range n, h i ω (θ+t • (est n ω-θ))))
      atTop (fun _ => (∫ w, h 0 w θ ∂μ, ∫ w, h 0 w θ ∂μ)) := by
  have lawH := strong_law_ae (fun i ω => h i ω θ) hi (fun s t h => hind s t h) hd
  have lawL := strong_law_ae_real L li (fun s t h => lind s t h) ld
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro s hs
  obtain ⟨b,hb,subseq⟩ := (consistent.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨b,hb,?_⟩
  let m := s ∘ b
  have hm := (hs.comp hb).tendsto_atTop
  filter_upwards [subseq,lawH,lawL,LL] with ω e hl ll lip
  have gap : Tendsto (fun j => ‖est (m j) ω-θ‖) atTop (𝓝 0) := by
    simpa [m] using (e.sub_const θ).norm
  have bound := (ll.comp hm).mul gap
  rw [mul_zero] at bound
  have small := gap.eventually_lt_const positive
  have diff : Tendsto (fun j => (∫ t in (0:ℝ)..1, (m j:ℝ)⁻¹ • ∑ i ∈ range (m j), h i ω (θ+t • (est (m j) ω-θ))) -
      (m j:ℝ)⁻¹ • ∑ i ∈ range (m j), h i ω θ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ bound
    filter_upwards [small] with j near
    apply le_trans _ (le_refl _)
    simpa only [zero_smul,add_zero,Real.norm_eq_abs, m, Function.comp_apply] using
      curvatureBound (fun i t => h i ω (θ+t • (est (m j) ω-θ))) (fun i => L i ω) (m j) ‖est (m j) ω-θ‖
        (fun i _ => ((cont i ω).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
        (by
          intro i _ t ht
          have t01 : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
          have shrink : ‖(θ+t • (est (m j) ω-θ))-θ‖ ≤ ‖est (m j) ω-θ‖ := by
            rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t01.1]
            exact mul_le_of_le_one_left (norm_nonneg _) t01.2
          simpa using (lip i _ (shrink.trans near.le)).trans
            (mul_le_mul_of_nonneg_left shrink (nonneg i ω)))
  have endpoint : Tendsto (fun j => (m j:ℝ)⁻¹ • ∑ i ∈ range (m j), h i ω (est (m j) ω) -
      (m j:ℝ)⁻¹ • ∑ i ∈ range (m j), h i ω θ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ bound
    filter_upwards [small] with j near
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc
      _ ≤ (m j:ℝ)⁻¹ * ∑ i ∈ range (m j), L i ω * ‖est (m j) ω-θ‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => lip i _ near.le)
      _ = _ := by rw [← Finset.sum_mul]; dsimp [m,Function.comp_def]; ring
  simpa [m,Function.comp_def] using (endpoint.add (hl.comp hm)).prodMk_nhds (diff.add (hl.comp hm))

/-- Nonlinear GMM with iid moment contributions, a consistent weight and
the joint Jacobian law. Stationarity and the segment expansion apply to
the scaled fitted moment and scaled coefficient error. -/
theorem iidNonlinearGmm (q k : ℕ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin q))
    (hx : MemLp (X 0) 2 P) (center : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin q) (Fin q) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin q), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (D : Matrix (Fin q) (Fin k) ℝ) (rank : (Dᵀ*S⁻¹*D).det ≠ 0)
    (J B : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ) (W : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ)
    (jac : TendstoInMeasure P (fun n ω => (J n ω,B n ω)) atTop (fun _ => (D,D)))
    (weight : TendstoInMeasure P W atTop (fun _ => S⁻¹))
    (θ : Fin k → ℝ) (est : ℕ → Ω → Fin k → ℝ) (mfit : ℕ → Ω → Fin q → ℝ) :
    let fit := fun n ω => (J n ω,B n ω,W n ω)
    let err := fun (n : ℕ) ω => Real.sqrt n • (est n ω - θ)
    let score := fun (n : ℕ) ω => ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω).ofLp
    let A := fun n ω => (J n ω)ᵀ * W n ω
    (∀ n, AEStronglyMeasurable (fit n) P) →
    (∀ n, AEStronglyMeasurable (fun ω => (((A n ω * B n ω)⁻¹ * A n ω) : Fin k → Fin q → ℝ)) P) →
    (∀ n, AEMeasurable (err n) P) →
    (∀ n, ∀ᵐ ω ∂P, mfit n ω = score n ω + B n ω *ᵥ err n ω ∧
      A n ω *ᵥ mfit n ω = 0) →
    TendstoInDistribution err atTop (fun z : EuclideanSpace ℝ (Fin q) =>
      -(gmmMap D S⁻¹ *ᵥ z.ofLp)) (fun _ => P) (multivariateGaussian 0 S) := by
  intro fit err score A mf ma me eqn
  have joint : TendstoInMeasure P fit atTop (fun _ => (D,D,S⁻¹)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff mf).2
    intro ns hn
    obtain ⟨js,hj,h⟩ := (jac.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ls,hl,w⟩ := (weight.comp (hn.comp hj).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨js ∘ ls,hj.comp hl,?_⟩
    filter_upwards [h,w] with ω hω wω
    have both := hω.comp hl.tendsto_atTop
    exact (continuous_fst.continuousAt.tendsto.comp both).prodMk_nhds ((continuous_snd.continuousAt.tendsto.comp both).prodMk_nhds wω)
  have clt := (iidScore P X hx center ind ident S psd cov).continuous_comp
    (g := fun z => z.ofLp) (by fun_prop)
  let proxy := fun n ω => -(((A n ω * B n ω)⁻¹ * A n ω) *ᵥ score n ω)
  have law := nonlinearGmmLimit P (multivariateGaussian 0 S) q k score _ clt D S⁻¹ rank
    fit joint proxy ma (fun _ => Filter.Eventually.of_forall fun _ => rfl)
  apply tendstoInDistribution_of_tendstoInMeasure_sub err _ law _ me
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((me n).sub (law.forall_aemeasurable n)).aestronglyMeasurable)).2
  intro ns hn
  obtain ⟨js,hj,ha⟩ := (joint.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js,hj,?_⟩
  filter_upwards [ha, ae_all_iff.2 eqn] with ω hω equations
  let detGram := fun p : Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ =>
    (p.1ᵀ * p.2.2 * p.2.1).det
  have continuousDet : Continuous detGram := by dsimp [detGram]; fun_prop
  have nonzero := (continuousDet.continuousAt.tendsto.comp hω).eventually
    (isOpen_ne.mem_nhds (show detGram (D,D,S⁻¹) ≠ 0 from rank))
  apply tendsto_const_nhds.congr'
  filter_upwards [nonzero] with r hr
  let n := ns (js r)
  have unit : IsUnit (A n ω * B n ω).det := isUnit_iff_ne_zero.mpr hr
  obtain ⟨expansion,stationary⟩ := equations n
  change 0 = err n ω - proxy n ω
  symm
  apply sub_eq_zero.mpr
  rw [expansion,mulVec_add,mulVec_mulVec] at stationary
  have balance : (A n ω * B n ω) *ᵥ err n ω = -(A n ω *ᵥ score n ω) := by
    rw [eq_neg_iff_add_eq_zero,add_comm]; exact stationary
  have sol := congrArg (fun v => (A n ω * B n ω)⁻¹ *ᵥ v) balance
  simpa only [fit,A,mulVec_neg,mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,one_mulVec] using sol

/-- Chapter 6. Joint law of the two scaled coefficient errors under
iid stacked score contributions and consistent linearization matrices.
The first block is the probit score, the second is the selected-outcome
score. B includes the Mills coefficient and the derivative of the column. -/
theorem heckmanJointLimit (p k : ℕ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin p ⊕ Fin k))
    (hx : MemLp (X 0) 2 P) (center : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin p ⊕ Fin k), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (fit : ℕ → Ω → (Fin p → Fin p → ℝ) × (Fin k → Fin k → ℝ) × (Fin k → Fin p → ℝ))
    (A : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin p) ℝ)
    (consistent : TendstoInMeasure P fit atTop (fun _ => (A,H,B)))
    (meas : ∀ n, AEMeasurable (fit n) P)
    (first : ℕ → Ω → Fin p → ℝ) (second : ℕ → Ω → Fin k → ℝ) :
    let score := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω
    (∀ n, ∀ᵐ ω ∂P, first n ω = (fit n ω).1 *ᵥ (fun j => score n ω (.inl j)) ∧
      second n ω = (fit n ω).2.1 *ᵥ ((fun j => score n ω (.inr j)) - (fit n ω).2.2 *ᵥ first n ω)) →
    TendstoInDistribution (fun n ω => (first n ω,second n ω)) atTop
      (fun z : EuclideanSpace ℝ (Fin p ⊕ Fin k) =>
        let g := A *ᵥ (fun j => z (.inl j))
        (g,H *ᵥ ((fun j => z (.inr j)) - B *ᵥ g))) (fun _ => P) (multivariateGaussian 0 S) := by
  intro score eqn
  let transform := fun u : EuclideanSpace ℝ (Fin p ⊕ Fin k) ×
      ((Fin p → Fin p → ℝ) × (Fin k → Fin k → ℝ) × (Fin k → Fin p → ℝ)) =>
    let g := u.2.1 *ᵥ (fun j => u.1 (.inl j))
    (g, u.2.2.1 *ᵥ ((fun j => u.1 (.inr j)) - u.2.2.2 *ᵥ g))
  have law := (iidScore P X hx center ind ident S psd cov).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := transform) (by dsimp [transform]; fun_prop) consistent meas
  apply law.congr _ (.of_forall fun _ => rfl)
  intro n
  filter_upwards [eqn n] with ω h
  exact Prod.ext h.1.symm (by simpa only [h.1] using h.2.symm)

/-- Chapter 7. Ordered-response likelihood inference with random covariates.
The three category gradients are the lower cumulative gradient, the difference
of cumulative gradients, and the negative upper gradient. Conditional category
averaging supplies the first and second score moments. The integrated Hessian
must converge to a nonsingular operator on the normalized parameter space. -/
theorem orderedLikelihoodRoot (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (p : Ω → Fin 3 → ℝ) (pos : ∀ ω j, 0 < p ω j)
    (lower upper : Ω → EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef) :
    let d := fun ω => ![lower ω, upper ω-lower ω, -upper ω]
    let q := fun ω j => (p ω j)⁻¹ • d ω j
    (∫ ω, X 0 ω ∂P = ∫ ω, ∑ j, p ω j • q ω j ∂P) →
    (∀ t : EuclideanSpace ℝ ι, (∫ ω, ⟪X 0 ω,t⟫^2 ∂P) =
      ∫ ω, ∑ j, p ω j * ⟪q ω j,t⟫^2 ∂P) →
    (∀ t : EuclideanSpace ℝ ι, (∫ ω, ∑ j, ⟪d ω j,t⟫^2 / p ω j ∂P) = t ⬝ᵥ S *ᵥ t) →
    ∀ (H : ℕ → Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ)
    (hH : TendstoInMeasure P H atTop (fun _ => ↑J))
    (hm : ∀ n, AEMeasurable (H n) P)
    (him : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P)
    (est : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (mest : ∀ n, AEMeasurable (est n) P)
    (gradient : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (pathH : ℕ → Ω → ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (fit : ∀ n, ∀ᵐ ω ∂P, gradient n ω (est n ω) = 0)
    (derivative : ∀ n, ∀ᵐ ω ∂P, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasFDerivAt (gradient n ω) (pathH n ω t) (target + t • (est n ω - target)))
    (cont : ∀ n, ∀ᵐ ω ∂P, ContinuousOn (pathH n ω) (Set.uIcc (0 : ℝ) 1))
    (average : ∀ n, ∀ᵐ ω ∂P, H n ω = ∫ t in (0 : ℝ)..1, pathH n ω t)
    (sample : ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt n • (-gradient n ω target) =
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω),
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop (fun z => (Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) z)
      (fun _ => P) (multivariateGaussian 0 S) := by
  intro d q mean moment info H J hH hm him est target mest gradient pathH fit derivative cont average sample
  have center : ∫ ω, X 0 ω ∂P = 0 := by
    rw [mean]
    have zero (ω) : ∑ j, p ω j • q ω j = 0 := by
      simp [q,smul_smul,(pos _ _).ne',Fin.sum_univ_succ,d]
      abel
    simp [zero]
  apply iidLikelihoodRoot P X hx center indep ident S psd _ H J hH hm him est target mest
    gradient pathH fit derivative cont average sample
  intro t
  have scalar : (∫ ω, ⟪X 0 ω,t⟫ ∂P) = 0 := by
    calc
      _ = ∫ ω, (innerSL ℝ t) (X 0 ω) ∂P := integral_congr_ae (.of_forall fun ω => real_inner_comm _ _)
      _ = (innerSL ℝ t) (∫ ω, X 0 ω ∂P) := (innerSL ℝ t).integral_comp_comm (hx.integrable (by norm_num))
      _ = 0 := by rw [center,map_zero]
  have meas : AEMeasurable (fun ω => ⟪X 0 ω,t⟫) P := by
    have := hx.aestronglyMeasurable.aemeasurable
    fun_prop
  rw [variance_of_integral_eq_zero meas scalar, moment, ← info]
  apply integral_congr_ae
  filter_upwards with ω
  apply Finset.sum_congr rfl
  intro j _
  simp [q,real_inner_smul_left]
  field_simp [(pos ω j).ne']

/-- Robust Poisson quasi-likelihood inference. The Gaussian score covariance
uses the squared count residual in each regressor direction. The limit of the
integrated curvature may differ from the score covariance. -/
theorem poissonQuasiLikelihoodRoot (Y η : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef) :
    let r := fun i ω => Y i ω - Real.exp (η i ω)
    let X := fun i ω => r i ω • x i ω
    MemLp (X 0) 2 P → (∫ ω, X 0 ω ∂P) = 0 →
    iIndepFun X P → (∀ i, IdentDistrib (X i) (X 0) P P) →
    (∀ t : EuclideanSpace ℝ ι, (∫ ω, (r 0 ω)^2 * ⟪x 0 ω,t⟫^2 ∂P) = t ⬝ᵥ S *ᵥ t) →
    ∀ (H : ℕ → Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ)
    (hH : TendstoInMeasure P H atTop (fun _ => ↑J))
    (hm : ∀ n, AEMeasurable (H n) P)
    (him : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P)
    (est : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (mest : ∀ n, AEMeasurable (est n) P)
    (gradient : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (pathH : ℕ → Ω → ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (fit : ∀ n, ∀ᵐ ω ∂P, gradient n ω (est n ω) = 0)
    (derivative : ∀ n, ∀ᵐ ω ∂P, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasFDerivAt (gradient n ω) (pathH n ω t) (target + t • (est n ω - target)))
    (cont : ∀ n, ∀ᵐ ω ∂P, ContinuousOn (pathH n ω) (Set.uIcc (0 : ℝ) 1))
    (average : ∀ n, ∀ᵐ ω ∂P, H n ω = ∫ t in (0 : ℝ)..1, pathH n ω t)
    (sample : ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt n • (-gradient n ω target) =
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω),
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop (fun z => (Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) z)
      (fun _ => P) (multivariateGaussian 0 S) := by
  intro r X hx center ind ident moment H J hH hm him est target mest gradient pathH fit derivative cont average sample
  apply iidLikelihoodRoot P X hx center ind ident S psd _ H J hH hm him est target mest
    gradient pathH fit derivative cont average sample
  intro t
  have scalar : (∫ ω, ⟪X 0 ω,t⟫ ∂P) = 0 := by
    calc
      _ = ∫ ω, (innerSL ℝ t) (X 0 ω) ∂P := integral_congr_ae (.of_forall fun ω => real_inner_comm _ _)
      _ = (innerSL ℝ t) (∫ ω, X 0 ω ∂P) := (innerSL ℝ t).integral_comp_comm (hx.integrable (by norm_num))
      _ = 0 := by rw [center,map_zero]
  have meas : AEMeasurable (fun ω => ⟪X 0 ω,t⟫) P := by
    have := hx.aestronglyMeasurable.aemeasurable
    fun_prop
  rw [variance_of_integral_eq_zero meas scalar, ← moment]
  simp [X,real_inner_smul_left,mul_pow]

/-- Scaled error recursion for a finite product of survival factors. -/
noncomputable def kmLinear (h f z : ι → ℝ) : List ι → ℝ
  | [] => 0
  | j :: js => (1-f j)*kmLinear h f z js - z j*(js.map (fun i => 1-h i)).prod

private theorem kmLinearExact (h f z : ι → ℝ) (q : ℝ) (eqn : ∀ j, q*(f j-h j) = z j)
    (js : List ι) : kmLinear h f z js =
      q*((js.map (fun j => 1-f j)).prod-(js.map (fun j => 1-h j)).prod) := by
  induction js with
  | nil => simp [kmLinear]
  | cons j js ih => simp only [kmLinear,List.map_cons,List.prod_cons,ih,← eqn]; ring

/-- Fixed-grid product-limit inference. The inputs are the subject-level
centered hazard increments and consistent fitted hazards and inverse risk
proportions. The exact ratio representation also holds on an empty sample
risk set if its hazard is extended by the population hazard there. -/
theorem kaplanMeierLimitEventually (js : List ι) (h riskInv : ι → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (hx : MemLp (X 0) 2 P)
    (center : ∫ ω, X 0 ω ∂P = 0) (ind : iIndepFun X P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (fit : ℕ → Ω → (ι → ℝ) × (ι → ℝ))
    (consistent : TendstoInMeasure P fit atTop (fun _ => (h,riskInv)))
    (meas : ∀ n, AEMeasurable (fit n) P) :
    let score := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω
    (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ j, Real.sqrt n*((fit n ω).1 j-h j) = (fit n ω).2 j*score n ω j) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*
      ((js.map (fun j => 1-(fit n ω).1 j)).prod-(js.map (fun j => 1-h j)).prod))
      atTop (fun z : EuclideanSpace ℝ ι => kmLinear h h (fun j => riskInv j*z j) js)
      (fun _ => P) (multivariateGaussian 0 S) := by
  intro score eqn
  let g := fun (l : List ι) (u : EuclideanSpace ℝ ι × ((ι → ℝ) × (ι → ℝ))) =>
    kmLinear h u.2.1 (fun j => u.2.2 j*u.1 j) l
  have ct (l : List ι) : Continuous (g l) := by
    induction l with
    | nil => exact continuous_const
    | cons j l ih =>
      change Continuous (fun u => (1-u.2.1 j)*g l u - (u.2.2 j*u.1 j)*_)
      fun_prop
  have law := (iidScore P X hx center ind ident S psd cov).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := g js) (ct js) consistent meas
  let fitted := fun (n : ℕ) ω => Real.sqrt n*
    ((js.map (fun j => 1-(fit n ω).1 j)).prod-(js.map (fun j => 1-h j)).prod)
  let approx := fun (n : ℕ) ω => g js (score n ω,fit n ω)
  have mf n : AEMeasurable (fitted n) P := by
    have prodMeas (l : List ι) : AEMeasurable (fun ω => (l.map (fun j => 1-(fit n ω).1 j)).prod) P := by
      induction l with
      | nil => exact aemeasurable_const
      | cons j l ih =>
        simp only [List.map_cons,List.prod_cons]
        exact (aemeasurable_const.sub ((measurable_pi_apply j).comp_aemeasurable (meas n).fst)).mul ih
    exact ((prodMeas js).sub_const _).const_mul _
  have md n : AEMeasurable (fun ω => fitted n ω - approx n ω) P :=
    (mf n).sub (law.forall_aemeasurable n)
  have small : TendstoInMeasure P (fun n ω => fitted n ω - approx n ω) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae fun n => (md n).aestronglyMeasurable
    filter_upwards [eqn] with ω hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n he
    have eqn' : approx n ω = fitted n ω := kmLinearExact _ _ _ _ he js
    simp [eqn']
  apply (law.add_of_tendstoInMeasure_const small md).congr _ (.of_forall fun _ => add_zero _)
  intro n
  exact .of_forall fun ω => show approx n ω + (fitted n ω - approx n ω) = fitted n ω by ring

/-- Specialization to a score representation holding almost surely at every sample size. -/
theorem kaplanMeierLimit (js : List ι) (h riskInv : ι → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (hx : MemLp (X 0) 2 P)
    (center : ∫ ω, X 0 ω ∂P = 0) (ind : iIndepFun X P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (fit : ℕ → Ω → (ι → ℝ) × (ι → ℝ))
    (consistent : TendstoInMeasure P fit atTop (fun _ => (h,riskInv)))
    (meas : ∀ n, AEMeasurable (fit n) P) :
    let score := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω
    (∀ n : ℕ, ∀ᵐ ω ∂P, ∀ j, Real.sqrt n*((fit n ω).1 j-h j) = (fit n ω).2 j*score n ω j) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*
      ((js.map (fun j => 1-(fit n ω).1 j)).prod-(js.map (fun j => 1-h j)).prod))
      atTop (fun z : EuclideanSpace ℝ ι => kmLinear h h (fun j => riskInv j*z j) js)
      (fun _ => P) (multivariateGaussian 0 S) := by
  intro score eqn
  apply kaplanMeierLimitEventually P js h riskInv X hx center ind ident S psd cov fit consistent meas
  filter_upwards [ae_all_iff.mpr eqn] with ω hw
  exact .of_forall hw

private theorem kmLinearRelative (h z : ι → ℝ) (hh : ∀ j, h j < 1) (js : List ι) :
    kmLinear h h z js = -(js.map (fun j => 1-h j)).prod *
      (js.map (fun j => z j/(1-h j))).sum := by
  induction js with
  | nil => simp [kmLinear]
  | cons j js ih =>
    simp only [kmLinear,List.map_cons,List.prod_cons,List.sum_cons,ih]
    field_simp [(sub_pos.mpr (hh j)).ne']
    ring

/-- For one copy of each event date, the Gaussian linear form in the
finite-grid product-limit theorem has exactly the population Greenwood
variance. Risk is the population risk fraction, so this is the variance
on the square-root sample-size scale. -/
theorem kaplanMeierGreenwoodLaw (h r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hp : ∀ j, 0 ≤ h j) (hh : ∀ j, h j < 1) :
    let s := ∏ j, (1-h j)
    let D := Matrix.diagonal (fun j => r j*h j*(1-h j))
    HasLaw (fun z : EuclideanSpace ℝ ι =>
      kmLinear h h (fun j => (r j)⁻¹*z j) (Finset.univ : Finset ι).toList)
      (gaussianReal 0 (s^2 * ∑ j, h j/(r j*(1-h j))).toNNReal)
      (multivariateGaussian 0 D) := by
  intro s D
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) D
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j => -s/(r j*(1-h j)))
  have eqn : (fun z : EuclideanSpace ℝ ι =>
      kmLinear h h (fun j => (r j)⁻¹*z j) (Finset.univ : Finset ι).toList) = innerSL ℝ w := by
    funext z
    rw [kmLinearRelative _ _ hh,Finset.prod_map_toList,Finset.sum_map_toList,Finset.mul_sum]
    change _ = ⟪w,z⟫
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [w,s,Real.inner_apply,div_eq_mul_inv] <;> ring
  rw [eqn]
  have psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun j =>
    mul_nonneg (mul_nonneg (hr j).le (hp j)) (sub_pos.mpr (hh j)).le
  have mean : ∫ z, (innerSL ℝ w) z ∂G = 0 := by
    rw [(innerSL ℝ w).integral_comp_id_comm IsGaussian.integrable_id]
    simp [G]
  have var : Var[⇑(innerSL ℝ w); G] = w ⬝ᵥ D *ᵥ w := by
    change Var[fun z => ⟪w,z⟫; G] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian psd]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  have val : w ⬝ᵥ D *ᵥ w = s^2 * ∑ j, h j/(r j*(1-h j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [D,w,Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    field_simp [(hr j).ne',(sub_pos.mpr (hh j)).ne'] <;> ring
  refine ⟨by fun_prop, ?_⟩
  simpa only [mean,var,val] using IsGaussian.map_eq_gaussianReal (μ := G) (innerSL ℝ w)

/-- Cox partial likelihood with dependent event scores. Given a Gaussian
limit for the accumulated score and consistent nonsingular integrated
curvature, a stationary fit has the inverse-curvature Gaussian limit.
The score limit is an explicit stochastic hypothesis. -/
theorem coxPartialLikelihoodLimit (U : ℕ → Ω → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (score : TendstoInDistribution U atTop id (fun _ => P) (multivariateGaussian 0 S))
    (H : ℕ → Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ)
    (hH : TendstoInMeasure P H atTop (fun _ => ↑J))
    (hm : ∀ n, AEMeasurable (H n) P)
    (him : ∀ n, AEMeasurable (fun ω => Ring.inverse (H n ω)) P)
    (est : ℕ → Ω → EuclideanSpace ℝ ι) (target : EuclideanSpace ℝ ι)
    (mest : ∀ n, AEMeasurable (est n) P)
    (gradient : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (pathH : ℕ → Ω → ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (fit : ∀ n, ∀ᵐ ω ∂P, gradient n ω (est n ω) = 0)
    (derivative : ∀ n, ∀ᵐ ω ∂P, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasFDerivAt (gradient n ω) (pathH n ω t) (target + t • (est n ω - target)))
    (cont : ∀ n, ∀ᵐ ω ∂P, ContinuousOn (pathH n ω) (Set.uIcc (0 : ℝ) 1))
    (average : ∀ n, ∀ᵐ ω ∂P, H n ω = ∫ t in (0 : ℝ)..1, pathH n ω t)
    (sample : ∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt n • (-gradient n ω target) =
      U n ω) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (est n ω - target))
      atTop (fun z => (Ring.inverse (J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) z)
      (fun _ => P) (multivariateGaussian 0 S) := by
  apply accumulatedScoreRoot P U S score H J hH hm him est target mest
  intro n
  filter_upwards [fit n, derivative n, cont n, average n, sample n] with ω hf hd hc ha hs
  rw [map_smul, ha, likelihoodScoreEquation _ _ _ _ hf hd hc]
  exact hs

/-- A triangular array of deterministic linear scores of independent standard
Gaussian innovations has a joint Gaussian limit when its directional variances converge. -/
theorem gaussianInnovationArrayLimit
    (A : (n : ℕ) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (gram : ∀ t : EuclideanSpace ℝ ι, Tendsto
      (fun n => ‖(A n).adjoint t‖ ^ 2) atTop (𝓝 (t ⬝ᵥ S *ᵥ t))) :
    TendstoInDistribution (fun n => ⇑(A n)) atTop id
      (fun n => stdGaussian (EuclideanSpace ℝ (Fin n))) (multivariateGaussian 0 S) := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (A n).continuous.aemeasurable)
    aemeasurable_id
  intro t
  have law (n : ℕ) : charFun ((stdGaussian _).map (A n)) t =
      charFun (stdGaussian _) ((A n).adjoint t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [law, charFun_stdGaussian, Measure.map_id, charFun_multivariateGaussian psd,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  simpa [Function.comp_def, neg_div] using (Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp (gram t)).neg.div_const 2)

/-- For normalized deterministic score weights, entrywise convergence of
the row Gram matrix suffices for the joint Gaussian score limit. -/
theorem gaussianWeightMatrixLimit
    (W : (n : ℕ) → Matrix ι (Fin n) ℝ)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (gram : ∀ i j, Tendsto (fun n => (W n * (W n).transpose) i j) atTop (𝓝 (S i j))) :
    TendstoInDistribution (fun n => ⇑(W n).toEuclideanLin.toContinuousLinearMap) atTop id
      (fun n => stdGaussian (EuclideanSpace ℝ (Fin n))) (multivariateGaussian 0 S) := by
  apply gaussianInnovationArrayLimit _ S psd
  intro t
  have eqn (n : ℕ) : ‖(W n).toEuclideanLin.toContinuousLinearMap.adjoint t‖ ^ 2 =
      t ⬝ᵥ (W n * (W n).transpose) *ᵥ t := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]
    change ⟪(W n).toEuclideanLin ((W n).toEuclideanLin.adjoint t), t⟫ = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  simp_rw [eqn, dotProduct, Matrix.mulVec]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro j _
  exact (gram i j).mul tendsto_const_nhds

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Finset Filter EconometricsGuide.SerialGLS
open scoped NNReal Topology
namespace EconometricsGuide.FeasibleGLS
/-- Exact law of a deterministic weighted sum of independent centered
Gaussian shocks, including unequal or zero variances. -/
theorem weightedGaussianScoreLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0)
    (ind : iIndepFun e P) (law : ∀ i, HasLaw (e i) (gaussianReal 0 (v i)) P)
    (w : ℕ → ℝ) (n : ℕ) :
    HasLaw (fun ω => ∑ i ∈ range n, w i * e i ω)
      (gaussianReal 0 (∑ i ∈ range n, NNReal.mk ((w i)^2) (sq_nonneg _) * v i)) P := by
  let X := fun i ω => w i * e i ω
  have hX (i) : HasLaw (X i) (gaussianReal 0 (NNReal.mk ((w i)^2) (sq_nonneg _) * v i)) P := by
    simpa [X] using gaussianReal_const_mul (law i) (w i)
  have indep : iIndepFun X P := ind.comp (fun i z => w i*z) (by fun_prop)
  refine ⟨by change AEMeasurable (fun ω => ∑ i ∈ range n, X i ω) P; have := fun i => (hX i).aemeasurable; fun_prop, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [(indep.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hX i).aemeasurable)]
  simp only [Finset.prod_apply, (hX _).map_eq, charFun_gaussianReal, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub, ← Complex.exp_sum]
  congr 1
  push_cast
  simp [Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]

/-- Oracle quasi-differenced regressors, with the retained first observation. -/
noncomputable def oraclePWRow (ρ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (1-ρ^2)*x 0
  | t+1 => x (t+1)-ρ*x t

/-- Exact Gaussian law of the oracle score in the scalar coefficient theorem.
The first whitened disturbance has its own explicitly specified variance. -/
theorem oraclePraisWinstenGaussianLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : ℝ) (x : ℕ → ℝ) (u e : ℕ → Ω → ℝ)
    (white : ∀ t ω, oraclePWRow ρ (fun k => u k ω) t = e t ω)
    (v : ℕ → ℝ≥0) (ind : iIndepFun e P)
    (law : ∀ t, HasLaw (e t) (gaussianReal 0 (v t)) P) (n : ℕ) :
    HasLaw (fun ω => ∑ j, arWeights ρ j *
      (pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)))
      (gaussianReal 0 (∑ t ∈ range (n+1),
        NNReal.mk ((oraclePWRow ρ x t / Real.sqrt (n+1 : ℕ))^2) (sq_nonneg _) * v t)) P := by
  convert weightedGaussianScoreLaw P e v ind law
    (fun t => oraclePWRow ρ x t / Real.sqrt (n+1 : ℕ)) (n+1) using 1
  funext ω
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  unfold pwScoreComponents
  rw [← arCrossProducts n ρ x (fun t => u t ω)]
  conv_rhs => rw [Finset.sum_range_succ']
  simp_rw [← white]
  simp [oraclePWRow,add_comm]

/-- The Gaussian oracle scores converge in distribution whenever their
explicit design-weighted variances converge. -/
theorem oraclePraisWinstenGaussianLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : ℝ) (x : ℕ → ℝ) (u e : ℕ → Ω → ℝ)
    (white : ∀ t ω, oraclePWRow ρ (fun k => u k ω) t = e t ω)
    (v : ℕ → ℝ≥0) (ind : iIndepFun e P) (law : ∀ t, HasLaw (e t) (gaussianReal 0 (v t)) P)
    (V : ℝ≥0) (varlim : Tendsto (fun n => ∑ t ∈ range (n+1),
      NNReal.mk ((oraclePWRow ρ x t / Real.sqrt (n+1 : ℕ))^2) (sq_nonneg _) * v t)
      atTop (𝓝 V)) :
    TendstoInDistribution (fun n ω => ∑ j, arWeights ρ j *
      (pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)))
      atTop id (fun _ => P) (gaussianReal 0 V) := by
  have h := oraclePraisWinstenGaussianLaw P ρ x u e white v ind law
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (h n).aemeasurable) aemeasurable_id
  intro t
  rw [Measure.map_id]
  have c : Continuous (fun a : ℝ≥0 => charFun (gaussianReal 0 a) t) := by
    simp only [charFun_gaussianReal]
    exact Complex.continuous_exp.comp (continuous_const.sub (((Complex.continuous_ofReal.comp NNReal.continuous_coe).mul continuous_const).div_const _))
  apply ((c.tendsto V).comp varlim).congr'
  exact Eventually.of_forall fun n => congrArg (fun μ => charFun μ t) (h n).map_eq.symm

/-- Gaussian scalar feasible GLS limit, retaining the first row and allowing unequal whitened shock variances. -/
theorem scalarPraisWinstenGaussianLimit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ → Ω → ℝ) (ρ B : ℝ) (stable : |ρ| < 1)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ)) (mr : ∀ n, Measurable (r n))
    (x : ℕ → ℝ) (bounded : ∀ t, |x t| ≤ B)
    (u e : ℕ → Ω → ℝ) (mu : ∀ t, Measurable (u t)) (init : ∀ ω, u 0 ω = e 0 ω)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (m : ∀ t, MemLp (e t) 2 P) (orth : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂P = 0)
    (V : ℝ) (hv : 0 ≤ V) (moment : ∀ i, (∫ ω, (e i ω)^2 ∂P) ≤ V)
    (G : Fin 4 → ℝ) (design : ∀ j, Tendsto (fun n => pwScoreComponents n x x j / (n+1 : ℕ))
      atTop (𝓝 (G j))) (rank : ∑ j, arWeights ρ j * G j ≠ 0)
    (v : ℕ → ℝ≥0) (ind : iIndepFun (fun t ω => oraclePWRow ρ (fun k => u k ω) t) P)
    (law : ∀ t, HasLaw (fun ω => oraclePWRow ρ (fun k => u k ω) t) (gaussianReal 0 (v t)) P)
    (S : ℝ≥0) (varianceLimit : Tendsto (fun n => ∑ t ∈ range (n+1),
      NNReal.mk ((oraclePWRow ρ x t / Real.sqrt (n+1 : ℕ))^2) (sq_nonneg _) * v t)
      atTop (𝓝 S)) :
    TendstoInDistribution (fun n ω => (∑ j, arWeights (r n ω) j *
      (pwScoreComponents n x (fun t => u t ω) j / Real.sqrt (n+1 : ℕ))) /
      (∑ j, arWeights (r n ω) j * (pwScoreComponents n x x j / (n+1 : ℕ))))
      atTop id (fun _ => P)
        (gaussianReal 0 (S / NNReal.mk ((∑ j, arWeights ρ j * G j)^2) (sq_nonneg _))) := by
  let J := ∑ j, arWeights ρ j * G j
  have oracle := oraclePraisWinstenGaussianLimit P ρ x u
    (fun t ω => oraclePWRow ρ (fun k => u k ω) t) (fun _ _ => rfl) v ind law S varianceLimit
  have fit := scalarPraisWinstenLimit P (gaussianReal 0 S) r ρ B stable consistent mr x bounded
    u e mu init ar m orth V hv moment G design rank id oracle
  refine ⟨fit.forall_aemeasurable, aemeasurable_id, ?_⟩
  have scaled : (gaussianReal 0 S).map (fun z => id z / J) =
      gaussianReal 0 (S / NNReal.mk (J^2) (sq_nonneg _)) := by
    simpa only [zero_div, id_eq] using (gaussianReal_map_div_const (μ := 0) (v := S) J)
  dsimp only [J] at scaled
  simpa only [Measure.map_id, scaled] using fit.tendsto

/-- With a common whitened shock variance, the oracle variance is that
variance times the normalized transformed design sum of squares. -/
theorem oraclePraisWinstenCommonVariance (n : ℕ) (ρ : ℝ) (x : ℕ → ℝ) (v : ℝ) :
    ∑ t ∈ range (n+1), (oraclePWRow ρ x t / Real.sqrt (n+1 : ℕ))^2 * v =
      (∑ j, arWeights ρ j * (pwScoreComponents n x x j / (n+1 : ℕ))) * v := by
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [div_pow, Real.sq_sqrt (show 0 ≤ ((n+1 : ℕ) : ℝ) by positivity),
    ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  unfold pwScoreComponents
  rw [← arCrossProducts n ρ x x, Finset.sum_range_succ']
  simp [oraclePWRow, sq, add_comm]

open RealInnerProductSpace Matrix


/-- Joint limit of the normalized vector of transformed regressor–shock
cross-products. Each direction uses the same observed innovations.
The deterministic rows may include the retained first row. -/
theorem gaussianVectorInnovationScore {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0)
    (ind : iIndepFun e P) (law : ∀ i, HasLaw (e i) (gaussianReal 0 (v i)) P)
    (w : ℕ → ℕ → EuclideanSpace ℝ I) (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (design : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ i ∈ range (n+1),
      ⟪w n i,t⟫^2 * (v i : ℝ)) atTop (𝓝 (t ⬝ᵥ S *ᵥ t))) :
    TendstoInDistribution (fun n ω => ∑ i ∈ range (n+1), e i ω • w n i)
      atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let X := fun n ω => ∑ i ∈ range (n+1), e i ω • w n i
  have me (i) := (law i).aemeasurable
  have mx (n) : AEMeasurable (X n) P := by dsimp [X]; fun_prop
  apply TendstoInDistribution.of_tendsto_charFun mx aemeasurable_id
  intro t
  have proj (n) := weightedGaussianScoreLaw P e v ind law (fun i => ⟪w n i,t⟫) (n+1)
  have eqn (n) : charFun (P.map (X n)) t =
      Complex.exp (-((∑ i ∈ range (n+1), ⟪w n i,t⟫^2 * (v i : ℝ)) : ℝ) / 2) := by
    rw [charFun_map_eq_charFun_map_inner_one (mx n)]
    have eq : (fun ω => ⟪X n ω,t⟫) = (fun ω => ∑ i ∈ range (n+1), ⟪w n i,t⟫ * e i ω) := by
      funext ω
      simp [X,sum_inner,real_inner_smul_left,mul_comm]
    rw [eq, (proj n).map_eq, charFun_gaussianReal]
    simp [neg_div]
  change Tendsto (fun n => charFun (P.map (X n)) t) _ _
  simp only [eqn,Measure.map_id,charFun_multivariateGaussian psd,inner_zero_right,
    Complex.ofReal_zero,zero_mul,zero_sub]
  have c : Continuous (fun z : ℝ => Complex.exp (-(z:ℂ)/2)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.div_const _)
  simpa [Function.comp_def,neg_div] using (c.tendsto _).comp (design t)

open EconometricsGuide.SerialGLS

/-- Normalized transformed design vector at one date. -/
noncomputable def pwDesignRow {I : Type*} [Fintype I] (ρ : ℝ) (x : I → ℕ → ℝ)
    (n t : ℕ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i => oraclePWRow ρ (x i) t / Real.sqrt (n+1 : ℕ))

/-- The joint oracle law in the multiregressor coefficient theorem follows
from independent Gaussian transformed shocks and convergence of the
design-weighted variances in each direction, allowing singular covariance. -/
theorem vectorOraclePraisWinstenLimit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : ℝ) (x : I → ℕ → ℝ)
    (u e : ℕ → Ω → ℝ) (white : ∀ t ω, oraclePWRow ρ (fun k => u k ω) t = e t ω)
    (v : ℕ → ℝ≥0) (ind : iIndepFun e P) (law : ∀ i, HasLaw (e i) (gaussianReal 0 (v i)) P)
    (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (design : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ k ∈ range (n+1),
      ⟪pwDesignRow ρ x n k,t⟫^2 * (v k : ℝ)) atTop (𝓝 (t ⬝ᵥ S *ᵥ t))) :
    TendstoInDistribution (fun n ω i => ∑ j, arWeights ρ j *
      (pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)))
      atTop WithLp.ofLp (fun _ => P) (multivariateGaussian 0 S) := by
  have h := gaussianVectorInnovationScore P e v ind law (pwDesignRow ρ x) S psd design
  apply (h.continuous_comp (g := WithLp.ofLp) (by fun_prop)).congr
  · intro n
    apply ae_of_all
    intro ω
    funext i
    change (∑ k ∈ range (n+1), e k ω • pwDesignRow ρ x n k) i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply,smul_eq_mul,pwDesignRow]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    unfold pwScoreComponents
    rw [← arCrossProducts n ρ (x i) (fun t => u t ω)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp_rw [← white]
    simp [oraclePWRow,add_comm,mul_comm]
  · exact ae_of_all _ fun _ => rfl

open scoped Matrix.Norms.Elementwise


/-- Coordinate covariance of a linear transformation of a centered
Gaussian score, including singular score covariances. -/
theorem transformedGaussianCovariance {I : Type*} [Fintype I] [DecidableEq I]
    (A S : Matrix I I ℝ) (psd : S.PosSemidef) (i j : I) :
    cov[fun z => (A *ᵥ WithLp.ofLp z) i, fun z => (A *ᵥ WithLp.ofLp z) j;
      multivariateGaussian (0 : EuclideanSpace ℝ I) S] = (A * S * A.transpose) i j := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ I) S
  have m (a k : I) : MemLp (fun z : EuclideanSpace ℝ I => A a k * z k) 2 G := by
    apply MemLp.const_mul
    exact (PiLp.proj 2 (fun _ : I => ℝ) k : EuclideanSpace ℝ I →L[ℝ] ℝ).comp_memLp' (IsGaussian.memLp_two_id (μ := G))
  change cov[fun z => ∑ k, A i k * z k, fun z => ∑ k, A j k * z k; G] = _
  rw [covariance_fun_sum_fun_sum (m i) (m j)]
  simp_rw [covariance_const_mul_left,covariance_const_mul_right]
  simp only [G,covariance_eval_multivariateGaussian psd,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Fitted multiregressor Prais–Winsten limit under Gaussian transformed shocks.
The limit is the inverse population Gram applied to a centered Gaussian vector. -/
theorem vectorPraisWinstenGaussianLimit {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ → Ω → ℝ) (ρ : ℝ) (stable : |ρ| < 1)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ)) (mr : ∀ n, Measurable (r n))
    (x : I → ℕ → ℝ) (B : I → ℝ) (bounded : ∀ i t, |x i t| ≤ B i)
    (u e : ℕ → Ω → ℝ) (mu : ∀ t, Measurable (u t)) (init : ∀ ω, u 0 ω = e 0 ω)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (m : ∀ t, MemLp (e t) 2 P) (orth : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂P = 0)
    (V : ℝ) (hv : 0 ≤ V) (moment : ∀ i, (∫ ω, (e i ω)^2 ∂P) ≤ V)
    (v : ℕ → ℝ≥0) (ind : iIndepFun (fun t ω => oraclePWRow ρ (fun k => u k ω) t) P)
    (law : ∀ t, HasLaw (fun ω => oraclePWRow ρ (fun k => u k ω) t) (gaussianReal 0 (v t)) P)
    (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (varianceLimit : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ k ∈ range (n+1),
      ⟪pwDesignRow ρ x n k,t⟫^2 * (v k : ℝ)) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)))
    (G : Fin 4 → Matrix I I ℝ) (design : ∀ j i k, Tendsto (fun n =>
      pwScoreComponents n (x i) (x k) j / (n+1 : ℕ)) atTop (𝓝 (G j i k)))
    (J : ((I → ℝ) →L[ℝ] (I → ℝ))ˣ)
    (rank : pwGramOperator (fun i k => ∑ j, arWeights ρ j * G j i k) = J.val)
    (im : ∀ n, AEMeasurable (fun ω => Ring.inverse (pwGramOperator (fun i k => ∑ j,
      arWeights (r n ω) j * (pwScoreComponents n (x i) (x k) j / (n+1 : ℕ))))) P) :
    TendstoInDistribution (fun n ω => (Ring.inverse (pwGramOperator (fun i k => ∑ j,
      arWeights (r n ω) j * (pwScoreComponents n (x i) (x k) j / (n+1 : ℕ)))))
      (fun i => ∑ j, arWeights (r n ω) j *
        (pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ))))
      atTop (fun z => (Ring.inverse J.val) (WithLp.ofLp z)) (fun _ => P)
        (multivariateGaussian 0 S) := by
  have gram := fittedPraisWinstenGram P r ρ consistent mr x G design
  rw [rank] at gram
  have oracle := vectorOraclePraisWinstenLimit P ρ x u _ (fun _ _ => rfl) v ind law S psd varianceLimit
  exact vectorPraisWinstenLimit P _ r ρ stable consistent mr x B bounded u e mu init ar m orth
    V hv moment _ oracle _ J gram im

/-- Entrywise covariance of the limiting coefficient vector. -/
theorem vectorPraisWinstenLimitCovariance {I : Type*} [Fintype I] [DecidableEq I]
    (J : ((I → ℝ) →L[ℝ] (I → ℝ))ˣ) (S : Matrix I I ℝ) (psd : S.PosSemidef) (i j : I) :
    let A := LinearMap.toMatrix' (Ring.inverse J.val).toLinearMap
    cov[fun z => (Ring.inverse J.val) (WithLp.ofLp z) i,
        fun z => (Ring.inverse J.val) (WithLp.ofLp z) j; multivariateGaussian (0 : EuclideanSpace ℝ I) S]
      = (A * S * A.transpose) i j := by
  simpa only [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe] using
    transformedGaussianCovariance (LinearMap.toMatrix' (Ring.inverse J.val).toLinearMap) S psd i j


/-- Under a common transformed shock variance, the score covariance
cross-product for any two regressors is v times their normalized Gram entry. -/
theorem pwCommonVarianceEntry (n : ℕ) (ρ v : ℝ) (x y : ℕ → ℝ) :
    ∑ t ∈ range (n+1), ((oraclePWRow ρ x t / Real.sqrt (n+1 : ℕ)) *
      (oraclePWRow ρ y t / Real.sqrt (n+1 : ℕ)))*v =
      (∑ j, arWeights ρ j * (pwScoreComponents n x y j / (n+1 : ℕ))) * v := by
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [div_mul_div_comm, ← sq, Real.sq_sqrt (show 0 ≤ ((n+1 : ℕ) : ℝ) by positivity),
    ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  unfold pwScoreComponents
  rw [← arCrossProducts n ρ x y]
  conv_lhs => rw [Finset.sum_range_succ']
  simp [oraclePWRow, add_comm]

/-- Entrywise design limits therefore determine the entire limiting
score covariance when the whitened innovations have a common variance. -/
theorem pwCommonVarianceEntryLimit (ρ v : ℝ) (x y : ℕ → ℝ) (g : Fin 4 → ℝ)
    (design : ∀ j, Tendsto (fun n => pwScoreComponents n x y j / (n+1 : ℕ)) atTop (𝓝 (g j))) :
    Tendsto (fun n => ∑ t ∈ range (n+1), ((oraclePWRow ρ x t / Real.sqrt (n+1 : ℕ)) *
      (oraclePWRow ρ y t / Real.sqrt (n+1 : ℕ)))*v) atTop (𝓝 ((∑ j, arWeights ρ j*g j)*v)) := by
  simp_rw [pwCommonVarianceEntry]
  exact (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (design j)).mul_const v

/-- With score covariance vJ and a symmetric nonsingular limit Gram J,
the covariance of the limiting coefficient vector is v times J inverse. -/
theorem pwCommonCoefficientCovariance {I : Type*} [Fintype I] [DecidableEq I]
    (J : Matrix I I ℝ) (symm : J.IsSymm) (rank : IsUnit J.det) (v : ℝ)
    (psd : (v • J).PosSemidef) (i j : I) :
    cov[fun z => (J⁻¹ *ᵥ WithLp.ofLp z) i, fun z => (J⁻¹ *ᵥ WithLp.ofLp z) j;
      multivariateGaussian (0 : EuclideanSpace ℝ I) (v • J)] = v * J⁻¹ i j := by
  rw [transformedGaussianCovariance _ _ psd, Matrix.mul_smul, Matrix.nonsing_inv_mul _ rank,
    Matrix.smul_mul, one_mul, Matrix.transpose_nonsing_inv, symm.eq]
  rfl

/-- With an independent Gaussian initial error and independent Gaussian AR(1)
innovations, whitening rescales only the initial error. -/
theorem gaussianARWhitenedShocks {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : ℝ) (u e : ℕ → Ω → ℝ) (init : u 0 = e 0)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (v : ℕ → ℝ≥0) (ind : iIndepFun e P)
    (law : ∀ t, HasLaw (e t) (gaussianReal 0 (v t)) P) :
    let a := fun t : ℕ => if t = 0 then Real.sqrt (1-ρ^2) else 1
    let white := fun t ω => oraclePWRow ρ (fun k => u k ω) t
    iIndepFun white P ∧ ∀ t, HasLaw (white t)
      (gaussianReal 0 (NNReal.mk ((a t)^2) (sq_nonneg _) * v t)) P := by
  intro a white
  have eqn : white = fun t ω => a t * e t ω := by
    funext t ω
    cases t with
    | zero => simp [white,oraclePWRow,a,init]
    | succ t => simp [white,oraclePWRow,a,ar]
  rw [eqn]
  exact ⟨ind.comp (fun t z => a t*z) (by fun_prop),
    fun t => by simpa using gaussianReal_const_mul (law t) (a t)⟩

/-- Joint oracle score limit from the AR recursion and the laws of its
independent Gaussian innovations, with a possibly nonstationary initial variance. -/
theorem gaussianAROracleScoreLimit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : ℝ) (x : I → ℕ → ℝ)
    (u e : ℕ → Ω → ℝ) (init : u 0 = e 0)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (v : ℕ → ℝ≥0) (ind : iIndepFun e P)
    (law : ∀ t, HasLaw (e t) (gaussianReal 0 (v t)) P)
    (S : Matrix I I ℝ) (psd : S.PosSemidef) :
    let a := fun t : ℕ => if t = 0 then Real.sqrt (1-ρ^2) else 1
    (∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ k ∈ range (n+1),
      ⟪pwDesignRow ρ x n k,t⟫^2 * ((a k)^2 * (v k : ℝ))) atTop (𝓝 (t ⬝ᵥ S *ᵥ t))) →
    TendstoInDistribution (fun n ω i => ∑ j, arWeights ρ j *
      (pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)))
      atTop WithLp.ofLp (fun _ => P) (multivariateGaussian 0 S) := by
  intro a design
  obtain ⟨indw,laww⟩ := gaussianARWhitenedShocks P ρ u e init ar v ind law
  exact vectorOraclePraisWinstenLimit P ρ x u _ (fun _ _ => rfl) _ indw laww S psd design

/-- Feasible coefficient limit from bounded innovation variances and independent Gaussian
innovations, including a separately initialized AR disturbance. -/
theorem gaussianARFeasibleCoefficientLimit {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ → Ω → ℝ) (ρ : ℝ) (stable : |ρ| < 1)
    (consistent : TendstoInMeasure P r atTop (fun _ => ρ)) (mr : ∀ n, Measurable (r n))
    (x : I → ℕ → ℝ) (B : I → ℝ) (bounded : ∀ i t, |x i t| ≤ B i)
    (u e : ℕ → Ω → ℝ) (mu : ∀ t, Measurable (u t)) (init : ∀ ω, u 0 ω = e 0 ω)
    (ar : ∀ t ω, u (t+1) ω = ρ*u t ω + e (t+1) ω)
    (v : ℕ → ℝ≥0) (V : ℝ≥0) (bound : ∀ t, v t ≤ V)
    (ind : iIndepFun e P) (law : ∀ t, HasLaw (e t) (gaussianReal 0 (v t)) P)
    (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (varianceLimit : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ k ∈ range (n+1),
      ⟪pwDesignRow ρ x n k,t⟫^2 * ((if k = 0 then Real.sqrt (1-ρ^2) else 1)^2 * (v k : ℝ))) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)))
    (G : Fin 4 → Matrix I I ℝ) (design : ∀ j i k, Tendsto (fun n =>
      pwScoreComponents n (x i) (x k) j / (n+1 : ℕ)) atTop (𝓝 (G j i k)))
    (J : ((I → ℝ) →L[ℝ] (I → ℝ))ˣ)
    (rank : pwGramOperator (fun i k => ∑ j, arWeights ρ j * G j i k) = J.val)
    (im : ∀ n, AEMeasurable (fun ω => Ring.inverse (pwGramOperator (fun i k => ∑ j,
      arWeights (r n ω) j * (pwScoreComponents n (x i) (x k) j / (n+1 : ℕ))))) P) :
    TendstoInDistribution (fun n ω => (Ring.inverse (pwGramOperator (fun i k => ∑ j,
      arWeights (r n ω) j * (pwScoreComponents n (x i) (x k) j / (n+1 : ℕ)))))
      (fun i => ∑ j, arWeights (r n ω) j *
        (pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ))))
      atTop (fun z => (Ring.inverse J.val) (WithLp.ofLp z)) (fun _ => P)
        (multivariateGaussian 0 S) := by
  have m (t) : MemLp (e t) 2 P := (law t).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have center (t) : (∫ ω, e t ω ∂P) = 0 := (law t).integral_eq.trans integral_id_gaussianReal
  have orth (i j) (h : i ≠ j) : (∫ ω, e i ω * e j ω ∂P) = 0 := by
    have factor := (ind.indepFun h).integral_mul_eq_mul_integral
      (m i).aestronglyMeasurable (m j).aestronglyMeasurable
    simpa [center] using factor
  have moment (i) : (∫ ω, (e i ω)^2 ∂P) ≤ V := by
    have var := (law i).variance_eq
    rw [variance_eq_integral (law i).aemeasurable,center,variance_id_gaussianReal] at var
    simpa only [sub_zero] using var.le.trans (show (v i : ℝ) ≤ V from bound i)
  obtain ⟨indw,laww⟩ := gaussianARWhitenedShocks P ρ u e (funext init) ar v ind law
  exact vectorPraisWinstenGaussianLimit P r ρ stable consistent mr x B bounded u e mu init ar
    m orth V V.coe_nonneg moment _ indw laww S psd varianceLimit G design J rank im

end EconometricsGuide.FeasibleGLS

namespace EconometricsGuide.MissingData

/-- For fixed record-specific observation patterns, the independent Gaussian
outcome model assigns each observed rectangle the product of the Gaussian
marginals with the selected means and principal covariance submatrices. -/
theorem gaussianObservedRecords {Ω R ι : Type*} [MeasurableSpace Ω] [Fintype R]
    [DecidableEq ι] (P : Measure Ω) (I : Finset ι) (J : R → Finset ι)
    (sub : ∀ r, J r ⊆ I) (μ : EuclideanSpace ℝ I) (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (X : R → Ω → EuclideanSpace ℝ I) (ind : iIndepFun X P)
    (law : ∀ r, HasLaw (X r) (multivariateGaussian μ S) P)
    (B : (r : R) → Set (EuclideanSpace ℝ (J r))) (mb : ∀ r, MeasurableSet (B r)) :
    let obs := fun r => EuclideanSpace.restrict₂ (𝕜 := ℝ) (sub r) ∘ X r
    P (⋂ r, (obs r) ⁻¹' B r) = ∏ r, multivariateGaussian (μ.restrict₂ (sub r))
      (S.submatrix (fun j : J r => (⟨j.val,sub r j.property⟩ : I))
        (fun j : J r => (⟨j.val,sub r j.property⟩ : I))) (B r) := by
  intro obs
  have restrictLaw r := measurePreserving_restrict₂_multivariateGaussian (μ := μ) psd (sub r)
  have independent : iIndepFun obs P := ind.comp _ (fun r => (restrictLaw r).measurable)
  have product := independent.measure_inter_preimage_eq_mul Finset.univ (sets := B) (fun r _ => mb r)
  simp only [Finset.mem_univ,Set.iInter_true] at product
  rw [product]
  apply Finset.prod_congr rfl
  intro r _
  have observed := (show HasLaw _ _ _ from ⟨(restrictLaw r).measurable.aemeasurable,
    (restrictLaw r).map_eq⟩).comp (law r)
  exact ((Measure.map_apply_of_aemeasurable observed.aemeasurable (mb r)).symm.trans
    (congrArg (fun m : Measure (EuclideanSpace ℝ (J r)) => m (B r)) observed.map_eq))

end EconometricsGuide.MissingData
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
namespace EconometricsGuide.ScoreCLT
/-- Two adjacent innovations enter each MA(1) score. The limiting covariance
is the covariance of the innovation scaled by the sum of the two weights.
The innovation distribution may be non-Gaussian and the weight sum may vanish. -/
theorem movingAverageOneScore {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (a b : ℝ) (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪(a+b) • X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n,
      (a • X i ω + b • X (i+1) ω)) atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let scale (c : ℝ) := fun z : EuclideanSpace ℝ ι => c • z
  have ms (c : ℝ) : Measurable (scale c) := by dsimp [scale]; fun_prop
  have h := commonMarginalDifferenceScore P (fun i ω => (a+b) • X i ω)
    (fun i ω => b • X i ω) (hx.const_smul (a+b)) (by rw [integral_smul, centered, smul_zero])
    (ind.comp (fun _ => scale (a+b)) (fun _ => ms (a+b))) (fun i => (ident i).comp (ms (a+b)))
    S psd covar (fun i => (ident i).comp (ms b))
  have cancel (x y z : EuclideanSpace ℝ ι) : x+y+(z-y) = x+z := by abel
  simpa only [add_smul, cancel] using h
end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
namespace EconometricsGuide.ScoreCLT
/-- Chapter 2. Each lag applies its own linear map to the innovation.
The long-run covariance is that of their sum applied to one innovation. -/
theorem finiteVectorFilterScore {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (q : ℕ) (a : Fin (q+1) → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪(∑ j, a j) (X 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ range n,
      ∑ j, a j (X (i+j.val) ω)) atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let c := ∑ j, a j
  let F := fun (z : ℕ → EuclideanSpace ℝ ι) => ∑ j, a j (∑ k ∈ range j.val, z k)
  let B := fun (i : ℕ) ω => F (fun k => X (i+k) ω)
  have mf : Measurable F := by dsimp [F]; fun_prop
  have law i : IdentDistrib (B i) (B 0) P P := by
    have shift (t : ℕ) : iIndepFun (fun k => X (t+k)) P :=
      ind.precomp (g := fun k => t+k) (by intro a b h; exact Nat.add_left_cancel h)
    exact (IdentDistrib.pi (fun k => (ident (i+k)).trans (ident (0+k)).symm)
      (shift i) (shift 0)).comp mf
  have ms : Measurable (fun z : EuclideanSpace ℝ ι => c z) := by fun_prop
  have h := commonMarginalDifferenceScore P (fun i ω => c (X i ω)) B (c.comp_memLp' hx)
    (by rw [c.integral_comp_comm (hx.integrable (by norm_num)), centered, map_zero]) (ind.comp _ (fun _ => ms))
    (fun i => (ident i).comp ms) S psd covar law
  have step i ω : c (X i ω) + (B (i+1) ω - B i ω) = ∑ j, a j (X (i+j.val) ω) := by
    simp only [c,B,F,sum_apply,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← map_sub, ← map_add, ← sum_sub_distrib]
    congr 1
    have tel := sum_range_sub (fun k => X (i+k) ω) j.val
    simp only [Nat.add_zero] at tel
    simp only [Nat.add_right_comm i 1, Nat.add_assoc, tel]; abel 
  simpa only [step] using h

/-- A fixed finite linear filter of centered iid vector innovations has a
Gaussian normalized-sum limit, including singular long-run covariance. -/
theorem finiteMovingAverageScore {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (q : ℕ) (a : Fin (q+1) → ℝ) (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪(∑ j, a j) • X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ range n,
      ∑ j, a j • X (i+j.val) ω) atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let A := fun j => a j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)
  apply finiteVectorFilterScore P X hx centered ind ident q A S psd
  simpa [A, sum_apply, Finset.sum_smul] using covar
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
theorem charProductError {s : Finset ℕ} (a b : ℕ → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i-b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have prodle : ‖∏ j ∈ s, b j‖ ≤ 1 := (Finset.norm_prod_le ..).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j))
    rw [show a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
      (a i-b i)*(∏ j ∈ s, b j) + a i*((∏ j ∈ s, a j)-∏ j ∈ s, b j) by ring]
    apply (norm_add_le ..).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) prodle)
      ((mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ih)

end EconometricsGuide.ScoreCLT
namespace EconometricsGuide.FeasibleGLS

/-- Independent non-Gaussian shocks give the joint oracle score limit when
the summed directional characteristic-function discrepancies vanish and
the weighted directional variances converge. -/
theorem innovationArrayComparison {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → ℝ) (me : ∀ i, AEMeasurable (e i) P)
    (ind : iIndepFun e P) (v : ℕ → NNReal) (w : ℕ → ℕ → EuclideanSpace ℝ I)
    (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (design : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ i ∈ range (n+1),
      ⟪w n i,t⟫^2 * (v i:ℝ)) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)))
    (small : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ i ∈ range (n+1),
      ‖charFun (P.map (e i)) ⟪w n i,t⟫ - charFun (gaussianReal 0 (v i)) ⟪w n i,t⟫‖) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i ∈ range (n+1), e i ω • w n i) atTop id
      (fun _ => P) (multivariateGaussian 0 S) := by
  let X := fun n ω => ∑ i ∈ range (n+1), e i ω • w n i
  have mx n : AEMeasurable (X n) P := by dsimp [X]; fun_prop
  apply TendstoInDistribution.of_tendsto_charFun mx aemeasurable_id
  intro t
  let a n i := charFun (P.map (e i)) ⟪w n i,t⟫
  let b n i := charFun (gaussianReal 0 (v i)) ⟪w n i,t⟫
  have actual n : charFun (P.map (X n)) t = ∏ i ∈ range (n+1), a n i := by
    rw [charFun_map_eq_charFun_map_inner_one (mx n)]
    have proj : (fun ω => ⟪X n ω,t⟫) = fun ω => ∑ i ∈ range (n+1), ⟪w n i,t⟫*e i ω := by
      funext ω; simp [X,sum_inner,real_inner_smul_left,mul_comm]
    rw [proj]
    have scaled := ind.comp (fun i z => ⟪w n i,t⟫*z) (by fun_prop)
    rw [(scaled.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ => (me i).const_mul _)]
    simp [a, charFun_map_mul_comp (me _)]
  have ref n : (∏ i ∈ range (n+1), b n i) =
      Complex.exp (-((∑ i ∈ range (n+1), ⟪w n i,t⟫^2*(v i:ℝ)):ℝ)/2) := by
    simp [b,charFun_gaussianReal,← Complex.exp_sum,Finset.sum_div,Finset.sum_neg_distrib,mul_comm,neg_div]
  have gap : Tendsto (fun n => (∏ i ∈ range (n+1), a n i)-(∏ i ∈ range (n+1), b n i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (small t)
    intro n
    apply EconometricsGuide.ScoreCLT.charProductError
    · intro i; exact norm_charFun_le_one _
    · intro i; exact norm_charFun_le_one _
  have cont : Continuous (fun z : ℝ => Complex.exp (-(z:ℂ)/2)) := by fun_prop
  have lim := gap.add ((cont.tendsto _).comp (design t))
  simp only [Function.comp_def, ← ref,sub_add_cancel,zero_add] at lim
  simpa only [actual, Function.comp_def,sub_add_cancel,zero_add,Measure.map_id,
    charFun_multivariateGaussian psd,inner_zero_right, Complex.ofReal_zero,zero_mul,zero_sub,neg_div] using lim
/-- Independent standardized shocks of common law yield a joint Gaussian
weighted-score limit when directional Gram sums converge and no single
normalized design weight remains large in any fixed direction. -/
theorem iidInnovationDesignLimit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : ℕ → Ω → ℝ)
    (ind : iIndepFun e P) (ident : ∀ i, IdentDistrib (e i) (e 0) P P)
    (mean : ∫ ω, e 0 ω ∂P = 0) (second : ∫ ω, (e 0 ω)^2 ∂P = 1)
    (w : ℕ → ℕ → EuclideanSpace ℝ I) (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (design : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ i ∈ range (n+1),
      ⟪w n i,t⟫^2) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)))
    (small : ∀ t : EuclideanSpace ℝ I, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ i ∈ range (n+1), |⟪w n i,t⟫| < δ) :
    TendstoInDistribution (fun n ω => ∑ i ∈ range (n+1), e i ω • w n i) atTop id
      (fun _ => P) (multivariateGaussian 0 S) := by
  apply innovationArrayComparison P e (fun i => (ident i).aemeasurable_fst) ind (fun _ => 1) w S psd
  · simpa using design
  let G := gaussianReal 0 1
  have gm : ∫ x, id x ∂G = 0 := integral_id_gaussianReal
  have gs : ∫ x, (id x)^2 ∂G = 1 := by
    have h := variance_eq_integral (μ := G) (X := id) aemeasurable_id
    simpa [gm,G,variance_id_gaussianReal,integral_id_gaussianReal] using h.symm
  have a := taylor_charFun_two (ident 0).aemeasurable_fst mean second
  have b := taylor_charFun_two (P := G) aemeasurable_id gm gs
  have rem := a.sub b
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right,Measure.map_id] at rem
  intro t
  let L := t ⬝ᵥ S *ᵥ t
  let B := |L|+2
  have bp : 0 < B := by dsimp [B]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have near := rem.bound (div_pos he bp)
  obtain ⟨δ,hd,inside⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [small t δ hd,(design t).eventually_lt_const (show L < B by dsimp [B]; linarith [le_abs_self L])]
    with n tiny total
  rw [Real.dist_eq,sub_zero, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ∑ i ∈ range (n+1), (ε/B)*⟪w n i,t⟫^2 := by
      apply sum_le_sum
      intro i hi
      rw [(ident i).map_eq]
      have h := inside (y := ⟪w n i,t⟫) (by simpa [Real.dist_eq] using tiny i hi)
      simpa [G,Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h
    _ = (ε/B)*∑ i ∈ range (n+1), ⟪w n i,t⟫^2 := (mul_sum ..).symm
    _ < ε := by simpa [bp.ne'] using mul_lt_mul_of_pos_left total (div_pos he bp)

open EconometricsGuide.SerialGLS

/-- The oracle Prais–Winsten score, including the transformed first row,
has the same joint limit for standardized iid non-Gaussian shocks. -/
theorem iidOraclePraisWinstenLimit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : ℝ) (x : I → ℕ → ℝ)
    (u e : ℕ → Ω → ℝ) (white : ∀ t ω, oraclePWRow ρ (fun k => u k ω) t = e t ω)
    (ind : iIndepFun e P) (ident : ∀ i, IdentDistrib (e i) (e 0) P P)
    (mean : ∫ ω, e 0 ω ∂P = 0) (second : ∫ ω, (e 0 ω)^2 ∂P = 1)
    (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (design : ∀ t : EuclideanSpace ℝ I, Tendsto (fun n => ∑ k ∈ range (n+1),
      ⟪pwDesignRow ρ x n k,t⟫^2) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)))
    (small : ∀ t : EuclideanSpace ℝ I, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ k ∈ range (n+1), |⟪pwDesignRow ρ x n k,t⟫| < δ) :
    TendstoInDistribution (fun n ω i => ∑ j, arWeights ρ j *
      (pwScoreComponents n (x i) (fun t => u t ω) j / Real.sqrt (n+1 : ℕ)))
      atTop WithLp.ofLp (fun _ => P) (multivariateGaussian 0 S) := by
  have h := iidInnovationDesignLimit P e ind ident mean second (pwDesignRow ρ x) S psd design small
  apply (h.continuous_comp (g := WithLp.ofLp) (by fun_prop)).congr
  · intro n
    apply ae_of_all
    intro ω
    funext i
    change (∑ k ∈ range (n+1), e k ω • pwDesignRow ρ x n k) i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply,smul_eq_mul,pwDesignRow]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    unfold pwScoreComponents
    rw [← arCrossProducts n ρ (x i) (fun t => u t ω)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp_rw [← white]
    simp [oraclePWRow,add_comm,mul_comm]
  · exact ae_of_all _ fun _ => rfl
end EconometricsGuide.FeasibleGLS
open MeasureTheory ProbabilityTheory Filter Matrix RealInnerProductSpace
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Scalar two-stage coefficient with a generated control. Coordinates of X
are the outcome score and the first-stage normal-equation score. The three
sample slopes are outcome information, control sensitivity, and first-stage
Gram. They can be estimated on the same observations as the scores. -/
theorem iidControlCoefficientLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hx : MemLp (X 0) 2 P) (center : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin 2), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (slope : ℕ → Ω → ℝ × ℝ × ℝ) (A J Q : ℝ) (ha : A ≠ 0) (hq : Q ≠ 0)
    (consistent : TendstoInMeasure P slope atTop (fun _ => (A,J,Q)))
    (ms : ∀ n, AEMeasurable (slope n) P) (fit : ℕ → Ω → ℝ) (β : ℝ) :
    let score := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω
    (∀ n : ℕ, ∀ᵐ ω ∂P, Real.sqrt n*(fit n ω-β) =
      ((score n ω) 0 + (slope n ω).2.1/(slope n ω).2.2*(score n ω) 1)/(slope n ω).1) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β)) atTop
      (fun z : EuclideanSpace ℝ (Fin 2) => (z 0+(J/Q)*z 1)/A)
      (fun _ => P) (multivariateGaussian 0 S) := by
  intro score eqn
  let load := fun p : ℝ × ℝ × ℝ => (p.1⁻¹,p.2.1/p.2.2/p.1)
  have ml : Measurable load := by dsimp [load]; fun_prop
  have cl : ContinuousAt load (A,J,Q) := by dsimp [load]; fun_prop (disch := assumption)
  have weight : TendstoInMeasure P (fun n ω => load (slope n ω)) atTop (fun _ => load (A,J,Q)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (ml.comp_aemeasurable (ms n)).aestronglyMeasurable)).2
    intro ns hns
    obtain ⟨seq,hseq,h⟩ := (consistent.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨seq,hseq,h.mono fun ω hω => cl.tendsto.comp hω⟩
  let f := fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => p.2.1*p.1 0+p.2.2*p.1 1
  have law := (iidScore P X hx center ind ident S psd cov).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := f) (by dsimp [f]; fun_prop) weight (fun n => ml.comp_aemeasurable (ms n))
  apply law.congr
  · intro n
    filter_upwards [eqn n] with ω he
    rw [he]
    change (slope n ω).1⁻¹*(score n ω) 0+_ = _
    dsimp only [load,f,Function.comp_def,Prod.fst,Prod.snd]
    simp [score,div_eq_mul_inv]; ring
  · apply ae_of_all
    intro z
    dsimp [f,load]
    ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Standard normal inference from the two-stage coefficient limit. The
loadings (1/A,J/(QA)) preserve the same-sample score covariance in the
positive sandwich variance estimated by V. -/
theorem studentizedControlCoefficient {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (fit V : ℕ → Ω → ℝ) (β A J Q : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef)
    (law : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β)) atTop
      (fun z : EuclideanSpace ℝ (Fin 2) => (z 0+(J/Q)*z 1)/A) (fun _ => P)
      (multivariateGaussian 0 S)) :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![A⁻¹,J/Q/A]
    let v := w ⬝ᵥ S *ᵥ w
    0 < v → TendstoInMeasure P V atTop (fun _ => v) → (∀ n, AEMeasurable (V n) P) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β)/Real.sqrt (V n ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  intro w v pos consistent meas
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  have eqn : (fun z : EuclideanSpace ℝ (Fin 2) => (z 0+(J/Q)*z 1)/A) = innerSL ℝ w := by
    funext z
    change _ = ⟪w,z⟫
    simp [PiLp.inner_apply,Fin.sum_univ_two,w,div_eq_mul_inv]
    ring
  have mean : ∫ z, (innerSL ℝ w) z ∂G = 0 := by
    rw [(innerSL ℝ w).integral_comp_id_comm IsGaussian.integrable_id]
    simp [G]
  have variance : Var[⇑(innerSL ℝ w); G] = v := by
    change Var[fun z => ⟪w,z⟫; G] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian psd]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  have mapped := IsGaussian.map_eq_gaussianReal (μ := G) (innerSL ℝ w)
  rw [mean,variance] at mapped
  apply EconometricsGuide.Wald.studentizedContrast P _ V v.toNNReal (Real.toNNReal_pos.mpr pos)
    _ (by simpa [max_eq_left pos.le] using consistent) meas
  refine ⟨law.forall_aemeasurable,aemeasurable_id,?_⟩
  convert law.tendsto using 1
  simp [eqn,← mapped,G]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace EconometricsGuide.ScoreCLT
/-- Exact scalar IV-minus-OLS law for a fixed through-origin design under
independent centered Gaussian disturbances of known, possibly unequal variances. -/
theorem scalarHausmanGaussianLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (x z : ℕ → ℝ) (β : ℝ)
    (e : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0) (ind : iIndepFun e P)
    (law : ∀ i, HasLaw (e i) (gaussianReal 0 (v i)) P) :
    let D := ∑ i ∈ range n, z i * x i
    let G := ∑ i ∈ range n, x i * x i
    let y := fun i ω => x i * β + e i ω
    let w := fun i => z i / D - x i / G
    D ≠ 0 → G ≠ 0 →
    HasLaw (fun ω => (∑ i ∈ range n, z i * y i ω) / D -
        (∑ i ∈ range n, x i * y i ω) / G)
      (gaussianReal 0 (∑ i ∈ range n, NNReal.mk ((w i)^2) (sq_nonneg _) * v i)) P := by
  intro D G y w hd hg
  convert EconometricsGuide.FeasibleGLS.weightedGaussianScoreLaw P e v ind law w n using 1
  funext ω
  have split (a : ℕ → ℝ) : (∑ i ∈ range n, a i * y i ω) =
      (∑ i ∈ range n, a i * x i) * β + ∑ i ∈ range n, a i * e i ω := by
    simp [y, mul_add, mul_assoc, sum_add_distrib, sum_mul]
  rw [split z, split x]
  change (D * β + _) / D - (G * β + _) / G = _
  simp only [w, sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Joint normalized score ratios for exactly identified scalar IV and OLS.
Coordinates of s are z*u and x*u. Both denominators use the same iid records. -/
theorem iidIvOlsJointRatios {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z : T → ℝ) (mx : Measurable x) (mz : Measurable z)
    (s : T → EuclideanSpace ℝ (Fin 2)) (ms : Measurable s)
    (hx : MemLp (s ∘ R 0) 2 P) (center : ∫ ω, s (R 0 ω) ∂P = 0)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin 2), Var[fun ω => ⟪s (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (iz : Integrable ((z*x) ∘ R 0) P) (ix : Integrable ((x*x) ∘ R 0) P) :
    let avg := fun (f : T → ℝ) (n : ℕ) ω => (∑ i ∈ range n, f (R i ω))/n
    let D := ∫ ω, (z*x) (R 0 ω) ∂P
    let G := ∫ ω, (x*x) (R 0 ω) ∂P
    let U := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ range n, s (R i ω)
    D ≠ 0 → G ≠ 0 → TendstoInDistribution
      (fun n ω => ((U n ω) 0 / avg (z*x) n ω, (U n ω) 1 / avg (x*x) n ω))
      atTop (fun t : EuclideanSpace ℝ (Fin 2) => (t 0/D,t 1/G))
      (fun _ => P) (multivariateGaussian 0 S) := by
  intro avg D G U hd hg
  have ll (f : T → ℝ) (mf : Measurable f) (hi : Integrable (f ∘ R 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => avg f n ω) atTop (𝓝 (∫ ω, f (R 0 ω) ∂P)) :=
    strong_law_ae_real (fun i => f ∘ R i) hi
      (fun i j hij => ((ind.indepFun hij) : IndepFun (R i) (R j) P).comp mf mf)
      (fun i => (ident i).comp mf)
  have mr (i : ℕ) := (ident i).aemeasurable_fst
  let w := fun n ω => ((avg (z*x) n ω)⁻¹,(avg (x*x) n ω)⁻¹)
  have mw (n : ℕ) : AEMeasurable (w n) P := by dsimp [w,avg]; fun_prop
  have lim : TendstoInMeasure P w atTop (fun _ => (D⁻¹,G⁻¹)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (mw n).aestronglyMeasurable)
    filter_upwards [ll _ (mz.mul mx) iz,ll _ (mx.mul mx) ix] with ω a b
    exact (a.inv₀ hd).prodMk_nhds (b.inv₀ hg)
  have joint := iidScore P (fun i => s ∘ R i) hx center (ind.comp (fun _ => s) (fun _ => ms))
    (fun i => (ident i).comp ms) S psd cov
  let f := fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => (p.1 0*p.2.1,p.1 1*p.2.2)
  exact joint.continuous_comp_prodMk_of_tendstoInMeasure_const (g := f) (by dsimp [f]; fun_prop) lim mw
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- A scalar sample IV slope (OLS when the instrument equals x) has its
normalized score-ratio representation eventually almost surely. Only the
population denominator must be nonzero. -/
theorem fittedSlopeEventuallyScore {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (a x y : T → ℝ) (β : ℝ) (ma : Measurable a) (mx : Measurable x)
    (hi : Integrable ((a*x) ∘ R 0) P) (hd : (∫ ω, (a*x) (R 0 ω) ∂P) ≠ 0) :
    let total := fun (f : T → ℝ) (n : ℕ) ω => ∑ i ∈ range n, f (R i ω)
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      total (a*x) n ω ≠ 0 ∧
      Real.sqrt n * (total (a*y) n ω / total (a*x) n ω - β) =
        ((Real.sqrt n)⁻¹ * total (fun r => a r * (y r - x r * β)) n ω) /
        (total (a*x) n ω / n) := by
  intro total
  have h := strong_law_ae_real (fun i => (a*x) ∘ R i) hi
    (fun i j hij => (ind.indepFun hij).comp (ma.mul mx) (ma.mul mx))
    (fun i => (ident i).comp (ma.mul mx))
  filter_upwards [h] with ω lim
  have conv : Tendsto (fun n : ℕ => total (a*x) n ω / n) atTop
      (𝓝 (∫ ω, (a*x) (R 0 ω) ∂P)) := lim
  filter_upwards [conv.eventually_ne hd, eventually_gt_atTop 0] with n hn hp
  have den : total (a*x) n ω ≠ 0 := fun he => hn (by simp [he])
  refine ⟨den,?_⟩
  have score : total (fun r => a r * (y r - x r * β)) n ω =
      total (a*y) n ω - total (a*x) n ω * β := by
    simp [total,mul_sub,Pi.mul_apply,sum_sub_distrib,sum_mul,mul_assoc]
  rw [score]
  have pos : 0 < (n : ℝ) := by exact_mod_cast hp
  have root := Real.sq_sqrt pos.le
  field_simp [den, ne_of_gt pos, ne_of_gt (Real.sqrt_pos.2 pos)]
  nlinarith only [congrArg (fun t : ℝ => t * (total (a*y) n ω - total (a*x) n ω * β)) root]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Under the joint two-score limit, a consistent variance estimator yields
a one-degree-of-freedom Hausman statistic for the scaled slope difference. -/
theorem scalarHausmanNull {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (fit : ℕ → Ω → ℝ × ℝ)
    (V : ℕ → Ω → ℝ) (D H : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef)
    (joint : TendstoInDistribution fit atTop
      (fun z : EuclideanSpace ℝ (Fin 2) => (z 0/D,z 1/H)) (fun _ => P)
      (multivariateGaussian 0 S)) :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![D⁻¹,-H⁻¹]
    let v := w ⬝ᵥ S *ᵥ w
    0 < v → TendstoInMeasure P V atTop (fun _ => v) → (∀ n, AEMeasurable (V n) P) →
    TendstoInDistribution (fun n ω => (((fit n ω).1-(fit n ω).2)/Real.sqrt (V n ω))^2)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare 1) := by
  intro w v pos consistent meas
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  have eqn : (fun z : EuclideanSpace ℝ (Fin 2) => z 0/D-z 1/H) = innerSL ℝ w := by
    funext z
    change _ = ⟪w,z⟫
    simp [PiLp.inner_apply,Fin.sum_univ_two,w,div_eq_mul_inv]
    ring
  have mean : ∫ z, (innerSL ℝ w) z ∂G = 0 := by
    rw [(innerSL ℝ w).integral_comp_id_comm IsGaussian.integrable_id]
    simp [G]
  have variance : Var[⇑(innerSL ℝ w); G] = v := by
    change Var[fun z => ⟪w,z⟫; G] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian psd]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  have mapped := IsGaussian.map_eq_gaussianReal (μ := G) (innerSL ℝ w)
  rw [mean,variance] at mapped
  have diff := joint.continuous_comp (g := fun p : ℝ × ℝ => p.1-p.2) (by fun_prop)
  have normal : TendstoInDistribution (fun n ω => (fit n ω).1-(fit n ω).2)
      atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) := by
    refine ⟨diff.forall_aemeasurable,aemeasurable_id,?_⟩
    convert diff.tendsto using 1
    simp [Function.comp_def,eqn,← mapped,G]
  have student := EconometricsGuide.Wald.studentizedContrast P _ V v.toNNReal
    (Real.toNNReal_pos.mpr pos) normal (by simpa [max_eq_left pos.le] using consistent) meas
  have sq := student.continuous_comp (g := fun r : ℝ => r^2) (by fun_prop)
  have mappedSq : (gaussianReal 0 1).map (fun r : ℝ => r^2) = EconometricsGuide.Wald.chiSquare 1 := by
    have ev := measurePreserving_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) 0
    rw [← ev.map_eq,Measure.map_map (by fun_prop) ev.measurable]
    unfold EconometricsGuide.Wald.chiSquare
    congr 1
    funext r
    simp
  refine ⟨sq.forall_aemeasurable,aemeasurable_id,?_⟩
  convert sq.tendsto using 1
  simp [Function.comp_def,mappedSq]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Joint null limit for the actual through-origin IV and OLS slopes on
the same iid records, allowing singular samples at finite sample sizes. -/
theorem iidFittedIvOls {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z y : T → ℝ) (β : ℝ) (mx : Measurable x) (mz : Measurable z) (my : Measurable y)
    (s : T → EuclideanSpace ℝ (Fin 2)) (ms : Measurable s)
    (sz : ∀ r, s r 0 = z r * (y r-x r*β)) (sx : ∀ r, s r 1 = x r * (y r-x r*β))
    (hx : MemLp (s ∘ R 0) 2 P) (center : ∫ ω, s (R 0 ω) ∂P = 0)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin 2), Var[fun ω => ⟪s (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (iz : Integrable ((z*x) ∘ R 0) P) (ix : Integrable ((x*x) ∘ R 0) P) :
    let sum := fun (f : T → ℝ) (n : ℕ) ω => ∑ i ∈ range n, f (R i ω)
    let fit := fun (a : T → ℝ) n ω => sum (a*y) n ω / sum (a*x) n ω
    let D := ∫ ω, (z*x) (R 0 ω) ∂P
    let G := ∫ ω, (x*x) (R 0 ω) ∂P
    D ≠ 0 → G ≠ 0 → TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n*(fit z n ω-β),Real.sqrt n*(fit x n ω-β)))
      atTop (fun t : EuclideanSpace ℝ (Fin 2) => (t 0/D,t 1/G))
      (fun _ => P) (multivariateGaussian 0 S) := by
  intro sum fit D G hd hg
  have law := iidIvOlsJointRatios P R ind ident x z mx mz s ms hx center S psd cov iz ix hd hg
  have mr (i : ℕ) := (ident i).aemeasurable_fst
  have mf (n : ℕ) : AEMeasurable (fun ω => (Real.sqrt n*(fit z n ω-β),Real.sqrt n*(fit x n ω-β))) P := by
    dsimp [fit,sum]; fun_prop
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ law _ mf
  apply tendstoInMeasure_of_tendsto_ae (fun n => ((mf n).sub (law.forall_aemeasurable n)).aestronglyMeasurable)
  filter_upwards [fittedSlopeEventuallyScore P R ind ident z x y β mz mx iz hd,
    fittedSlopeEventuallyScore P R ind ident x x y β mx mx ix hg] with ω hz hx'
  apply tendsto_const_nhds.congr'
  filter_upwards [hz,hx'] with n h1 h2
  apply Eq.symm
  apply sub_eq_zero.mpr
  apply Prod.ext
  all_goals dsimp only [Prod.fst,Prod.snd]
  · rw [show Real.sqrt n*(fit z n ω-β) = _ from h1.2]
    simp [WithLp.ofLp_sum,Finset.sum_apply,sz]
  · rw [show Real.sqrt n*(fit x n ω-β) = _ from h2.2]
    simp [WithLp.ofLp_sum,Finset.sum_apply,sx]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Feasible scalar Hausman test on one iid sample, using a consistent
preliminary residual slope and a heteroskedasticity-robust variance estimate. -/
theorem iidFeasibleScalarHausman {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z y : T → ℝ) (β : ℝ) (mx : Measurable x) (mz : Measurable z) (my : Measurable y)
    (δ : ℕ → Ω → ℝ) (hδ : TendstoInMeasure P δ atTop (fun _ => 0))
    (md : ∀ n, AEMeasurable (δ n) P) :
    let u := fun r => y r - x r * β
    let s := fun r => WithLp.toLp 2 (![z r * u r,x r * u r] : Fin 2 → ℝ)
    let w : Fin 3 → T → ℝ := ![z*z,z*x,x*x]
    let mean := fun f : T → ℝ => ∫ ω, f (R 0 ω) ∂P
    let V := fun j => mean (fun r => w j r * u r ^ 2)
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![V 0,V 1; V 1,V 2]
    let D := mean (z*x)
    let G := mean (x*x)
    let avg := fun (f : T → ℝ) (n : ℕ) ω => (∑ i ∈ range n, f (R i ω))/n
    let fit := fun (a : T → ℝ) (n : ℕ) ω =>
      (∑ i ∈ range n, (a*y) (R i ω))/(∑ i ∈ range n, (a*x) (R i ω))
    let M := fun j (n : ℕ) ω => (∑ i ∈ range n, w j (R i ω) *
      (u (R i ω) - δ n ω * x (R i ω))^2)/n
    let contrast := fun (a b c d g : ℝ) => a/d^2 - 2*b/(d*g) + c/g^2
    let est := fun n ω => contrast (M 0 n ω) (M 1 n ω) (M 2 n ω) (avg (z*x) n ω) (avg (x*x) n ω)
    Measurable s → MemLp (s ∘ R 0) 2 P → (∫ ω, s (R 0 ω) ∂P) = 0 →
    S.PosSemidef → (∀ t : EuclideanSpace ℝ (Fin 2), Var[fun ω => ⟪s (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t) →
    (∀ j, Integrable (fun ω => w j (R 0 ω)*u (R 0 ω)^2) P) →
    (∀ j, Integrable (fun ω => w j (R 0 ω)*u (R 0 ω)*x (R 0 ω)) P) →
    (∀ j, Integrable (fun ω => w j (R 0 ω)*x (R 0 ω)^2) P) →
    Integrable ((z*x) ∘ R 0) P → Integrable ((x*x) ∘ R 0) P →
    D ≠ 0 → G ≠ 0 → 0 < contrast (V 0) (V 1) (V 2) D G →
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n*(fit z n ω-fit x n ω)/Real.sqrt (est n ω))^2)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare 1) := by
  intro u s w mean V S D G avg fit M contrast est ms hs center psd cov ia ib ic iz ix hd hg pos
  have joint := iidFittedIvOls P R ind ident x z y β mx mz my s ms (fun _ => rfl) (fun _ => rfl)
    hs center S psd cov iz ix hd hg
  have variance := EconometricsGuide.FeasibleGLS.scalarHausmanVariance P R
    (fun i j hij => ind.indepFun hij) ident x z u mx mz (by dsimp [u]; fun_prop) δ hδ md
    ia ib ic iz ix hd hg
  let l : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![D⁻¹,-G⁻¹]
  have eqn : l ⬝ᵥ S *ᵥ l = contrast (V 0) (V 1) (V 2) D G := by
    simp [l,S,contrast,dotProduct,mulVec,Fin.sum_univ_two,div_eq_mul_inv]
    ring
  have mr (i : ℕ) := (ident i).aemeasurable_fst
  have me (n : ℕ) : AEMeasurable (est n) P := by
    dsimp [est,contrast,M,avg,w,u]; fun_prop
  have law := scalarHausmanNull P _ est D G S psd joint (eqn.symm ▸ pos) (eqn.symm ▸ variance) me
  apply law.congr _ (ae_of_all _ fun _ => rfl)
  intro n
  apply ae_of_all
  intro ω
  change ((Real.sqrt n*(fit z n ω-β)-Real.sqrt n*(fit x n ω-β))/_ )^2 = _
  ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.ScoreCLT
/-- Triangular Gaussian reduced form in whitened instrument coordinates.
The structural error loads on U, and the first-stage error loads on both
U and V. Removing its U loading leaves a shifted standard Gaussian vector
independent of the structural score for any first-stage mean. -/
theorem clrReducedFormScores {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ) (U V : Ω → EuclideanSpace ℝ (Fin k))
    (ind : IndepFun U V P) (hu : HasLaw U (stdGaussian _) P)
    (hv : HasLaw V (stdGaussian _) P) (π : EuclideanSpace ℝ (Fin k))
    (β σ τ γ : ℝ) (hs : 0 < σ) (ht : 0 < τ) :
    let X := fun ω => π + γ • U ω + τ • V ω
    let Y := fun ω => β • X ω + σ • U ω
    let S := fun ω => σ⁻¹ • (Y ω - β • X ω)
    let T := fun ω => τ⁻¹ • (X ω - γ • S ω)
    HasLaw S (stdGaussian _) P ∧
      HasLaw T ((stdGaussian _).map (fun v => τ⁻¹ • π + v)) P ∧ IndepFun S T P := by
  intro X Y S T
  have sEq : S = U := by
    funext ω
    simp [S,Y,smul_smul,hs.ne']
  have tEq : T = (fun v => τ⁻¹ • π + v) ∘ V := by
    funext ω
    simp [T,X,sEq,smul_add,smul_smul,ht.ne',add_sub_right_comm]
  rw [sEq,tEq]
  have shift : Measurable (fun v : EuclideanSpace ℝ (Fin k) => τ⁻¹ • π + v) := by fun_prop
  refine ⟨hu,⟨shift.comp_aemeasurable hv.aemeasurable,?_⟩,?_⟩
  · rw [← AEMeasurable.map_map_of_aemeasurable shift.aemeasurable hv.aemeasurable,hv.map_eq]
  · exact ind.comp measurable_id shift
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace EconometricsGuide.ScoreCLT
/-- With q+1 whitened instruments and known reduced-form noise loadings,
the Gaussian CLR test at the true structural slope has exact rejection
probability α uniformly over the first-stage mean, including zero. -/
theorem clrGaussianReducedFormSize {Ω : Type*} [MeasurableSpace Ω] (q : ℕ)
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ k : ℝ → ℝ, Measurable k ∧ Antitone k ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (U V : Ω → EuclideanSpace ℝ (Fin (q+1)))
        (π : EuclideanSpace ℝ (Fin (q+1))) (β σ τ γ : ℝ),
        IndepFun U V P → HasLaw U (stdGaussian _) P → HasLaw V (stdGaussian _) P →
        0 < σ → 0 < τ →
        let X := fun ω => π + γ • U ω + τ • V ω
        let Y := fun ω => β • X ω + σ • U ω
        let S := fun ω => σ⁻¹ • (Y ω - β • X ω)
        let T := fun ω => τ⁻¹ • (X ω - γ • S ω)
        P {ω | k (‖T ω‖^2) < (‖S ω‖^2-‖T ω‖^2+
          Real.sqrt ((‖S ω‖^2-‖T ω‖^2)^2+4*⟪T ω,S ω⟫^2))/2} = ENNReal.ofReal α := by
  let base := (EuclideanSpace.basisFun (Fin (q+1)) ℝ).reindex
    (finSumFinEquiv : Fin q ⊕ Fin 1 ≃ Fin (q+1)).symm
  obtain ⟨k,mk,order,size⟩ := EconometricsGuide.ChowLaw.clrExactObserved (Ω := Ω) q base α ha hb
  refine ⟨k,mk,order,?_⟩
  intro P inst U V π β σ τ γ ind hu hv hσ hτ X Y S T
  obtain ⟨structural,first,independent⟩ := clrReducedFormScores P (q+1) U V ind hu hv π β σ τ γ hσ hτ
  exact size P _ T S first structural independent.symm
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Exactly identified multivariate IV and OLS. The two blocks of s are
the instrument-error and regressor-error scores. Both normalized score
ratios use empirical cross-moments from the very same observations. -/
theorem iidVectorIvOlsRatios {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z : Fin k → T → ℝ) (mx : ∀ j, Measurable (x j)) (mz : ∀ j, Measurable (z j))
    (s : T → EuclideanSpace ℝ (Fin k ⊕ Fin k)) (ms : Measurable s)
    (hx : MemLp (s ∘ R 0) 2 P) (center : ∫ ω, s (R 0 ω) ∂P = 0)
    (S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin k ⊕ Fin k), Var[fun ω => ⟪s (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (iz : ∀ i j, Integrable ((z i*x j) ∘ R 0) P) (ix : ∀ i j, Integrable ((x i*x j) ∘ R 0) P) :
    let gram := fun (a : Fin k → T → ℝ) (n : ℕ) ω => Matrix.of fun i j =>
      (∑ r ∈ range n, a i (R r ω)*x j (R r ω))/n
    let pop := fun (a : Fin k → T → ℝ) => Matrix.of fun i j => ∫ ω, a i (R 0 ω)*x j (R 0 ω) ∂P
    let score := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ r ∈ range n, s (R r ω)
    (∀ n, AEMeasurable (fun ω => ((((gram z n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ) : Fin k → Fin k → ℝ),(((gram x n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ) : Fin k → Fin k → ℝ))) P) →
    (pop z).det ≠ 0 → (pop x).det ≠ 0 →
    TendstoInDistribution (fun n ω => ((gram z n ω)⁻¹ *ᵥ (fun j => score n ω (.inl j)),
      (gram x n ω)⁻¹ *ᵥ (fun j => score n ω (.inr j)))) atTop
      (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) => ((pop z)⁻¹ *ᵥ (fun j => v (.inl j)),
        (pop x)⁻¹ *ᵥ (fun j => v (.inr j)))) (fun _ => P) (multivariateGaussian 0 S) := by
  intro gram pop score mg dz dx
  have mr (r : ℕ) := (ident r).aemeasurable_fst
  have ll (a : Fin k → T → ℝ) (ma : ∀ i, Measurable (a i))
      (hi : ∀ i j, Integrable ((a i*x j) ∘ R 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => gram a n ω) atTop (𝓝 (pop a)) := by
    have entry (i j) := strong_law_ae_real (fun r => (a i*x j) ∘ R r) (hi i j)
      (fun r l h => (ind.indepFun h).comp ((ma i).mul (mx j)) ((ma i).mul (mx j)))
      (fun r => (ident r).comp ((ma i).mul (mx j)))
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (entry i))] with ω h
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  let gain : ℕ → Ω → (Fin k → Fin k → ℝ) × (Fin k → Fin k → ℝ) := fun n ω => ((((gram z n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ) : Fin k → Fin k → ℝ),(((gram x n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ) : Fin k → Fin k → ℝ))
  let value : (Fin k → Fin k → ℝ) × (Fin k → Fin k → ℝ) := (((pop z)⁻¹ : Matrix (Fin k) (Fin k) ℝ),((pop x)⁻¹ : Matrix (Fin k) (Fin k) ℝ))
  change ∀ n, AEMeasurable (gain n) P at mg
  have stable : TendstoInMeasure P gain atTop (fun _ => value) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (mg n).aestronglyMeasurable)
    filter_upwards [ll z mz iz,ll x mx ix] with ω h1 h2
    have ci (A : Matrix (Fin k) (Fin k) ℝ) (rank : A.det ≠ 0) :=
      continuousAt_matrix_inv A (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ rank)
    exact ((ci _ dz).tendsto.comp h1).prodMk_nhds ((ci _ dx).tendsto.comp h2)
  have joint := iidScore P (fun r => s ∘ R r) hx center (ind.comp (fun _ => s) (fun _ => ms))
    (fun r => (ident r).comp ms) S psd cov
  let f := fun p : EuclideanSpace ℝ (Fin k ⊕ Fin k) ×
      ((Fin k → Fin k → ℝ) × (Fin k → Fin k → ℝ)) =>
    (p.2.1 *ᵥ (fun j => p.1 (.inl j)),p.2.2 *ᵥ (fun j => p.1 (.inr j)))
  exact joint.continuous_comp_prodMk_of_tendstoInMeasure_const (g := f) (by dsimp [f]; fun_prop) stable mg
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- The IV normal equations give this exact scaled slope identity whenever
the empirical instrument-regressor moment has full rank. Taking a=x gives OLS. -/
theorem vectorFittedScoreIdentity (k n : ℕ) (a x : ℕ → Fin k → ℝ)
    (y : ℕ → ℝ) (β : Fin k → ℝ) (hn : 0 < n) :
    let g := Matrix.of fun i j => (∑ r ∈ range n, a r i*x r j)/(n:ℝ)
    let rhs := fun i => (∑ r ∈ range n, a r i*y r)/(n:ℝ)
    let u := fun r => y r - x r ⬝ᵥ β
    let score := fun i => (Real.sqrt n)⁻¹ * ∑ r ∈ range n, a r i*u r
    IsUnit g.det → Real.sqrt n • (g⁻¹ *ᵥ rhs - β) = g⁻¹ *ᵥ score := by
  intro g rhs u score rank
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have balance : Real.sqrt n • (rhs - g *ᵥ β) = score := by
    funext i
    have cross : (g *ᵥ β) i = (∑ r ∈ range n, a r i*(x r ⬝ᵥ β))/(n:ℝ) := by
      simp only [g,mulVec,dotProduct,of_apply,div_mul_eq_mul_div,← sum_div,sum_mul,mul_sum]
      rw [sum_comm]
      simp [mul_assoc]
    change Real.sqrt n*(rhs i-(g *ᵥ β) i) = _
    rw [cross]
    simp only [rhs,score,u,mul_sub,sum_sub_distrib,← sub_div]
    have root := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
    nlinarith only [congrArg (fun v : ℝ => v*((∑ r ∈ range n,a r i*y r)-(∑ r ∈ range n,a r i*(x r ⬝ᵥ β)))) root]
  rw [← balance,mulVec_smul,mulVec_sub,mulVec_mulVec,nonsing_inv_mul _ rank,one_mulVec]
/-- Under iid sampling the finite-sample identity eventually holds almost
surely, even when some early samples have deficient rank. -/
theorem vectorFittedEventuallyScore {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (a x : Fin k → T → ℝ) (y : T → ℝ) (β : Fin k → ℝ)
    (ma : ∀ i, Measurable (a i)) (mx : ∀ i, Measurable (x i))
    (hi : ∀ i j, Integrable ((a i*x j) ∘ R 0) P) :
    let pop := Matrix.of fun i j => ∫ ω, a i (R 0 ω)*x j (R 0 ω) ∂P
    let gram := fun (n : ℕ) ω => Matrix.of fun i j => (∑ r ∈ range n, a i (R r ω)*x j (R r ω))/n
    let rhs := fun (n : ℕ) ω i => (∑ r ∈ range n, a i (R r ω)*y (R r ω))/n
    let u := fun r => y r - (fun j => x j r) ⬝ᵥ β
    pop.det ≠ 0 → ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsUnit (gram n ω).det ∧
      Real.sqrt n • ((gram n ω)⁻¹ *ᵥ rhs n ω - β) = (gram n ω)⁻¹ *ᵥ
        (fun i => (Real.sqrt n)⁻¹ * ∑ r ∈ range n, a i (R r ω)*u (R r ω)) := by
  intro pop gram rhs u rank
  have entry (i j) := strong_law_ae_real (fun r => (a i*x j) ∘ R r) (hi i j)
    (fun r l h => (ind.indepFun h).comp ((ma i).mul (mx j)) ((ma i).mul (mx j)))
    (fun r => (ident r).comp ((ma i).mul (mx j)))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (entry i))] with ω h
  have lim : Tendsto (fun n => gram n ω) atTop (𝓝 pop) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have det := ((show Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) by fun_prop).continuousAt.tendsto.comp lim).eventually_ne rank
  filter_upwards [det,eventually_gt_atTop 0] with n hg hn
  have unit := isUnit_iff_ne_zero.mpr hg
  exact ⟨unit,vectorFittedScoreIdentity k n (fun r i => a i (R r ω))
    (fun r i => x i (R r ω)) (fun r => y (R r ω)) β hn unit⟩
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Sampling law for the fitted exactly identified multivariate IV minus OLS
contrast, from iid observations and their stacked structural-error scores. -/
theorem iidVectorFittedDifference {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z : Fin k → T → ℝ) (mx : ∀ j, Measurable (x j)) (mz : ∀ j, Measurable (z j))
    (y : T → ℝ) (β : Fin k → ℝ) (my : Measurable y)
    (s : T → EuclideanSpace ℝ (Fin k ⊕ Fin k)) (ms : Measurable s)
    (sz : ∀ r i, s r (.inl i) = z i r * (y r - (fun j => x j r) ⬝ᵥ β))
    (sx : ∀ r i, s r (.inr i) = x i r * (y r - (fun j => x j r) ⬝ᵥ β))
    (hx : MemLp (s ∘ R 0) 2 P) (center : ∫ ω, s (R 0 ω) ∂P = 0)
    (S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin k ⊕ Fin k), Var[fun ω => ⟪s (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (iz : ∀ i j, Integrable ((z i*x j) ∘ R 0) P) (ix : ∀ i j, Integrable ((x i*x j) ∘ R 0) P) :
    let gram := fun (a : Fin k → T → ℝ) (n : ℕ) ω => Matrix.of fun i j =>
      (∑ r ∈ range n, a i (R r ω)*x j (R r ω))/n
    let pop := fun (a : Fin k → T → ℝ) => Matrix.of fun i j => ∫ ω, a i (R 0 ω)*x j (R 0 ω) ∂P
    let inv := fun a n ω => ((gram a n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ)
    let fit := fun a (n : ℕ) ω => inv a n ω *ᵥ (fun i => (∑ r ∈ range n, a i (R r ω)*y (R r ω))/n)
    (∀ n, AEMeasurable (fun ω => (inv z n ω,inv x n ω)) P) →
    (pop z).det ≠ 0 → (pop x).det ≠ 0 →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (fit z n ω - fit x n ω)) atTop
      (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) => (pop z)⁻¹ *ᵥ (fun j => v (.inl j)) -
        (pop x)⁻¹ *ᵥ (fun j => v (.inr j))) (fun _ => P) (multivariateGaussian 0 S) := by
  intro gram pop inv fit mg dz dx
  have joint := iidVectorIvOlsRatios P k R ind ident x z mx mz s ms hx center S psd cov iz ix mg dz dx
  have law := joint.continuous_comp (g := fun p => p.1-p.2) (by fun_prop)
  have mr (r : ℕ) := (ident r).aemeasurable_fst
  have mz' (n) : AEMeasurable (inv z n) P := (mg n).fst
  have mx' (n) : AEMeasurable (inv x n) P := (mg n).snd
  have mfit (a : Fin k → T → ℝ) (ma : ∀ i, Measurable (a i)) (n : ℕ)
      (mi : AEMeasurable (inv a n) P) : AEMeasurable (fit a n) P := by
    let rhs := fun ω i => (∑ r ∈ range n, a i (R r ω)*y (R r ω))/(n:ℝ)
    have mrhs : AEMeasurable rhs P := by
      apply AEMeasurable.of_eval
      intro i
      dsimp [rhs]; fun_prop
    exact (show Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => p.1 *ᵥ p.2) by fun_prop).measurable.comp_aemeasurable (mi.prodMk mrhs)
  have mf (n : ℕ) : AEMeasurable (fun ω => Real.sqrt n • (fit z n ω-fit x n ω)) P :=
    ((mfit z mz n (mz' n)).sub (mfit x mx n (mx' n))).const_smul (Real.sqrt n)
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ law _ mf
  apply tendstoInMeasure_of_tendsto_ae (fun n => ((mf n).sub (law.forall_aemeasurable n)).aestronglyMeasurable)
  filter_upwards [vectorFittedEventuallyScore P k R ind ident z x y β mz mx iz dz,
    vectorFittedEventuallyScore P k R ind ident x x y β mx mx ix dx] with ω hz ho
  apply tendsto_const_nhds.congr'
  filter_upwards [hz,ho] with n hi hj
  apply Eq.symm
  apply sub_eq_zero.mpr
  let v := (Real.sqrt n)⁻¹ • ∑ r ∈ range n, s (R r ω)
  change Real.sqrt n • (fit z n ω - fit x n ω) =
    inv z n ω *ᵥ (fun j => v (.inl j)) - inv x n ω *ᵥ (fun j => v (.inr j))
  rw [show fit z n ω-fit x n ω = (fit z n ω-β)-(fit x n ω-β) by abel,smul_sub,
    show Real.sqrt n • (fit z n ω-β) = _ from hi.2,
    show Real.sqrt n • (fit x n ω-β) = _ from hj.2]
  simp [v,inv,gram,WithLp.ofLp_sum,Finset.sum_apply,sz,sx]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Equation 9 for a rank-r limiting contrast. The covariance may be singular.
A left inverse of its Gaussian factor certifies the rank. Consistency of the
estimated generalized inverse is required on this rank stratum. -/
theorem feasibleHausmanRank {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k r : ℕ)
    (d : ℕ → Ω → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ)
    (L : Matrix (Fin r) (Fin k) ℝ) (left : L * B = 1)
    (G : Matrix (Fin k) (Fin k) ℝ)
    (gen : (B * Bᵀ) * G * (B * Bᵀ) = B * Bᵀ)
    (W : ℕ → Ω → Fin k → Fin k → ℝ)
    (law : TendstoInDistribution d atTop (fun z : EuclideanSpace ℝ (Fin r) => B *ᵥ z)
      (fun _ => P) (stdGaussian _))
    (cons : TendstoInMeasure P W atTop (fun _ => (G : Fin k → Fin k → ℝ)))
    (meas : ∀ n, AEMeasurable (W n) P) :
    TendstoInDistribution (fun n ω => d n ω ⬝ᵥ ((W n ω : Matrix _ _ ℝ) *ᵥ d n ω))
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare r) := by
  have right : Bᵀ * Lᵀ = 1 := by simpa using congrArg Matrix.transpose left
  have eqn := congrArg (fun a => L * a * Lᵀ) gen
  have white : Bᵀ * G * B = 1 := by
    have h : (L * B) * (Bᵀ * G * B) * (Bᵀ * Lᵀ) = (L * B) * (Bᵀ * Lᵀ) := by
      simpa only [Matrix.mul_assoc] using eqn
    simpa only [left,right,Matrix.one_mul,Matrix.mul_one] using h
  have mapped := law.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (Fin k → ℝ) × (Fin k → Fin k → ℝ) => p.1 ⬝ᵥ ((p.2 : Matrix _ _ ℝ) *ᵥ p.1))
    (by fun_prop) cons meas
  have quad (z : EuclideanSpace ℝ (Fin r)) :
      (B *ᵥ z) ⬝ᵥ G *ᵥ (B *ᵥ z) = ‖z‖^2 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      mulVec_mulVec, white, one_mulVec]
    simpa only [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq z).symm
  refine ⟨mapped.forall_aemeasurable,aemeasurable_id,?_⟩
  convert mapped.tendsto using 1
  simp only [Measure.map_id, quad,(EconometricsGuide.Wald.normSquareLaw r).map_eq]

/-- At full rank the ordinary inverse of the estimated covariance is a
feasible weight, even if some finite-sample covariance matrices are singular. -/
theorem feasibleHausmanFullRank {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (d : ℕ → Ω → Fin k → ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) (rank : B.det ≠ 0)
    (V : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (law : TendstoInDistribution d atTop (fun z : EuclideanSpace ℝ (Fin k) => B *ᵥ z)
      (fun _ => P) (stdGaussian _))
    (cons : ∀ i j, TendstoInMeasure P (fun n ω => V n ω i j) atTop (fun _ => (B * Bᵀ) i j))
    (meas : ∀ n, AEStronglyMeasurable (fun ω => (V n ω)⁻¹) P) :
    TendstoInDistribution (fun n ω => d n ω ⬝ᵥ ((V n ω)⁻¹ *ᵥ d n ω))
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare k) := by
  have det : (B * Bᵀ).det ≠ 0 := by simpa [Matrix.det_mul,Matrix.det_transpose] using mul_ne_zero rank rank
  have inv := EconometricsGuide.FeasibleGLS.gmmInverseWeight P k V _ det cons meas
  refine feasibleHausmanRank P k k d B B⁻¹ (Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr rank))
    (B * Bᵀ)⁻¹ ?_ (fun n ω => ((V n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ)) law inv ?_
  · rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det), Matrix.one_mul]
  · letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin k) (Fin k) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin k → ℝ))
    letI : BorelSpace (Matrix (Fin k) (Fin k) ℝ) := inferInstanceAs (BorelSpace (Fin k → Fin k → ℝ))
    exact fun n => (meas n).aemeasurable
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- A rectangular loading of a Gaussian score has the sandwich covariance
as its Gaussian law, including singular score and contrast covariances. -/
theorem gaussianContrastLaw {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix J I ℝ) (S : Matrix I I ℝ) (psd : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ I =>
      (WithLp.toLp 2 (A *ᵥ z) : EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (A * S * Aᵀ) := by
  have hp : (A * S * Aᵀ).PosSemidef := by simpa using psd.mul_mul_conjTranspose_same A
  let f := fun z : EuclideanSpace ℝ I => (WithLp.toLp 2 (A *ᵥ z) : EuclideanSpace ℝ J)
  have mf : Measurable f := by unfold f; fun_prop
  apply Measure.ext_of_charFun
  funext t
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 (Aᵀ *ᵥ t)
  have eqn (z : EuclideanSpace ℝ I) : ⟪f z,t⟫ = ⟪z,v⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,f,v,WithLp.ofLp_toLp,
      dotProduct_mulVec,mulVec_transpose]
  have cf : charFun ((multivariateGaussian 0 S).map f) t = charFun (multivariateGaussian 0 S) v := by
    rw [charFun_apply,charFun_apply,integral_map mf.aemeasurable (by fun_prop)]
    simp only [eqn]
  change charFun ((multivariateGaussian 0 S).map f) t = _
  rw [cf,charFun_multivariateGaussian psd,charFun_multivariateGaussian hp]
  have quad : v ⬝ᵥ S *ᵥ v = t ⬝ᵥ (A * S * Aᵀ) *ᵥ t := by
    simp only [v,WithLp.ofLp_toLp,← mulVec_mulVec]
    rw [dotProduct_mulVec t] 
    rw [mulVec_transpose]
  simp only [inner_zero_right,quad]

/-- A factorization of the contrast covariance suffices to identify its law
with the lower-dimensional standard-normal representation used in the test. -/
theorem hausmanFactorLimit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (k r : ℕ)
    (d : ℕ → Ω → Fin k → ℝ) (A : Matrix (Fin k) I ℝ) (S : Matrix I I ℝ)
    (psd : S.PosSemidef) (B : Matrix (Fin k) (Fin r) ℝ)
    (factor : A*S*Aᵀ = B*Bᵀ)
    (law : TendstoInDistribution d atTop (fun z : EuclideanSpace ℝ I => A *ᵥ z)
      (fun _ => P) (multivariateGaussian 0 S)) :
    TendstoInDistribution d atTop (fun z : EuclideanSpace ℝ (Fin r) => B *ᵥ z)
      (fun _ => P) (stdGaussian _) := by
  have eqn := gaussianContrastLaw A S psd
  have h := gaussianContrastLaw B 1 Matrix.PosSemidef.one
  rw [factor] at eqn
  simp only [multivariateGaussian_zero_one, Matrix.mul_one] at h
  have e := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin k)) => m.map WithLp.ofLp) (eqn.trans h.symm)
  have mf := (show Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → _) by fun_prop)
  change ((multivariateGaussian 0 S).map _).map _ = ((stdGaussian _).map _).map _ at e
  rw [Measure.map_map mf (show Measurable (fun z : EuclideanSpace ℝ I =>
    (WithLp.toLp 2 (A *ᵥ z) : EuclideanSpace ℝ (Fin k))) by fun_prop),
    Measure.map_map mf (show Measurable (fun z : EuclideanSpace ℝ (Fin r) =>
    (WithLp.toLp 2 (B *ᵥ z) : EuclideanSpace ℝ (Fin k))) by fun_prop)] at e
  simp only [Function.comp_def,WithLp.ofLp_toLp] at e
  refine ⟨law.forall_aemeasurable,by fun_prop,?_⟩
  convert law.tendsto using 1
  simp only [e]

/-- Rank-r Hausman null law for the two fitted estimators on the same iid
sample. The rank factor is for the sandwich of their common stacked score. -/
theorem iidVectorHausmanRank {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z : Fin k → T → ℝ) (mx : ∀ j, Measurable (x j)) (mz : ∀ j, Measurable (z j))
    (y : T → ℝ) (β : Fin k → ℝ) (my : Measurable y)
    (s : T → EuclideanSpace ℝ (Fin k ⊕ Fin k)) (ms : Measurable s)
    (sz : ∀ r i, s r (.inl i) = z i r * (y r - (fun j => x j r) ⬝ᵥ β))
    (sx : ∀ r i, s r (.inr i) = x i r * (y r - (fun j => x j r) ⬝ᵥ β))
    (hx : MemLp (s ∘ R 0) 2 P) (center : ∫ ω, s (R 0 ω) ∂P = 0)
    (S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin k ⊕ Fin k), Var[fun ω => ⟪s (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (iz : ∀ i j, Integrable ((z i*x j) ∘ R 0) P) (ix : ∀ i j, Integrable ((x i*x j) ∘ R 0) P) :
    let gram := fun (a : Fin k → T → ℝ) (n : ℕ) ω => Matrix.of fun i j =>
      (∑ r ∈ range n, a i (R r ω)*x j (R r ω))/n
    let pop := fun (a : Fin k → T → ℝ) => Matrix.of fun i j => ∫ ω, a i (R 0 ω)*x j (R 0 ω) ∂P
    let inv := fun a n ω => ((gram a n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ)
    let fit := fun a (n : ℕ) ω => inv a n ω *ᵥ (fun i => (∑ r ∈ range n, a i (R r ω)*y (R r ω))/n)
    (∀ n, AEMeasurable (fun ω => (inv z n ω,inv x n ω)) P) →
    (pop z).det ≠ 0 → (pop x).det ≠ 0 →
    let A : Matrix (Fin k) (Fin k ⊕ Fin k) ℝ := Matrix.of fun i =>
      Sum.elim ((pop z)⁻¹ i) (fun j => -((pop x)⁻¹ i j))
    ∀ (r : ℕ) (B : Matrix (Fin k) (Fin r) ℝ) (L : Matrix (Fin r) (Fin k) ℝ)
      (G : Matrix (Fin k) (Fin k) ℝ) (W : ℕ → Ω → Fin k → Fin k → ℝ),
      A*S*Aᵀ = B*Bᵀ → L*B = 1 → (B*Bᵀ)*G*(B*Bᵀ) = B*Bᵀ →
      TendstoInMeasure P W atTop (fun _ => (G : Fin k → Fin k → ℝ)) →
      (∀ n, AEMeasurable (W n) P) →
      TendstoInDistribution (fun (n : ℕ) ω =>
        let d := Real.sqrt n • (fit z n ω - fit x n ω)
        d ⬝ᵥ ((W n ω : Matrix _ _ ℝ) *ᵥ d)) atTop id (fun _ => P)
        (EconometricsGuide.Wald.chiSquare r) := by
  intro gram pop inv fit mg dz dx A r B L G W factor left gen cons mw
  have law := iidVectorFittedDifference P k R ind ident x z mx mz y β my s ms sz sx hx center S psd cov iz ix mg dz dx
  apply feasibleHausmanRank P k r _ B L left G gen W _ cons mw
  apply hausmanFactorLimit P k r _ A S psd B factor
  have eqn (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
      A *ᵥ v = (pop z)⁻¹ *ᵥ (fun j => v (.inl j)) - (pop x)⁻¹ *ᵥ (fun j => v (.inr j)) := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  simpa only [eqn] using law
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- When a fixed set of r contrast coordinates spans the limiting variation,
inverting its r-by-r covariance minor gives a feasible rank-r test. -/
theorem hausmanCovarianceMinor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k r : ℕ) (d : ℕ → Ω → Fin k → ℝ)
    (B : Matrix (Fin k) (Fin r) ℝ) (e : Fin r → Fin k)
    (rank : (B.submatrix e id).det ≠ 0) (V : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (law : TendstoInDistribution d atTop (fun z : EuclideanSpace ℝ (Fin r) => B *ᵥ z)
      (fun _ => P) (stdGaussian _))
    (cons : ∀ i j, TendstoInMeasure P (fun n ω => V n ω (e i) (e j)) atTop
      (fun _ => (B * Bᵀ) (e i) (e j)))
    (meas : ∀ n, AEStronglyMeasurable (fun ω => ((V n ω).submatrix e e)⁻¹) P) :
    TendstoInDistribution (fun n ω => (d n ω ∘ e) ⬝ᵥ (((V n ω).submatrix e e)⁻¹ *ᵥ (d n ω ∘ e)))
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare r) := by
  have reduced := law.continuous_comp (g := fun v : Fin k → ℝ => v ∘ e)
    (continuous_pi fun i => continuous_apply (e i))
  exact feasibleHausmanFullRank P r (fun n ω => d n ω ∘ e) (B.submatrix e id) rank
    (fun n ω => (V n ω).submatrix e e) reduced cons meas

/-- The fitted exactly identified iid IV and OLS estimates give a feasible
chi-square statistic using the inverse of a fixed nonsingular covariance minor. -/
theorem iidVectorHausmanMinor {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (x z : Fin k → T → ℝ) (mx : ∀ j, Measurable (x j)) (mz : ∀ j, Measurable (z j))
    (y : T → ℝ) (β : Fin k → ℝ) (my : Measurable y)
    (s : T → EuclideanSpace ℝ (Fin k ⊕ Fin k)) (ms : Measurable s)
    (sz : ∀ r i, s r (.inl i) = z i r * (y r - (fun j => x j r) ⬝ᵥ β))
    (sx : ∀ r i, s r (.inr i) = x i r * (y r - (fun j => x j r) ⬝ᵥ β))
    (hx : MemLp (s ∘ R 0) 2 P) (center : ∫ ω, s (R 0 ω) ∂P = 0)
    (S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ (Fin k ⊕ Fin k), Var[fun ω => ⟪s (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (iz : ∀ i j, Integrable ((z i*x j) ∘ R 0) P) (ix : ∀ i j, Integrable ((x i*x j) ∘ R 0) P) :
    let gram := fun (a : Fin k → T → ℝ) (n : ℕ) ω => Matrix.of fun i j =>
      (∑ r ∈ range n, a i (R r ω)*x j (R r ω))/n
    let pop := fun (a : Fin k → T → ℝ) => Matrix.of fun i j => ∫ ω, a i (R 0 ω)*x j (R 0 ω) ∂P
    let inv := fun a n ω => ((gram a n ω)⁻¹ : Matrix (Fin k) (Fin k) ℝ)
    let fit := fun a (n : ℕ) ω => inv a n ω *ᵥ (fun i => (∑ r ∈ range n, a i (R r ω)*y (R r ω))/n)
    (∀ n, AEMeasurable (fun ω => (inv z n ω,inv x n ω)) P) →
    (pop z).det ≠ 0 → (pop x).det ≠ 0 →
    let A : Matrix (Fin k) (Fin k ⊕ Fin k) ℝ := Matrix.of fun i =>
      Sum.elim ((pop z)⁻¹ i) (fun j => -((pop x)⁻¹ i j))
    ∀ (r : ℕ) (B : Matrix (Fin k) (Fin r) ℝ) (e : Fin r → Fin k)
      (V : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ),
      A*S*Aᵀ = B*Bᵀ → (B.submatrix e id).det ≠ 0 →
      (∀ i j, TendstoInMeasure P (fun n ω => V n ω (e i) (e j)) atTop
        (fun _ => (A*S*Aᵀ) (e i) (e j))) →
      (∀ n, AEStronglyMeasurable (fun ω => ((V n ω).submatrix e e)⁻¹) P) →
      TendstoInDistribution (fun (n : ℕ) ω =>
        let d := (Real.sqrt n • (fit z n ω - fit x n ω)) ∘ e
        d ⬝ᵥ (((V n ω).submatrix e e)⁻¹ *ᵥ d)) atTop id (fun _ => P)
        (EconometricsGuide.Wald.chiSquare r) := by
  intro gram pop inv fit mg dz dx A r B e V factor rank cons meas
  have law := iidVectorFittedDifference P k R ind ident x z mx mz y β my s ms sz sx hx center S psd cov iz ix mg dz dx
  apply hausmanCovarianceMinor P k r _ B e rank V _ (factor ▸ cons) meas
  apply hausmanFactorLimit P k r _ A S psd B factor
  have eqn (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
      A *ᵥ v = (pop z)⁻¹ *ᵥ (fun j => v (.inl j)) - (pop x)⁻¹ *ᵥ (fun j => v (.inr j)) := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  simpa only [eqn] using law
end EconometricsGuide.ScoreCLT
open Matrix
namespace EconometricsGuide.ScoreCLT
/-- The inverse covariance of r independent linear contrasts, lifted back to
the full parameter space, is a generalized inverse of the singular covariance. -/
theorem hausmanReducedWeight (k r : ℕ) (B : Matrix (Fin k) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin k) ℝ) (rank : (R*B).det ≠ 0) :
    let D := B * Bᵀ
    let G := Rᵀ * (R * D * Rᵀ)⁻¹ * R
    D * G * D = D := by
  intro D G
  let C := R * B
  have h : IsUnit C.det := isUnit_iff_ne_zero.mpr rank
  have ht : IsUnit Cᵀ.det := by simpa using h
  have gram : R * D * Rᵀ = C * Cᵀ := by simp [C,D,Matrix.mul_assoc]
  have unit : Bᵀ * G * B = 1 := by
    change Bᵀ * (Rᵀ * (R * D * Rᵀ)⁻¹ * R) * B = 1
    rw [gram]
    have eqn : Bᵀ * (Rᵀ * (C * Cᵀ)⁻¹ * R) * B = Cᵀ * (C * Cᵀ)⁻¹ * C := by
      simp [C,Matrix.mul_assoc]
    rw [eqn, Matrix.mul_inv_rev, ← Matrix.mul_assoc Cᵀ Cᵀ⁻¹ C⁻¹, Matrix.mul_nonsing_inv _ ht,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ h]
  calc
    D * G * D = B * (Bᵀ * G * B) * Bᵀ := by simp [D,Matrix.mul_assoc]
    _ = D := by rw [unit,Matrix.mul_one]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- A vector autoregressive score with common state marginals and centered iid
innovations has the long-run Gaussian law obtained by applying (I-R)⁻¹ to
the innovation limit. Dependence can persist at arbitrarily long lags. -/
theorem autoregressiveScoreLimit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (X e : ℕ → Ω → EuclideanSpace ℝ I)
    (R C : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (solve : ∀ v, C (v - R v) = v)
    (step : ∀ i, ∀ᵐ ω ∂P, X (i+1) ω = R (X i ω) + e i ω)
    (state : ∀ i, IdentDistrib (X i) (X 0) P P)
    (he : MemLp (e 0) 2 P) (center : ∫ ω, e 0 ω ∂P = 0)
    (ind : iIndepFun e P) (ident : ∀ i, IdentDistrib (e i) (e 0) P P)
    (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (variance : ∀ t : EuclideanSpace ℝ I, Var[fun ω => ⟪e 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ range n, X i ω)
      atTop C (fun _ => P) (multivariateGaussian 0 S) := by
  have h := commonMarginalDifferenceScore P e (fun n ω => -X n ω) he center ind ident S psd variance
    (fun n => (state n).comp (show Measurable (fun x : EuclideanSpace ℝ I => -x) by fun_prop))
  have law := h.continuous_comp C.continuous
  apply law.congr _ (.of_forall fun _ => rfl)
  intro n
  filter_upwards [ae_all_iff.mpr step] with ω hw
  change C ((Real.sqrt n)⁻¹ • ∑ i ∈ range n, (e i ω + (-X (i+1) ω - -X i ω))) = _
  rw [map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hw i,show e i ω + (-(R (X i ω) + e i ω) - -X i ω) = X i ω - R (X i ω) by abel,solve]

/-- The long-run covariance for the matrix recursion is C S Cᵀ, where
C is the inverse of I-R and S is the one-period innovation covariance. -/
theorem autoregressiveLongRunCovariance {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (X e : ℕ → Ω → EuclideanSpace ℝ I)
    (R : Matrix I I ℝ) (rank : IsUnit (1-R).det)
    (step : ∀ i, ∀ᵐ ω ∂P, X (i+1) ω = R.toEuclideanLin (X i ω) + e i ω)
    (state : ∀ i, IdentDistrib (X i) (X 0) P P)
    (he : MemLp (e 0) 2 P) (center : ∫ ω, e 0 ω ∂P = 0)
    (ind : iIndepFun e P) (ident : ∀ i, IdentDistrib (e i) (e 0) P P)
    (S : Matrix I I ℝ) (psd : S.PosSemidef)
    (variance : ∀ t : EuclideanSpace ℝ I, Var[fun ω => ⟪e 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    let C := ((1-R)⁻¹ : Matrix I I ℝ)
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ range n, X i ω)
      atTop id (fun _ => P) (multivariateGaussian 0 (C*S*Cᵀ)) := by
  intro C
  have solve (v : EuclideanSpace ℝ I) : C.toEuclideanLin (v - R.toEuclideanLin v) = v := by
    apply WithLp.ofLp_injective
    change C *ᵥ (v.ofLp - R *ᵥ v.ofLp) = v.ofLp
    rw [show v.ofLp - R *ᵥ v.ofLp = (1-R) *ᵥ v.ofLp by rw [sub_mulVec,one_mulVec],
      mulVec_mulVec,Matrix.nonsing_inv_mul _ rank,one_mulVec]
  have law := autoregressiveScoreLimit P X e R.toEuclideanLin.toContinuousLinearMap
    C.toEuclideanLin.toContinuousLinearMap solve step state he center ind ident S psd variance
  refine ⟨law.forall_aemeasurable,aemeasurable_id,?_⟩
  convert law.tendsto using 1
  have mapped := gaussianContrastLaw C S psd
  change (multivariateGaussian 0 S).map (⇑C.toEuclideanLin.toContinuousLinearMap) = _ at mapped
  simp only [Measure.map_id,mapped]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- A common independent shock multiplies every innovation. Centering and all
off-diagonal zero covariances survive the multiplication. The positive diagonal
second moment is the product of the two second moments. -/
theorem commonScaleScoreMoments {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (P : Measure A) (Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : A → ℝ) (u : ℕ → Ω → ℝ) (v : ℝ)
    (center : ∀ i, ∫ ω, u i ω ∂Q = 0)
    (mom : ∀ i j, ∫ ω, u i ω * u j ω ∂Q = if i=j then v else 0) :
    let X := fun i (p : A × Ω) => s p.1 * u i p.2
    (∀ i, ∫ p, X i p ∂P.prod Q = 0) ∧
    ∀ i j, ∫ p, X i p * X j p ∂P.prod Q =
      if i=j then (∫ a, s a ^ 2 ∂P)*v else 0 := by
  intro X
  constructor
  · intro i
    simp [X,integral_prod_mul,center]
  · intro i j
    have eqn (p : A × Ω) : X i p * X j p = s p.1^2 * (u i p.2 * u j p.2) := by dsimp [X]; ring
    simp_rw [eqn]
    rw [integral_prod_mul (fun a => s a ^ 2) (fun ω => u i ω * u j ω),mom]
    split <;> simp

/-- A common scale with a positive atom at zero precludes any atomless
Gaussian limit for the normalized sum, despite summable autocovariances. -/
theorem commonScaleNoGaussianLimit {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (P : Measure A) (Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : A → ℝ) (u : ℕ → Ω → ℝ) (mass : 0 < P {a | s a = 0})
    (v : NNReal) (hv : v ≠ 0) :
    ¬ TendstoInDistribution (fun (n : ℕ) (p : A × Ω) =>
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n, s p.1 * u i p.2) atTop id
      (fun _ => P.prod Q) (gaussianReal 0 v) := by
  intro h
  let Y := fun (n : ℕ) (p : A × Ω) => (Real.sqrt n)⁻¹ * ∑ i ∈ range n, s p.1 * u i p.2
  have closed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_singleton (x := (0:ℝ)))
  have lower (n : ℕ) : P {a | s a = 0} ≤ ((P.prod Q).map (Y n)) {0} := by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (measurableSet_singleton _)]
    calc
      _ = (P.prod Q) ({a | s a = 0} ×ˢ (univ : Set Ω)) := by simp
      _ ≤ _ := measure_mono fun p hp => by simpa [Y,show s p.1 = 0 from hp.1]
  have low : P {a | s a = 0} ≤ atTop.limsup (fun n => ((P.prod Q).map (Y n)) {0}) := le_limsup_of_frequently_le (Frequently.of_forall lower)
  haveI : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  change atTop.limsup (fun n => ((P.prod Q).map (Y n)) {0}) ≤ ((gaussianReal 0 v).map id) {0} at closed
  exact (not_le_of_gt mass) (low.trans (by simpa only [Measure.map_id, measure_singleton] using closed))

/-- Turning all iid innovations on or off with one independent event gives
a weakly stationary white-noise covariance sequence and no nondegenerate
Gaussian normalized-sum limit. -/
theorem switchedWhiteNoise {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (P : Measure A) (Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (E : Set A) (mE : MeasurableSet E) (on : 0 < P.real E) (off : 0 < P Eᶜ)
    (u : ℕ → Ω → ℝ) (ind : iIndepFun u Q) (mu : ∀ i, Measurable (u i))
    (hu : ∀ i, MemLp (u i) 2 Q) (center : ∀ i, ∫ ω, u i ω ∂Q = 0)
    (v : ℝ) (pos : 0 < v) (second : ∀ i, ∫ ω, u i ω ^ 2 ∂Q = v) :
    let X := fun i (p : A × Ω) => E.indicator (fun _ => (1:ℝ)) p.1 * u i p.2
    (∀ i, MemLp (X i) 2 (P.prod Q)) ∧ (∀ i, ∫ p, X i p ∂P.prod Q = 0) ∧ 0 < P.real E*v ∧
    (∀ i j, ∫ p, X i p * X j p ∂P.prod Q = if i=j then P.real E*v else 0) ∧
    ∀ w : NNReal, w ≠ 0 → ¬ TendstoInDistribution (fun (n : ℕ) p =>
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n, X i p) atTop id (fun _ => P.prod Q) (gaussianReal 0 w) := by
  intro X
  let s := E.indicator (fun _ => (1:ℝ))
  have mom i j : ∫ ω, u i ω * u j ω ∂Q = if i=j then v else 0 := by
    by_cases ij : i=j
    · subst j; simp [← sq,second]
    · have h := (ind.indepFun ij).integral_mul_eq_mul_integral (mu i).aestronglyMeasurable
        (mu j).aestronglyMeasurable
      simpa [Pi.mul_apply,ij,center] using h
  have lp i : MemLp (X i) 2 (P.prod Q) := by
    have h := (hu i).comp_measurePreserving (measurePreserving_snd (μ := P) (ν := Q))
    have eqn : X i = (Prod.fst ⁻¹' E).indicator (u i ∘ Prod.snd) := by
      funext p; by_cases hp : p.1 ∈ E <;> simp [X,hp]
    rw [eqn]
    exact h.indicator (measurable_fst mE).nullMeasurableSet
  have moments := commonScaleScoreMoments P Q s u v center mom
  have mass : P Eᶜ ≤ P {a | s a = 0} := measure_mono fun a ha => indicator_of_notMem ha _
  have scale : ∫ a, s a ^ 2 ∂P = P.real E := by
    have eqn a : s a ^ 2 = s a := by by_cases h : a ∈ E <;> simp [s,h]
    simp_rw [eqn]
    simp [s,integral_indicator mE]
  exact ⟨lp,moments.1,mul_pos on pos,by simpa only [scale] using moments.2,
    fun w hw => commonScaleNoGaussianLimit P Q s u (off.trans_le mass) w hw⟩
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- Normal interval coverage for a pooled scalar coefficient. The within
and between components may depend on the same imputations and data. The
variance assumptions concern the sample-size-scaled components. -/
theorem pooledIntervalCoverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) (θ c : ℝ) (hc : 0 ≤ c)
    (fit : ℕ → Ω → Fin M → ℝ) (W B : ℕ → Ω → ℝ) (w b : ℝ)
    (v : NNReal) (hv : 0 < v) (cal : w+(1+1/(M:ℝ))*b = v)
    (cw : TendstoInMeasure P W atTop (fun _ => w))
    (cb : TendstoInMeasure P B atTop (fun _ => b))
    (mw : ∀ n, AEMeasurable (W n) P) (mb : ∀ n, AEMeasurable (B n) P) :
    let est := fun n ω => (∑ i, fit n ω i)/(M:ℝ)
    let V := fun n ω => W n ω+(1+1/(M:ℝ))*B n ω
    (∀ n, 0 < n → ∀ᵐ ω ∂P, 0 < V n ω) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(est n ω-θ)) atTop id
      (fun _ => P) (gaussianReal 0 v) →
    Tendsto (fun (n : ℕ) => P {ω | θ ∈ Icc (est n ω-c*Real.sqrt (V n ω)/Real.sqrt n)
      (est n ω+c*Real.sqrt (V n ω)/Real.sqrt n)}) atTop (𝓝 ((gaussianReal 0 1) (Icc (-c) c))) := by
  intro est V pos law
  have mv (n : ℕ) : AEMeasurable (V n) P := (mw n).add ((mb n).const_mul _)
  have cv : TendstoInMeasure P V atTop (fun _ => (v:ℝ)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mv n).aestronglyMeasurable)).2
    intro ns hn
    obtain ⟨js,hj,h₁⟩ := (cw.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨rs,hr,h₂⟩ := (cb.comp (hn.comp hj).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨js ∘ rs,hj.comp hr,?_⟩
    filter_upwards [h₁,h₂] with ω h k
    rw [← cal]
    exact (h.comp hr.tendsto_atTop).add (k.const_mul _)
  have pivot := EconometricsGuide.Wald.studentizedContrast P _ V v hv law cv mv
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hf : (gaussianReal 0 1) (frontier (Icc (-c) c)) = 0 := by
    rw [frontier_Icc (by linarith : -c ≤ c)]
    exact ((Set.finite_singleton c).insert (-c)).measure_zero _
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' pivot.tendsto
    (E := Icc (-c) c) (by change ((gaussianReal 0 1).map id) _ = 0; rwa [Measure.map_id])
  simp only [Measure.map_id] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ((P.map _) (Icc (-c) c)) = _
  rw [Measure.map_apply_of_aemeasurable (pivot.forall_aemeasurable n) measurableSet_Icc]
  apply measure_congr
  filter_upwards [pos n hn] with ω h
  have hn' : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs := Real.sqrt_pos.mpr h
  change (-c ≤ Real.sqrt n*(est n ω-θ)/Real.sqrt (V n ω) ∧ _ ≤ c) ↔ (_ ≤ θ ∧ θ ≤ _)
  rw [le_div_iff₀ hs,div_le_iff₀ hs]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> field_simp [hn'.ne'] at * <;> nlinarith

/-- With the actual within-imputation average and sample variance of the
imputed coefficient estimates, the unscaled Rubin interval has the calibrated
normal coverage when its scaled components consistently estimate their limits. -/
theorem rubinComputedInterval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) (hM : 1 < M) (θ c : ℝ) (hc : 0 ≤ c)
    (fit se2 : ℕ → Ω → Fin M → ℝ) (w b : ℝ) (v : NNReal) (hv : 0 < v)
    (cal : w+(1+1/(M:ℝ))*b = v) :
    let avg := fun n ω => (∑ i, fit n ω i)/(M:ℝ)
    let within := fun n ω => (∑ i, se2 n ω i)/(M:ℝ)
    let between := fun n ω => (∑ i, (fit n ω i-avg n ω)^2)/((M:ℝ)-1)
    let total := fun n ω => within n ω+(1+1/(M:ℝ))*between n ω
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(avg n ω-θ)) atTop id
      (fun _ => P) (gaussianReal 0 v) →
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)*within n ω) atTop (fun _ => w) →
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)*between n ω) atTop (fun _ => b) →
    (∀ n, AEMeasurable (within n) P) → (∀ n, AEMeasurable (between n) P) →
    (∀ n, ∀ᵐ ω ∂P, 0 < total n ω) →
    Tendsto (fun n => P {ω | θ ∈ Icc (avg n ω-c*Real.sqrt (total n ω))
      (avg n ω+c*Real.sqrt (total n ω))}) atTop (𝓝 ((gaussianReal 0 1) (Icc (-c) c))) := by
  intro avg within between total law cw cb mw mb pos
  let W := fun (n : ℕ) ω => (n:ℝ)*within n ω
  let B := fun (n : ℕ) ω => (n:ℝ)*between n ω
  have idv (n : ℕ) (ω : Ω) : W n ω+(1+1/(M:ℝ))*B n ω = n*total n ω := by
    dsimp [W,B,total]; ring
  have cp (n : ℕ) (hn : 0 < n) : ∀ᵐ ω ∂P, 0 < W n ω+(1+1/(M:ℝ))*B n ω := by
    filter_upwards [pos n] with ω h
    rw [idv]
    exact mul_pos (Nat.cast_pos.mpr hn) h
  have h := pooledIntervalCoverage P M θ c hc fit W B w b v hv cal cw cb
    (fun n => (mw n).const_mul _) (fun n => (mb n).const_mul _) cp law
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have scale (ω : Ω) : c*Real.sqrt (W n ω+(1+1/(M:ℝ))*B n ω)/Real.sqrt n =
      c*Real.sqrt (total n ω) := by
    rw [idv n,Real.sqrt_mul (Nat.cast_nonneg n)]
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'] <;> ring
  simp only [scale,avg]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- With serially orthogonal level shocks, adjacent differences have a
negative cross moment equal in magnitude to the shared shock's second
moment. Differences separated by at least two dates have zero cross moment. -/
theorem panelDifferenceLagMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (lp : ∀ t, MemLp (e t) 2 P)
    (mom : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i=j then v i else 0)
    (t j : ℕ) (hj : 0<j) :
    ∫ ω, (e (t+1) ω-e t ω)*(e (t+j+1) ω-e (t+j) ω) ∂P =
      if j=1 then -v (t+1) else 0 := by
  have prod (a b : ℕ) : Integrable (fun ω => e a ω * e b ω) P := (lp a).integrable_mul (lp b)
  simp_rw [sub_mul,mul_sub]
  have h := integral_sub ((prod (t+1) (t+j+1)).sub (prod (t+1) (t+j)))
    ((prod t (t+j+1)).sub (prod t (t+j)))
  simp only [Pi.sub_apply] at h
  rw [h,integral_sub (prod (t+1) (t+j+1)) (prod (t+1) (t+j)),
    integral_sub (prod t (t+j+1)) (prod t (t+j))]
  simp only [mom]
  by_cases h : j=1
  · subst j; simp [show t ≠ t+1+1 by omega]
  · simp [h,Ne.symm h,hj.ne',show t+1 ≠ t+j+1 by omega,show t+1 ≠ t+j by omega,
      show t ≠ t+j+1 by omega,show t ≠ t+j by omega]

/-- Each independent panel contributes its whole fixed-T lag-two sum.
Studentization uses the variance of that panel sum and allows dependence
between overlapping products within a panel. -/
theorem panelOracleAR2 {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (e : ℕ → T → ℝ) (me : ∀ t, Measurable (e t)) (K : ℕ) (v : ℕ → ℝ)
    (lp : ∀ t, MemLp (e t ∘ R 0) 2 P)
    (mom : ∀ i j, ∫ ω, e i (R 0 ω)*e j (R 0 ω) ∂P = if i=j then v i else 0)
    (V : ℕ → Ω → ℝ) :
    let diff := fun t z => e (t+1) z-e t z
    let score := fun z => ∑ t ∈ range K, diff t z*diff (t+2) z
    let var := Var[score ∘ R 0;P].toNNReal
    MemLp (score ∘ R 0) 2 P → 0<var →
    TendstoInMeasure P V atTop (fun _ => (var:ℝ)) → (∀ n, AEMeasurable (V n) P) →
    TendstoInDistribution (fun (n : ℕ) ω =>
      ((Real.sqrt n)⁻¹ * ∑ i ∈ range n, score (R i ω))/Real.sqrt (V n ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  intro diff score var hs hv cv mv
  have ms : Measurable score := by dsimp [score,diff]; fun_prop
  have zero : ∫ ω, score (R 0 ω) ∂P = 0 := by
    change ∫ ω, ∑ t ∈ range K, diff t (R 0 ω)*diff (t+2) (R 0 ω) ∂P = 0
    rw [integral_finsetSum]
    · apply sum_eq_zero
      intro t _
      simpa [diff] using panelDifferenceLagMoment P (fun t ω => e t (R 0 ω)) v lp mom t 2 (by decide)
    · intro t _
      exact ((lp _).sub (lp _)).integrable_mul ((lp _).sub (lp _))
  have law := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun i ω => score (R i ω)) (P := P) (show HasLaw id (gaussianReal 0 var) (gaussianReal 0 var) from ⟨aemeasurable_id,Measure.map_id⟩) hs
    (ind.comp (fun _ => score) (fun _ => ms)) (fun i => (ident i).comp ms)
  apply EconometricsGuide.Wald.studentizedContrast P _ V var hv _ cv mv
  simpa only [zero,mul_zero,sub_zero] using law

/-- Substituting fitted residuals into the lag-two diagnostic introduces
two score-regressor cross products and a quadratic remainder. -/
theorem fittedPanelAR2Expansion (K : ℕ) (u x : ℕ → ℝ) (δ : ℝ) :
    let res := fun t => u t - x t*δ
    (∑ t ∈ range K, res t*res (t+2)) =
      (∑ t ∈ range K, u t*u (t+2)) -
      δ*(∑ t ∈ range K, (x t*u (t+2)+x (t+2)*u t)) +
      δ^2*(∑ t ∈ range K, x t*x (t+2)) := by
  intro res
  have eqn t : res t*res (t+2) = u t*u (t+2) -
      δ*(x t*u (t+2)+x (t+2)*u t) + δ^2*(x t*x (t+2)) := by dsimp [res]; ring
  simp only [eqn,sum_add_distrib,sum_sub_distrib,← mul_sum]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- Null distribution of the diagnostic computed from fitted differenced
residuals. The joint root-n law carries the covariance of the lag-two score
with the slope estimator. The derivative includes both regressor positions. -/
theorem fittedPanelAR2Null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℕ) (u x : ℕ → Ω → ℕ → ℝ) (δ V : ℕ → Ω → ℝ) (a : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef) :
    let U := fun i ω => ∑ t ∈ range K, u i ω t*u i ω (t+2)
    let A := fun i ω => ∑ t ∈ range K, (x i ω t*u i ω (t+2)+x i ω (t+2)*u i ω t)
    let B := fun i ω => ∑ t ∈ range K, x i ω t*x i ω (t+2)
    let loading := fun (n : ℕ) ω =>
      ((∑ i ∈ range n, A i ω)-δ n ω*(∑ i ∈ range n, B i ω))/(n:ℝ)
    let fit := fun n i ω t => u i ω t - x i ω t*δ n ω
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1,-a]
    let var := w ⬝ᵥ S *ᵥ w
    TendstoInDistribution (fun (n : ℕ) ω => ((Real.sqrt n)⁻¹*(∑ i ∈ range n,U i ω),
      Real.sqrt n*δ n ω)) atTop (fun z : EuclideanSpace ℝ (Fin 2) => (z 0,z 1))
      (fun _ => P) (multivariateGaussian 0 S) →
    TendstoInMeasure P loading atTop (fun _ => a) → (∀ n, AEMeasurable (loading n) P) →
    0<var → TendstoInMeasure P V atTop (fun _ => var) → (∀ n, AEMeasurable (V n) P) →
    TendstoInDistribution (fun (n : ℕ) ω =>
      ((Real.sqrt n)⁻¹*(∑ i ∈ range n, ∑ t ∈ range K, fit n i ω t*fit n i ω (t+2))) /
        Real.sqrt (V n ω)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  intro U A B loading fit w var joint lim ml pos cv mv
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  have law := joint.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (ℝ × ℝ) × ℝ => p.1.1-p.1.2*p.2) (by fun_prop) lim ml
  have eqn : (fun z : EuclideanSpace ℝ (Fin 2) => z 0-z 1*a) = innerSL ℝ w := by
    funext z
    change _ = ⟪w,z⟫
    simp [PiLp.inner_apply,Fin.sum_univ_two,w]; ring
  have mean : ∫ z, (innerSL ℝ w) z ∂G = 0 := by
    rw [(innerSL ℝ w).integral_comp_id_comm IsGaussian.integrable_id]; simp [G]
  have variance : Var[⇑(innerSL ℝ w);G] = var := by
    change Var[fun z => ⟪w,z⟫;G] = _
    rw [← covariance_self,← covarianceBilin_apply_eq_cov,covarianceBilin_multivariateGaussian psd]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  have maplaw := IsGaussian.map_eq_gaussianReal (μ := G) (innerSL ℝ w)
  rw [mean,variance] at maplaw
  have normal : TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt n)⁻¹*(∑ i ∈ range n,U i ω) - Real.sqrt n*δ n ω*loading n ω)
      atTop id (fun _ => P) (gaussianReal 0 var.toNNReal) := by
    refine ⟨law.forall_aemeasurable,aemeasurable_id,?_⟩
    convert law.tendsto using 1
    simp [Function.comp_def,eqn,← maplaw,G]
  have student := EconometricsGuide.Wald.studentizedContrast P _ V var.toNNReal
    (Real.toNNReal_pos.mpr pos) normal (by simpa [max_eq_left pos.le] using cv) mv
  apply student.congr _ (.of_forall fun _ => rfl)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  apply congrArg (fun z : ℝ => z / Real.sqrt (V n ω))
  have row i := fittedPanelAR2Expansion K (u i ω) (x i ω) (δ n ω)
  change _ = (Real.sqrt n)⁻¹ * ∑ i ∈ range n, ∑ t ∈ range K, fit n i ω t * fit n i ω (t+2)
  simp_rw [show ∀ i, (∑ t ∈ range K, fit n i ω t * fit n i ω (t+2)) =
    U i ω - δ n ω*A i ω + (δ n ω)^2*B i ω from row]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,loading]
  by_cases hn : n=0
  · simp [hn]
  have sq := Real.sq_sqrt (Nat.cast_nonneg n)
  have hr := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
  field_simp [hr,(Nat.cast_ne_zero.mpr hn : (n:ℝ) ≠ 0)]
  linear_combination (δ n ω * ((δ n ω)*(∑ i ∈ range n,B i ω)-(∑ i ∈ range n,A i ω))) * sq

/-- For independent panels the fitted derivative loading converges to
the expected sum of the two score-regressor cross products. -/
theorem panelAR2LoadingLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (A B : T → ℝ) (ma : Measurable A) (mb : Measurable B)
    (ia : Integrable (A ∘ R 0) P) (ib : Integrable (B ∘ R 0) P)
    (δ : ℕ → Ω → ℝ) (md : ∀ n, AEMeasurable (δ n) P)
    (cons : TendstoInMeasure P δ atTop (fun _ => 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      ((∑ i ∈ range n, A (R i ω))-δ n ω*(∑ i ∈ range n, B (R i ω)))/(n:ℝ))
      atTop (fun _ => ∫ ω, A (R 0 ω) ∂P) := by
  let avg := fun (f : T → ℝ) (n : ℕ) ω => (∑ i ∈ range n, f (R i ω))/(n:ℝ)
  have ll (f : T → ℝ) (mf : Measurable f) (hi : Integrable (f ∘ R 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => avg f n ω) atTop (𝓝 (∫ ω, f (R 0 ω) ∂P)) :=
    strong_law_ae_real (fun i => f ∘ R i) hi
      (fun i j h => (ind.indepFun h).comp mf mf) (fun i => (ident i).comp mf)
  have mR (i : ℕ) := (ident i).aemeasurable_fst
  have mA (i : ℕ) := ma.comp_aemeasurable (mR i)
  have mB (i : ℕ) := mb.comp_aemeasurable (mR i)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (show AEMeasurable _ P by fun_prop).aestronglyMeasurable)).2
  intro ns hn
  obtain ⟨js,hj,hd⟩ := (cons.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js,hj,?_⟩
  filter_upwards [hd,ll A ma ia,ll B mb ib] with ω d a b
  have seq := (hn.comp hj).tendsto_atTop
  simpa only [avg,Function.comp_def,zero_mul,sub_zero,sub_div,mul_div_assoc] using
    (a.comp seq).sub (d.mul (b.comp seq))
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Matrix Finset RealInnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace EconometricsGuide.ScoreCLT

/-- A full-rank whitened q-by-k moment Jacobian leaves q-k tested directions. -/
theorem panelJDegrees (q k : ℕ) (B : Matrix (Fin q) (Fin k) ℝ)
    (rank : (Bᵀ*B).det ≠ 0) :
    Module.finrank ℝ (Matrix.toLpLin 2 2 B).rangeᗮ = q-k := by
  let f := Matrix.toLpLin 2 2 B
  have inj : Function.Injective f := by
    intro x y he
    have eqn : B *ᵥ x.ofLp = B *ᵥ y.ofLp := congrArg WithLp.ofLp he
    have h := congrArg (fun v => (Bᵀ*B)⁻¹ *ᵥ (Bᵀ *ᵥ v)) eqn
    simp only [mulVec_mulVec,← Matrix.mul_assoc] at h
    apply WithLp.ofLp_injective
    simpa only [Matrix.mul_assoc (Bᵀ*B)⁻¹ Bᵀ B,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr rank),one_mulVec] using h
  have dim := f.range.finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj inj] at dim
  simp only [finrank_euclideanSpace_fin] at dim
  change Module.finrank ℝ f.rangeᗮ = _
  omega

/-- Efficient panel GMM overidentification test. Each score sums the
instrument moments over all dates of one independent panel. The covariance
and weight therefore include cross-date terms within the panel. -/
theorem panelOveridentification {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (q k K : ℕ) (g : ℕ → T → EuclideanSpace ℝ (Fin q))
    (mg : ∀ t, Measurable (g t)) (lp : ∀ t, MemLp (g t ∘ R 0) 2 P)
    (valid : ∀ t, ∫ ω, g t (R 0 ω) ∂P = 0)
    (S : Matrix (Fin q) (Fin q) ℝ) (L : EuclideanSpace ℝ (Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin q))
    (D : Matrix (Fin q) (Fin k) ℝ) :
    let X := fun i ω => ∑ t ∈ range K, g t (R i ω)
    let H := (Matrix.toLpLin 2 2).symm L.toLinearMap
    let score := fun (n : ℕ) ω => ((Real.sqrt n)⁻¹ • ∑ i ∈ range n, X i ω).ofLp
    (∀ t : EuclideanSpace ℝ (Fin q), Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t) →
    (∀ t : EuclideanSpace ℝ (Fin q), (L.toContinuousLinearMap.adjoint t) ⬝ᵥ S *ᵥ
      (L.toContinuousLinearMap.adjoint t) = t ⬝ᵥ t) →
    ((H*D)ᵀ*(H*D)).det ≠ 0 →
    ∀ fit : ℕ → Ω → Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ,
      TendstoInMeasure P fit atTop (fun _ => (D,Hᵀ*H)) →
      (∀ n, AEStronglyMeasurable (fun ω => EconometricsGuide.FeasibleGLS.jMatrix (fit n ω).1 (fit n ω).2) P) →
      TendstoInDistribution (fun n ω => score n ω ⬝ᵥ
        (EconometricsGuide.FeasibleGLS.jMatrix (fit n ω).1 (fit n ω).2 *ᵥ score n ω))
        atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare (q-k)) := by
  intro X H score cov white rank fit cons meas
  let s := fun z => ∑ t ∈ range K, g t z
  have ms : Measurable s := by dsimp [s]; fun_prop
  have hx : MemLp (X 0) 2 P := memLp_finsetSum (range K) fun t _ => lp t
  have center : ∫ ω, X 0 ω ∂P = 0 := by
    dsimp [X]
    have h := integral_finsetSum (range K) fun t _ => (lp t).integrable (by norm_num : 1 ≤ (2:ENNReal))
    simp only [Function.comp_apply] at h
    rw [h]
    simp [valid]
  have law := iidRawJ P q k X hx center (ind.comp (fun _ => s) (fun _ => ms))
    (fun i => (ident i).comp ms) S cov L white D rank fit cons meas
  rwa [← panelJDegrees q k (H*D) rank]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- The mean squared fitted panel influence is a finite quadratic form
in the empirical second moments, even when all loadings use the same panels. -/
private theorem empiricalSquareLimit {I : Type*} [Fintype I]
    (F : ℕ → I → ℝ) (b : ℕ → I → ℝ) (a : I → ℝ) (S : I → I → ℝ)
    (mom : ∀ i j, Tendsto (fun (n : ℕ) =>
      (∑ t ∈ range n, F t i*F t j)/(n:ℝ)) atTop (𝓝 (S i j)))
    (coef : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (a i))) :
    Tendsto (fun (n : ℕ) => (∑ t ∈ range n, (∑ i, b n i*F t i)^2)/(n:ℝ))
      atTop (𝓝 (∑ i, ∑ j, a i*a j*S i j)) := by
  have lim := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    ((coef i).mul (coef j)).mul (mom i j)
  apply lim.congr
  intro n
  simp only [Pi.mul_apply,← mul_div_assoc,← sum_div,mul_sum]
  apply congrArg (fun x : ℝ => x/n)
  simp only [sq,sum_mul,mul_sum]
  calc
    _ = ∑ t ∈ range n, ∑ i, ∑ j, b n i*b n j*(F t i*F t j) := by
      symm; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = _ := by apply sum_congr rfl; intro t _; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- For scalar exactly identified IV, use five per-panel sums in order:
lag-two residual products, their derivative cross terms, lag-two regressor
products, instrument times residual, and instrument times regressor.
The IV slope error is the fourth sample mean divided by the fifth. The
estimated diagnostic variance averages squared corrected panel influences. -/
theorem panelIVAR2Variance {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P) (ident : ∀ i, IdentDistrib (R i) (R 0) P P)
    (F : Fin 5 → T → ℝ) (mf : ∀ i, Measurable (F i)) (lp : ∀ i, MemLp (F i ∘ R 0) 2 P) :
    let m := fun i => ∫ ω, F i (R 0 ω) ∂P
    let avg := fun (n : ℕ) ω i => (∑ t ∈ range n, F i (R t ω))/(n:ℝ)
    let d := fun n ω => avg n ω 3 / avg n ω 4
    let l := fun n ω => (avg n ω 1 - 2*d n ω*avg n ω 2)/avg n ω 4
    let a : Fin 5 → ℝ := ![1,0,0,-(m 1/m 4),0]
    m 3 = 0 → m 4 ≠ 0 →
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) =>
      (∑ t ∈ range n,
        ((F 0 (R t ω) - d n ω*F 1 (R t ω) + (d n ω)^2*F 2 (R t ω)) -
          l n ω*(F 3 (R t ω) - d n ω*F 4 (R t ω)))^2)/(n:ℝ))
      atTop (𝓝 (∑ i, ∑ j, a i*a j*(∫ ω, F i (R 0 ω)*F j (R 0 ω) ∂P))) := by
  intro m avg d l a center rank
  have ll (f : T → ℝ) (me : Measurable f) (hi : Integrable (f ∘ R 0) P) :=
    strong_law_ae_real (fun i => f ∘ R i) hi
      (fun i j h => (ind.indepFun h).comp me me) (fun i => (ident i).comp me)
  have means i := ll (F i) (mf i) ((lp i).integrable (by norm_num))
  have moments i j := ll (fun z => F i z*F j z) ((mf i).mul (mf j)) ((lp i).integrable_mul (lp j))
  filter_upwards [ae_all_iff.mpr means,ae_all_iff.mpr (fun i => ae_all_iff.mpr (moments i))] with ω hm hs
  have hmean i : Tendsto (fun n => avg n ω i) atTop (𝓝 (m i)) := hm i
  have hd : Tendsto (fun n => d n ω) atTop (𝓝 0) := by simpa only [d,Pi.div_def,center,zero_div] using (hmean 3).div (hmean 4) rank
  have hl : Tendsto (fun n => l n ω) atTop (𝓝 (m 1/m 4)) := by
    simpa only [l,Pi.div_def,mul_zero,zero_mul,sub_zero] using ((hmean 1).sub (((tendsto_const_nhds (x := (2:ℝ))).mul hd).mul (hmean 2))).div (hmean 4) rank
  let b := fun n => ![1,-d n ω,(d n ω)^2,-l n ω,l n ω*d n ω]
  have coef (i : Fin 5) : Tendsto (fun n => b n i) atTop (𝓝 (a i)) := by
    fin_cases i <;> simp [b,a]
    all_goals first | exact tendsto_const_nhds | simpa using hd.neg | simpa using hd.pow 2 | exact hl.neg | exact hl | simpa using hl.mul hd
  have law := empiricalSquareLimit (fun t i => F i (R t ω)) b a _ hs coef
  apply law.congr
  intro n
  apply congrArg (fun z : ℝ => z/n)
  apply sum_congr rfl
  intro t _
  congr 1
  simp [Fin.sum_univ_succ,b]; ring

/-- Under both null moments the target of the feasible variance is the
variance of the lag-two score corrected for the IV slope influence. -/
theorem panelIVAR2VarianceTarget {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin 5 → Ω → ℝ)
    (lp : ∀ i, MemLp (F i) 2 P) (l : ℝ)
    (hu : ∫ ω, F 0 ω ∂P = 0) (hz : ∫ ω, F 3 ω ∂P = 0) :
    let a : Fin 5 → ℝ := ![1,0,0,-l,0]
    ∑ i, ∑ j, a i*a j*(∫ ω, F i ω*F j ω ∂P) =
      Var[fun ω => F 0 ω-l*F 3 ω; P] := by
  intro a
  have prod (i j : Fin 5) : Integrable (fun ω => F i ω*F j ω) P := (lp i).integrable_mul (lp j)
  have m : AEMeasurable (fun ω => F 0 ω - l*F 3 ω) P := ((lp 0).sub ((lp 3).const_mul l)).aemeasurable
  have zero : (∫ ω, F 0 ω-l*F 3 ω ∂P) = 0 := by
    rw [integral_sub ((lp 0).integrable (by norm_num)) (((lp 3).integrable (by norm_num)).const_mul l),
      integral_const_mul,hu,hz]; ring
  rw [variance_eq_integral m,zero]
  have eqn (ω : Ω) : (F 0 ω-l*F 3 ω)^2 =
      (F 0 ω*F 0 ω - l*(F 0 ω*F 3 ω)) +
      (l^2*(F 3 ω*F 3 ω) - l*(F 3 ω*F 0 ω)) := by ring
  have h := integral_add ((prod 0 0).sub ((prod 0 3).const_mul l))
    (((prod 3 3).const_mul (l^2)).sub ((prod 3 0).const_mul l))
  simp only [Pi.sub_apply] at h
  simp only [sub_zero,eqn]
  rw [h,integral_sub (prod 0 0) ((prod 0 3).const_mul l),
    integral_sub ((prod 3 3).const_mul (l^2)) ((prod 3 0).const_mul l)]
  simp [Fin.sum_univ_succ,a,integral_const_mul]; ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Chapter 4, equations 14–15. For an irrelevant scalar instrument let X
collect the products zu and zv. Centered iid square-integrable product
vectors yield a ratio of centered jointly Gaussian coordinates. -/
theorem iidIrrelevantInstrument {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hx : MemLp (X 0) 2 P) (center : ∫ w, X 0 w ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef) (positive : 0 < S 1 1)
    (cov : ∀ t : EuclideanSpace ℝ (Fin 2), Var[fun w => ⟪X 0 w,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun n w => (∑ i ∈ Finset.range n, X i w 0) /
      (∑ i ∈ Finset.range n, X i w 1)) atTop (fun z : EuclideanSpace ℝ (Fin 2) => z 0/z 1)
      (fun _ => P) (multivariateGaussian 0 S) := by
  have joint := (iidScore P X hx center ind ident S psd cov).continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin 2) => (z 0,z 1)) (by fun_prop)
  have mp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) (i := (1 : Fin 2)) psd
  have := nullSingletonClass_gaussianReal (μ := (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (Real.toNNReal_pos.mpr positive).ne'
  have nz := mp.quasiMeasurePreserving.ae (Measure.ae_ne _ (0 : ℝ))
  have ratio := EconometricsGuide.Instruments.weakScoreRatio P _ _ _ joint nz
  apply ratio.congr
  · intro n
    filter_upwards with w
    by_cases hn : n = 0
    · subst n; simp
    · have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
      simp [PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hpos.ne')]
  · rfl

/-- Chapter 12, Gaussian FIML. For fixed record-specific observation
patterns the joint law of the observed subvectors is a product of
Gaussian marginals with their corresponding mean and covariance blocks. -/
theorem gaussianObservedRecords {R K : Type*} [Fintype R] [DecidableEq K]
    (I : Finset K) (J : R → Finset K) (pattern : ∀ r, J r ⊆ I)
    (μ : EuclideanSpace ℝ I) (cov : Matrix I I ℝ) (psd : cov.PosSemidef) :
    (Measure.pi (fun _ : R => multivariateGaussian μ cov)).map
      (fun x r => EuclideanSpace.restrict₂ (pattern r) (x r)) =
    Measure.pi (fun r => multivariateGaussian (μ.restrict₂ (pattern r))
      (cov.submatrix (fun j : J r => ⟨j.val, pattern r j.prop⟩)
        (fun j : J r => ⟨j.val, pattern r j.prop⟩))) := by
  exact (measurePreserving_pi _ _ (fun r =>
    measurePreserving_restrict₂_multivariateGaussian psd (pattern r))).map_eq

open Finset in
/-- Successive block factorization errors accumulate additively because a
characteristic function has modulus at most one. -/
theorem blockFactorizationBound (a b : ℕ → ℂ) (start : a 0 = 1)
    (bounded : ∀ j, ‖b j‖ ≤ 1) (k : ℕ) :
    ‖a k - ∏ j ∈ range k, b j‖ ≤
      ∑ j ∈ range k, ‖a (j+1) - a j*b j‖ := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ]
    calc
      _ = ‖(a k - ∏ j ∈ range k, b j)*b k + (a (k+1)-a k*b k)‖ := by
        congr 1
        ring
      _ ≤ _ := (norm_add_le ..).trans (add_le_add
        (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (bounded k)).trans ih) le_rfl)

open Finset in
/-- A dependent block array inherits the limit of its independent-block
product if the summed one-step characteristic-function factorization
errors vanish at each frequency. Prefix 0 must have characteristic
function one. The arrays may have different block counts in each row. -/
theorem dependentBlockLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (total : ℕ → ℕ) (partialSum block : ℕ → ℕ → Ω → ℝ)
    (mp : ∀ n j, AEMeasurable (partialSum n j) P) (mb : ∀ n j, AEMeasurable (block n j) P)
    (empty : ∀ n t, charFun (P.map (partialSum n 0)) t = 1)
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (independentLimit : ∀ t, Tendsto (fun n => ∏ j ∈ range (total n),
      charFun (P.map (block n j)) t) atTop (𝓝 (charFun Q t)))
    (factorization : ∀ t, Tendsto (fun n => ∑ j ∈ range (total n),
      ‖charFun (P.map (partialSum n (j+1))) t -
        charFun (P.map (partialSum n j)) t * charFun (P.map (block n j)) t‖) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => partialSum n (total n)) atTop id (fun _ => P) Q := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => mp n _) aemeasurable_id
  intro t
  rw [Measure.map_id]
  let a := fun n j => charFun (P.map (partialSum n j)) t
  let b := fun n j => charFun (P.map (block n j)) t
  have gap : Tendsto (fun n => a n (total n) - ∏ j ∈ range (total n), b n j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (factorization t)
    intro n
    apply blockFactorizationBound _ _ (empty n t)
    intro j
    have : IsProbabilityMeasure (P.map (block n j)) := (Measure.isProbabilityMeasure_map_iff (mb n j)).mpr inferInstance
    exact norm_charFun_le_one _
  simpa [a,b] using gap.add (independentLimit t)

open Finset
/-- A coupling controls the characteristic function at every frequency
by twice the probability that the two coupled variables differ. -/
theorem coupledCharFunBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (mx : Measurable X) (my : Measurable Y)
    (t : ℝ) : ‖charFun (P.map X) t - charFun (P.map Y) t‖ ≤
      2 * P.real {ω | X ω ≠ Y ω} := by
  classical
  let phase := fun x : ℝ => Complex.exp (((t*x : ℝ) : ℂ) * Complex.I)
  have unit (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have meas : Measurable phase := by dsimp [phase]; fun_prop
  have intg (Z : Ω → ℝ) (mz : Measurable Z) : Integrable (fun ω => phase (Z ω)) P :=
    Integrable.of_bound (meas.comp mz).aestronglyMeasurable 1 (.of_forall fun ω => (unit _).le)
  have formula (Z : Ω → ℝ) (mz : Measurable Z) : charFun (P.map Z) t = ∫ ω, phase (Z ω) ∂P := by
    rw [charFun_apply_real, integral_map mz.aemeasurable (by fun_prop)]
    simp [phase]
  let s := {ω | X ω ≠ Y ω}
  have hs : MeasurableSet s := (measurableSet_eq_fun mx my).compl
  rw [formula X mx, formula Y my, ← integral_sub (intg X mx) (intg Y my)]
  calc
    _ ≤ ∫ ω, ‖phase (X ω) - phase (Y ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, s.indicator (fun _ => (2 : ℝ)) ω ∂P := by
      apply integral_mono ((intg X mx).sub (intg Y my)).norm ((integrable_const _).indicator hs)
      intro ω
      by_cases h : X ω = Y ω
      · simp [s,h]
      · rw [Set.indicator_of_mem (show ω ∈ s from h)]
        simpa [unit, one_add_one_eq_two] using norm_sub_le (phase (X ω)) (phase (Y ω))
    _ = _ := by rw [integral_indicator_const _ hs]; simp [s, mul_comm]
/-- Coupling the next block to a copy independent of the past bounds
the one-step factorization error by twice their mismatch probability. -/
theorem coupledBlockStep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (past next copy : Ω → ℝ) (mPast : Measurable past)
    (mNext : Measurable next) (mCopy : Measurable copy) (law : P.map copy = P.map next)
    (ind : IndepFun past copy P) (t : ℝ) :
    ‖charFun (P.map (past + next)) t - charFun (P.map past) t * charFun (P.map next) t‖ ≤
      2 * P.real {ω | next ω ≠ copy ω} := by
  have fact := congrFun (ind.charFun_map_add_eq_mul mPast.aemeasurable mCopy.aemeasurable) t
  simp only [Pi.mul_apply, law] at fact
  rw [← fact]
  simpa [Pi.add_apply] using coupledCharFunBound P (past + next) (past + copy)
    (mPast.add mNext) (mPast.add mCopy) t

/-- A block-sum CLT under a summable coupling error. The independent
block product must have the Gaussian limit, while the sum of mismatch
probabilities tends to zero. No joint independence of the copies is needed. -/
theorem coupledBlockGaussianLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ → ℕ) (S B C : ℕ → ℕ → Ω → ℝ)
    (ms : ∀ n j, Measurable (S n j)) (mb : ∀ n j, Measurable (B n j))
    (mc : ∀ n j, Measurable (C n j)) (start : ∀ n, S n 0 = 0)
    (step : ∀ n j, S n (j+1) = S n j + B n j)
    (law : ∀ n j, P.map (C n j) = P.map (B n j))
    (ind : ∀ n j, IndepFun (S n j) (C n j) P)
    (small : Tendsto (fun n => ∑ j ∈ range (k n), P.real {ω | B n j ω ≠ C n j ω})
      atTop (𝓝 0)) (v : NNReal)
    (independentLimit : ∀ t, Tendsto (fun n => ∏ j ∈ range (k n),
      charFun (P.map (B n j)) t) atTop (𝓝 (charFun (gaussianReal 0 v) t))) :
    TendstoInDistribution (fun n => S n (k n)) atTop id (fun _ => P) (gaussianReal 0 v) := by
  refine dependentBlockLimit P k S B (fun n j => (ms n j).aemeasurable)
    (fun n j => (mb n j).aemeasurable) ?_ _ independentLimit ?_
  · intro n t
    simp [start, Pi.zero_def, Measure.map_const]
  · intro t
    apply squeeze_zero (fun n => sum_nonneg fun j _ => norm_nonneg _) _
      (by simpa using small.const_mul (2:ℝ))
    intro n
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [step]
    exact coupledBlockStep P _ _ _ (ms n j) (mb n j) (mc n j) (law n j) (ind n j) t


/-- For normalized blocks with a common centered unit-variance marginal
before scaling, the independent-block Gaussian limit follows from the
moments. The actual blocks may be dependent within each row. -/
theorem commonLawCoupledBlockCLT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ → ℕ) (grow : Tendsto k atTop atTop)
    (S B C : ℕ → ℕ → Ω → ℝ)
    (ms : ∀ n j, Measurable (S n j)) (mb : ∀ n j, Measurable (B n j))
    (mc : ∀ n j, Measurable (C n j)) (start : ∀ n, S n 0 = 0)
    (step : ∀ n j, S n (j+1) = S n j + B n j)
    (law : ∀ n j, P.map (C n j) = P.map (B n j))
    (ind : ∀ n j, IndepFun (S n j) (C n j) P)
    (small : Tendsto (fun n => ∑ j ∈ range (k n), P.real {ω | B n j ω ≠ C n j ω})
      atTop (𝓝 0)) (X : Ω → ℝ) (mX : Measurable X)
    (center : ∫ ω, X ω ∂P = 0) (second : ∫ ω, X ω ^ 2 ∂P = 1)
    (marginal : ∀ n j, j < k n → P.map (B n j) =
      P.map (fun ω => (Real.sqrt (k n))⁻¹ * X ω)) :
    TendstoInDistribution (fun n => S n (k n)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  apply coupledBlockGaussianLimit P k S B C ms mb mc start step law ind small
  intro t
  have row (n : ℕ) : (∏ j ∈ range (k n), charFun (P.map (B n j)) t) =
      (charFun (P.map X) ((Real.sqrt (k n))⁻¹*t))^(k n) := by
    calc
      _ = ∏ _j ∈ range (k n), charFun (P.map X) ((Real.sqrt (k n))⁻¹*t) := by
        apply prod_congr rfl
        intro j hj
        rw [marginal n j (mem_range.mp hj), charFun_map_mul_comp mX.aemeasurable]
      _ = _ := by simp
  simp_rw [row]
  simpa [Function.comp_def, charFun_gaussianReal, neg_div] using
    (tendsto_charFun_inv_sqrt_mul_pow mX.aemeasurable center second t).comp grow
/-- The omitted dates in a blocking argument have a small second moment
when the absolute cross moments in each row are summably bounded. -/
theorem gapScoreSecondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ℕ) (X : ℕ → Ω → ℝ) (B : ℝ)
    (cross : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => X i ω * X j ω) P)
    (rows : ∀ i ∈ s, ∑ j ∈ s, |∫ ω, X i ω * X j ω ∂P| ≤ B) :
    (∫ ω, (∑ i ∈ s, X i ω)^2 ∂P) ≤ s.card * B := by
  have expand (ω : Ω) : (∑ i ∈ s, X i ω)^2 = ∑ i ∈ s, ∑ j ∈ s, X i ω * X j ω := by
    simp only [sq, sum_mul, mul_sum]
    exact Finset.sum_comm
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (cross i hi))]
  calc
    _ ≤ ∑ _i ∈ s, B := by
      apply sum_le_sum
      intro i hi
      rw [integral_finsetSum _ (cross i hi)]
      exact (sum_le_sum fun j _ => le_abs_self _).trans (rows i hi)
    _ = _ := by simp

/-- A normalized remainder whose second moment vanishes cannot affect
the limiting distribution of the retained blocks. -/
theorem negligibleGapLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (kept gap : ℕ → Ω → ℝ)
    (law : TendstoInDistribution kept atTop id (fun _ => P) Q)
    (mg : ∀ n, AEMeasurable (gap n) P)
    (sqInt : ∀ n, Integrable (fun ω => gap n ω ^ 2) P)
    (small : Tendsto (fun n => ∫ ω, gap n ω ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => kept n ω + gap n ω) atTop id
      (fun _ => P) Q := by
  have vanish : TendstoInMeasure P gap atTop (fun _ => (0:ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε he
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa using small.div_const (ε^2))
    intro n
    apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
    have events : {ω | ε ≤ |gap n ω|} = {ω | ε^2 ≤ gap n ω^2} := by
      ext ω
      exact (sq_le_sq₀ he.le (abs_nonneg _)).symm.trans (by simp)
    rw [events, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg (gap n ω))
      (sqInt n) _
  exact (law.add_of_tendstoInMeasure_const vanish mg).congr (fun _ => Filter.EventuallyEq.rfl) (.of_forall fun z => add_zero z)
/-- Restoring o(n) omitted dates preserves the retained-block limit if
the omitted score cross moments have uniformly bounded absolute row sums.
Scores and omitted dates may both vary across sample sizes. -/
theorem sparseGapBlockLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (kept : ℕ → Ω → ℝ)
    (law : TendstoInDistribution kept atTop id (fun _ => P) Q)
    (gap : ℕ → Finset ℕ) (X : ℕ → ℕ → Ω → ℝ) (mx : ∀ n i, MemLp (X n i) 2 P)
    (B : ℝ) (rows : ∀ n i, i ∈ gap n →
      ∑ j ∈ gap n, |∫ ω, X n i ω * X n j ω ∂P| ≤ B)
    (sparse : Tendsto (fun n => ((gap n).card : ℝ) / (n+1)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => kept n ω +
      (∑ i ∈ gap n, X n i ω) / Real.sqrt (n+1)) atTop id (fun _ => P) Q := by
  let R := fun n ω => ∑ i ∈ gap n, X n i ω
  have l2 (n : ℕ) : MemLp (R n) 2 P := memLp_finsetSum _ fun i _ => mx n i
  apply negligibleGapLimit P Q kept _ law
  · intro n
    exact (l2 n).aemeasurable.div_const _
  · intro n
    simp_rw [div_pow]
    exact (l2 n).integrable_sq.div_const _
  · apply squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) _
      (by simpa using sparse.mul_const B)
    intro n
    simp_rw [div_pow, Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity), integral_div]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact gapScoreSecondMoment P (gap n) (X n) B
      (fun i _ j _ => (mx n i).integrable_mul (mx n j)) (rows n)

/-- Absolute summability over signed lags bounds every covariance row
on every finite set of dates, regardless of the locations of the gaps. -/
theorem stationaryGapRowBound (γ : ℤ → ℝ) (summable : Summable (fun h => |γ h|))
    (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s, |γ ((j : ℤ) - i)| ≤ ∑' h, |γ h| := by
  let lag : ℕ ↪ ℤ := ⟨fun j => (j : ℤ) - i, fun j k h => by simpa using h⟩
  have h := summable.sum_le_tsum (s.map lag) (fun j _ => abs_nonneg (γ j))
  rw [Finset.sum_map] at h
  exact h

/-- Chapter 2, covariance-stationary centered scores. If a retained
subset has a distributional limit at full-sample normalization and the
omitted fraction tends to zero, the full sum has the same limit. -/
theorem stationaryFullScoreLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (mx : ∀ j, MemLp (X j) 2 P)
    (γ : ℤ → ℝ) (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j : ℤ)-i))
    (summable : Summable (fun h => |γ h|)) (keep : ℕ → Finset ℕ)
    (sub : ∀ n, keep n ⊆ range (n+1))
    (sparse : Tendsto (fun n => (((range (n+1) \ keep n).card : ℕ) : ℝ) / (n+1)) atTop (𝓝 0))
    (law : TendstoInDistribution (fun n ω => (∑ j ∈ keep n, X j ω) / Real.sqrt (n+1))
      atTop id (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (∑ j ∈ range (n+1), X j ω) / Real.sqrt (n+1))
      atTop id (fun _ => P) Q := by
  have lim := sparseGapBlockLimit P Q _ law (fun n => range (n+1) \ keep n)
    (fun _ => X) (fun _ => mx) (∑' h, |γ h|) (fun n i _ => by
      simpa only [mom] using stationaryGapRowBound γ summable (range (n+1) \ keep n) i) sparse
  apply lim.congr _ Filter.EventuallyEq.rfl
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only
  rw [← add_div, add_comm, Finset.sum_sdiff (sub n)]
end EconometricsGuide.ScoreCLT
open MeasureTheory
namespace EconometricsGuide.ScoreCLT

/-- A joint density and the product density can be compared against any
bounded complex phase using their integrated absolute difference. -/
theorem densityPhaseBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (phase : Ω → ℂ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : AEStronglyMeasurable phase μ) (unit : ∀ᵐ x ∂μ, ‖phase x‖ ≤ 1) :
    ‖(∫ x, f x • phase x ∂μ) - ∫ x, g x • phase x ∂μ‖ ≤ ∫ x, |f x - g x| ∂μ := by
  have bound (h : Ω → ℝ) (hi : Integrable h μ) :
      Integrable (fun x => h x • phase x) μ := by
    apply hi.norm.mono' (hi.aestronglyMeasurable.smul hp)
    filter_upwards [unit] with x hx
    change ‖h x • phase x‖ ≤ ‖h x‖
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  rw [← integral_sub (bound f hf) (bound g hg)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((bound f hf).sub (bound g hg)).norm (hf.sub hg).abs
  filter_upwards [unit] with x hx
  simp only [Pi.sub_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace EconometricsGuide.ScoreCLT

/-- Compare the accumulated block sum law to the convolution of the prefix
and next-block marginals, using densities with respect to any common measure. -/
theorem densityBlockLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (total : ℕ → ℕ) (s b : ℕ → ℕ → Ω → ℝ)
    (ms : ∀ n j, AEMeasurable (s n j) P) (mb : ∀ n j, AEMeasurable (b n j) P)
    (empty : ∀ n t, charFun (P.map (s n 0)) t = 1)
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (lim : ∀ t, Tendsto (fun n => ∏ j ∈ range (total n), charFun (P.map (b n j)) t)
      atTop (𝓝 (charFun Q t)))
    (μ : ℕ → ℕ → Measure ℝ) (f g : ℕ → ℕ → ℝ → ℝ≥0)
    (mf : ∀ n j, Measurable (f n j)) (mg : ∀ n j, Measurable (g n j))
    (hf : ∀ n j, Integrable (fun x => (f n j x : ℝ)) (μ n j))
    (hg : ∀ n j, Integrable (fun x => (g n j x : ℝ)) (μ n j))
    (actual : ∀ n j, P.map (s n (j+1)) = (μ n j).withDensity (fun x => f n j x))
    (independent : ∀ n j, ((P.map (s n j)).prod (P.map (b n j))).map
      (fun p => p.1 + p.2) = (μ n j).withDensity (fun x => g n j x))
    (errors : Tendsto (fun n => ∑ j ∈ range (total n),
      ∫ x, |(f n j x : ℝ) - g n j x| ∂(μ n j)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => s n (total n)) atTop id (fun _ => P) Q := by
  apply dependentBlockLimit P total s b ms mb empty Q lim
  intro t
  apply squeeze_zero (fun _ => sum_nonneg (fun _ _ => norm_nonneg _)) _ errors
  intro n
  apply sum_le_sum
  intro j _
  have := (Measure.isProbabilityMeasure_map_iff (ms n j)).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (mb n j)).mpr inferInstance
  rw [← Pi.mul_apply, ← charFun_map_add_prod_eq_mul, actual, independent,
    charFun_apply_real, charFun_apply_real, integral_withDensity_eq_integral_smul (mf n j),
    integral_withDensity_eq_integral_smul (mg n j)]
  apply densityPhaseBound _ _ _ _ (hf n j) (hg n j) (by fun_prop)
  exact .of_forall fun x => by simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

end EconometricsGuide.ScoreCLT
open MeasureTheory Filter Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- A polynomial number of retained blocks in the gap length is compatible
with geometric decay in the discrepancy per block. -/
theorem geometricBlockErrorLimit (total gap : ℕ → ℕ) (err : ℕ → ℕ → ℝ)
    (k : ℕ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (decay : r < 1)
    (grows : Tendsto gap atTop atTop)
    (count : ∀ n, total n ≤ gap n ^ k)
    (nonneg : ∀ n j, j < total n → 0 ≤ err n j)
    (bound : ∀ n j, j < total n → err n j ≤ C * r ^ gap n) :
    Tendsto (fun n => ∑ j ∈ range (total n), err n j) atTop (𝓝 0) := by
  have lim := ((tendsto_pow_const_mul_const_pow_of_lt_one k hr decay).comp grows).const_mul C
  apply squeeze_zero (fun n => sum_nonneg fun j hj => nonneg n j (mem_range.mp hj)) _
    (by simpa only [mul_zero, Function.comp_apply] using lim)
  intro n
  calc
    _ ≤ ∑ _j ∈ range (total n), C * r ^ gap n :=
      sum_le_sum fun j hj => bound n j (mem_range.mp hj)
    _ = (total n : ℝ) * (C * r ^ gap n) := by simp
    _ ≤ (gap n : ℝ) ^ k * (C * r ^ gap n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast count n
    _ = _ := by ring

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace EconometricsGuide.ScoreCLT

/-- A density discrepancy on raw observations controls characteristic functions
after any measurable real statistic, including the sum of two separated blocks. -/
theorem charFunStatisticDensityBound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f g : A → ℝ≥0) (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable (fun x => (f x : ℝ)) μ) (hg : Integrable (fun x => (g x : ℝ)) μ)
    (S : A → ℝ) (ms : Measurable S) (t : ℝ) :
    ‖charFun ((μ.withDensity (fun x => f x)).map S) t -
      charFun ((μ.withDensity (fun x => g x)).map S) t‖ ≤ ∫ x, |(f x : ℝ) - g x| ∂μ := by
  rw [charFun_apply_real, charFun_apply_real, integral_map ms.aemeasurable (by fun_prop),
    integral_map ms.aemeasurable (by fun_prop), integral_withDensity_eq_integral_smul mf,
    integral_withDensity_eq_integral_smul mg]
  apply densityPhaseBound _ _ _ _ hf hg (by fun_prop)
  exact .of_forall fun x => by simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- For a joint law and the product of its marginal laws, the integrated density
discrepancy (twice total variation) bounds the block factorization error. -/
theorem blockCharFunFromJointDensity {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (J μ : Measure (A × B)) (P : Measure A) (Q : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f g : A × B → ℝ≥0) (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable (fun x => (f x : ℝ)) μ) (hg : Integrable (fun x => (g x : ℝ)) μ)
    (joint : J = μ.withDensity (fun x => f x))
    (product : P.prod Q = μ.withDensity (fun x => g x))
    (a : A → ℝ) (b : B → ℝ) (ma : Measurable a) (mb : Measurable b) (t : ℝ) :
    ‖charFun (J.map (fun x => a x.1 + b x.2)) t -
      charFun (P.map a) t * charFun (Q.map b) t‖ ≤ ∫ x, |(f x : ℝ) - g x| ∂μ := by
  have := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).mpr (inferInstance : IsProbabilityMeasure P)
  have := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr (inferInstance : IsProbabilityMeasure Q)
  rw [← Pi.mul_apply, ← charFun_map_add_prod_eq_mul, Measure.map_prod_map P Q ma mb,
    Measure.map_map (by fun_prop) (by fun_prop), joint, product]
  exact charFunStatisticDensityBound μ f g mf mg hf hg _ (by fun_prop) t

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology
namespace EconometricsGuide.ScoreCLT

/-- An array of retained block sums inherits the independent-block limit when
the joint law of each prefix and next score differs from its product law by
a geometrically small integrated density discrepancy. -/
theorem geometricJointBlockLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (total gap : ℕ → ℕ) (s b : ℕ → ℕ → Ω → ℝ)
    (ms : ∀ n j, Measurable (s n j)) (mb : ∀ n j, Measurable (b n j))
    (zero : ∀ n, s n 0 = fun _ => 0)
    (step : ∀ n j, s n (j+1) = fun ω => s n j ω + b n j ω)
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (lim : ∀ t, Tendsto (fun n => ∏ j ∈ range (total n), charFun (P.map (b n j)) t)
      atTop (𝓝 (charFun Q t)))
    (μ : ℕ → ℕ → Measure (ℝ × ℝ)) (f g : ℕ → ℕ → ℝ × ℝ → ℝ≥0)
    (mf : ∀ n j, Measurable (f n j)) (mg : ∀ n j, Measurable (g n j))
    (hf : ∀ n j, Integrable (fun x => (f n j x : ℝ)) (μ n j))
    (hg : ∀ n j, Integrable (fun x => (g n j x : ℝ)) (μ n j))
    (joint : ∀ n j, P.map (fun ω => (s n j ω, b n j ω)) =
      (μ n j).withDensity (fun x => f n j x))
    (product : ∀ n j, (P.map (s n j)).prod (P.map (b n j)) =
      (μ n j).withDensity (fun x => g n j x))
    (k : ℕ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (decay : r < 1)
    (grows : Tendsto gap atTop atTop) (count : ∀ n, total n ≤ gap n ^ k)
    (mixing : ∀ n j, j < total n →
      (∫ x, |(f n j x : ℝ) - g n j x| ∂(μ n j)) ≤ C * r ^ gap n) :
    TendstoInDistribution (fun n => s n (total n)) atTop id (fun _ => P) Q := by
  apply dependentBlockLimit P total s b (fun n j => (ms n j).aemeasurable)
    (fun n j => (mb n j).aemeasurable) (by intro n t; simp [zero, Measure.map_const]) Q lim
  intro t
  apply geometricBlockErrorLimit total gap _ k C r hC hr decay grows count (fun _ _ _ => norm_nonneg _)
  intro n j hj
  have := (Measure.isProbabilityMeasure_map_iff (ms n j).aemeasurable).mpr (inferInstance : IsProbabilityMeasure P)
  have := (Measure.isProbabilityMeasure_map_iff (mb n j).aemeasurable).mpr (inferInstance : IsProbabilityMeasure P)
  have h := blockCharFunFromJointDensity _ _ _ _ _ _ (mf n j) (mg n j) (hf n j) (hg n j)
    (joint n j) (product n j) id id measurable_id measurable_id t
  rw [Measure.map_map (by fun_prop) ((ms n j).prodMk (mb n j))] at h
  simpa [step n j, Function.comp_def] using h.trans (mixing n j hj)

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology
namespace EconometricsGuide.ScoreCLT

/-- The Gaussian comparison array may have different variances across blocks
and across rows. Only convergence of the row variance sum is needed. -/
theorem gaussianBlockProductLimit (k : ℕ → ℕ) (v : ℕ → ℕ → ℝ≥0) (V : ℝ≥0)
    (variance : Tendsto (fun n => ∑ j ∈ range (k n), (v n j : ℝ)) atTop (𝓝 (V : ℝ))) (t : ℝ) :
    Tendsto (fun n => ∏ j ∈ range (k n), charFun (gaussianReal 0 (v n j)) t)
      atTop (𝓝 (charFun (gaussianReal 0 V) t)) := by
  let F (x : ℝ) := Complex.exp (-(x : ℂ) * (t : ℂ)^2 / 2)
  have cont : Continuous F := by exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg.mul continuous_const).div_const _)
  have form (w : ℝ≥0) : charFun (gaussianReal 0 w) t = F w := by
    simp [F, charFun_gaussianReal, neg_div]
  simp_rw [form]
  have lim : Tendsto (fun n => F (∑ j ∈ range (k n), (v n j : ℝ))) atTop (𝓝 (F V)) := (cont.tendsto _).comp variance
  apply lim.congr
  intro n
  dsimp [F]
  rw [← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology
namespace EconometricsGuide.ScoreCLT

/-- A Gaussian comparison for triangular arrays of block laws. The independent
product converges if the total variance converges and the sum of the marginal
characteristic-function replacement errors vanishes at each frequency. -/
theorem scoreBlockProductLimit (k : ℕ → ℕ) (B : ℕ → ℕ → Measure ℝ)
    [∀ n j, IsProbabilityMeasure (B n j)] (v : ℕ → ℕ → ℝ≥0) (V : ℝ≥0)
    (variance : Tendsto (fun n => ∑ j ∈ range (k n), (v n j : ℝ)) atTop (𝓝 (V : ℝ)))
    (small : ∀ t, Tendsto (fun n => ∑ j ∈ range (k n),
      ‖charFun (B n j) t - charFun (gaussianReal 0 (v n j)) t‖) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∏ j ∈ range (k n), charFun (B n j) t) atTop
      (𝓝 (charFun (gaussianReal 0 V) t)) := by
  have gap : Tendsto (fun n => (∏ j ∈ range (k n), charFun (B n j) t) -
      ∏ j ∈ range (k n), charFun (gaussianReal 0 (v n j)) t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (small t)
    intro n
    exact charProductError _ _ (fun j => norm_charFun_le_one _) (fun j => norm_charFun_le_one _)
  simpa only [sub_add_cancel, zero_add] using gap.add (gaussianBlockProductLimit k v V variance t)

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Complex Set
namespace EconometricsGuide.ScoreCLT

/-- A uniform bound for the third derivative of a score's characteristic
function in terms of the third absolute moment. -/
theorem charFunThirdDerivativeBound (P : Measure ℝ) [IsProbabilityMeasure P]
    (h : MemLp id 3 P) (t : ℝ) :
    ‖iteratedDeriv 3 (charFun P) t‖ ≤ ∫ x, |x| ^ 3 ∂P := by
  rw [iteratedDeriv_charFun (n := 3) (by simpa using h), norm_mul]
  simp only [norm_pow, norm_I, one_pow, one_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  exact .of_forall fun x => by simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs]

/-- The quadratic Taylor error at nonnegative frequencies is controlled
by the third absolute moment, uniformly over the choice of score law. -/
theorem charFunQuadraticError (P : Measure ℝ) [IsProbabilityMeasure P]
    (h : MemLp id 3 P) (t : ℝ) (ht : 0 ≤ t) :
    ‖charFun P t - taylorWithinEval (charFun P) 2 univ 0 t‖ ≤
      (∫ x, |x| ^ 3 ∂P) * t ^ 3 / 2 := by
  have smooth : ContDiff ℝ 3 (charFun P) := contDiff_charFun (n := 3) (by simpa using h)
  let s := Icc (0 : ℝ) (t + 1)
  have ud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hz : (0 : ℝ) ∈ s := ⟨le_rfl, by linarith⟩
  have eqTaylor : taylorWithinEval (charFun P) 2 s 0 t =
      taylorWithinEval (charFun P) 2 univ 0 t := by
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedDerivWithin_eq_iteratedDeriv ud _ hz]
    exact (smooth.of_le (by exact_mod_cast (Finset.mem_range.mp hi).le)).contDiffAt
  rw [← eqTaylor]
  apply (taylor_mean_remainder_bound (n := 2) (C := ∫ x, |x| ^ 3 ∂P) (b := t+1) smooth.contDiffOn ⟨ht, by linarith⟩ _).trans_eq
  · simp
  · intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv ud smooth.contDiffAt hy]
    exact charFunThirdDerivativeBound P h y

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Complex Set
namespace EconometricsGuide.ScoreCLT

/-- Replacement of a block law by any law with matching first two raw moments. -/
theorem matchedBlockThirdMomentBound (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hp : MemLp id 3 P) (hq : MemLp id 3 Q)
    (mean : (∫ x, x ∂P) = ∫ x, x ∂Q) (second : (∫ x, x^2 ∂P) = ∫ x, x^2 ∂Q)
    (t : ℝ) : ‖charFun P t - charFun Q t‖ ≤
      ((∫ x, |x|^3 ∂P) + ∫ x, |x|^3 ∂Q) * |t|^3 / 2 := by
  have form (M : Measure ℝ) [IsProbabilityMeasure M] (hm : MemLp id 3 M) (u : ℝ) :=
    taylorWithinEval_charFun_two_zero (P := M) (X := id) aemeasurable_id
      (by simpa using (hm.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3))) u
  have same (u : ℝ) : taylorWithinEval (charFun P) 2 univ 0 u =
      taylorWithinEval (charFun Q) 2 univ 0 u := by
    have a := form P hp u
    have b := form Q hq u
    simp only [Measure.map_id, Pi.pow_apply, id_eq] at a b
    rw [a,b,mean,second]
  have pos (u : ℝ) (hu : 0 ≤ u) := calc
    ‖charFun P u - charFun Q u‖ ≤ ‖charFun P u - taylorWithinEval (charFun P) 2 univ 0 u‖ + ‖taylorWithinEval (charFun P) 2 univ 0 u - charFun Q u‖ := by simpa only [dist_eq_norm] using (dist_triangle (charFun P u) (taylorWithinEval (charFun P) 2 univ 0 u) (charFun Q u))
    _ ≤ ((∫ x, |x|^3 ∂P) + ∫ x, |x|^3 ∂Q) * u^3 / 2 := by
      rw [norm_sub_rev (taylorWithinEval _ _ _ _ _) (charFun Q u)]
      have b := charFunQuadraticError Q hq u hu
      rw [← same u] at b
      linarith [charFunQuadraticError P hp u hu]
  by_cases ht : 0 ≤ t
  · simpa [abs_of_nonneg ht] using pos t ht
  · have b := pos (-t) (by linarith)
    simpa [abs_of_neg (lt_of_not_ge ht), charFun_neg, ← map_sub] using b

open Filter Finset
open scoped Topology NNReal

/-- The sum of third absolute moments suffices for Gaussian replacement
of independent block laws with matching first and second moments. -/
theorem thirdMomentBlockProductLimit (k : ℕ → ℕ) (B : ℕ → ℕ → Measure ℝ)
    [∀ n j, IsProbabilityMeasure (B n j)] (v : ℕ → ℕ → ℝ≥0) (V : ℝ≥0)
    (variance : Tendsto (fun n => ∑ j ∈ range (k n), (v n j : ℝ)) atTop (𝓝 (V : ℝ)))
    (hb : ∀ n j, MemLp id 3 (B n j))
    (mean : ∀ n j, (∫ x, x ∂(B n j)) = ∫ x, x ∂(gaussianReal 0 (v n j)))
    (second : ∀ n j, (∫ x, x^2 ∂(B n j)) = ∫ x, x^2 ∂(gaussianReal 0 (v n j)))
    (small : Tendsto (fun n => ∑ j ∈ range (k n), ((∫ x, |x|^3 ∂(B n j)) +
      ∫ x, |x|^3 ∂(gaussianReal 0 (v n j)))) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∏ j ∈ range (k n), charFun (B n j) t) atTop
      (𝓝 (charFun (gaussianReal 0 V) t)) := by
  apply scoreBlockProductLimit k B v V variance _ t
  intro u
  apply squeeze_zero (fun n => sum_nonneg fun j _ => norm_nonneg _) _
    (by simpa using small.mul_const (|u|^3 / 2))
  intro n
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  simpa only [mul_div_assoc] using matchedBlockThirdMomentBound _ _ (hb n j)
    (IsGaussian.memLp_id (gaussianReal 0 (v n j)) 3 (by norm_num)) (mean n j) (second n j) u

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace EconometricsGuide.ScoreCLT

/-- Full normalized score CLT from geometric block dependence, matching
second moments, vanishing row third moments and sparse omitted observations. -/
theorem fullScoreBlockCLT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (total gap : ℕ → ℕ) (s b : ℕ → ℕ → Ω → ℝ)
    (ms : ∀ n j, Measurable (s n j)) (mb : ∀ n j, Measurable (b n j))
    (zero : ∀ n, s n 0 = fun _ => 0)
    (step : ∀ n j, s n (j+1) = fun ω => s n j ω + b n j ω)
    (μ : ℕ → ℕ → Measure (ℝ × ℝ)) (f g : ℕ → ℕ → ℝ × ℝ → ℝ≥0)
    (mf : ∀ n j, Measurable (f n j)) (mg : ∀ n j, Measurable (g n j))
    (hf : ∀ n j, Integrable (fun x => (f n j x : ℝ)) (μ n j))
    (hg : ∀ n j, Integrable (fun x => (g n j x : ℝ)) (μ n j))
    (joint : ∀ n j, P.map (fun ω => (s n j ω, b n j ω)) =
      (μ n j).withDensity (fun x => f n j x))
    (product : ∀ n j, (P.map (s n j)).prod (P.map (b n j)) =
      (μ n j).withDensity (fun x => g n j x))
    (k : ℕ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (decay : r < 1)
    (grows : Tendsto gap atTop atTop) (count : ∀ n, total n ≤ gap n ^ k)
    (mixing : ∀ n j, j < total n →
      (∫ x, |(f n j x : ℝ) - g n j x| ∂(μ n j)) ≤ C * r ^ gap n) 
    (v : ℕ → ℕ → ℝ≥0) (V : ℝ≥0)
    (variance : Tendsto (fun n => ∑ j ∈ range (total n), (v n j : ℝ)) atTop (𝓝 (V : ℝ)))
    (hb : ∀ n j, MemLp id 3 (P.map (b n j)))
    (mean : ∀ n j, (∫ x, x ∂(P.map (b n j))) = ∫ x, x ∂(gaussianReal 0 (v n j)))
    (second : ∀ n j, (∫ x, x^2 ∂(P.map (b n j))) = ∫ x, x^2 ∂(gaussianReal 0 (v n j)))
    (small : Tendsto (fun n => ∑ j ∈ range (total n), ((∫ x, |x|^3 ∂(P.map (b n j))) +
      ∫ x, |x|^3 ∂(gaussianReal 0 (v n j)))) atTop (𝓝 0))
    (X : ℕ → Ω → ℝ) (mx : ∀ j, MemLp (X j) 2 P)
    (γ : ℤ → ℝ) (mom : ∀ i j, (∫ ω, X i ω * X j ω ∂P) = γ ((j : ℤ)-i))
    (summable : Summable (fun h => |γ h|)) (keep : ℕ → Finset ℕ)
    (sub : ∀ n, keep n ⊆ range (n+1))
    (sparse : Tendsto (fun n => (((range (n+1) \ keep n).card : ℕ) : ℝ) / (n+1)) atTop (𝓝 0))
    (retained : ∀ n, s n (total n) = fun ω => (∑ j ∈ keep n, X j ω) / Real.sqrt (n+1)) :
    TendstoInDistribution (fun n ω => (∑ j ∈ range (n+1), X j ω) / Real.sqrt (n+1))
      atTop id (fun _ => P) (gaussianReal 0 V) := by
  have rows (n j : ℕ) : IsProbabilityMeasure (P.map (b n j)) :=
    (Measure.isProbabilityMeasure_map_iff (mb n j).aemeasurable).mpr inferInstance
  have independentLimit := thirdMomentBlockProductLimit total (fun n j => P.map (b n j))
    v V variance hb mean second small
  have blockLimit := geometricJointBlockLimit P total gap s b ms mb zero step _ independentLimit
    μ f g mf mg hf hg joint product k C r hC hr decay grows count mixing
  apply stationaryFullScoreLimit P _ X mx γ mom summable keep sub sparse
  simpa only [retained] using blockLimit

end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT
/-- The population influence function for the observed cumulative hazard
has mean zero and a finite second moment under a positive risk floor. -/
theorem hazardInfluenceMoments {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (time : T → ℝ) (mt : Measurable time)
    (A : Set T) (ma : MeasurableSet A) (c : ℝ) (hc : 0 < c) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂P
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    let z := A.indicator (fun x => 1/q x)
    let ψ := fun y => z y - (∫ x, z x ∂P) - a y
    (∀ x ∈ A, c ≤ q x) → Measurable ψ ∧ MemLp ψ 2 P ∧ (∫ y, ψ y ∂P) = 0 := by
  intro Y q B H a z ψ floor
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
  have ma' : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  have mz : Measurable z := (measurable_const.div mq).indicator ma
  have lz : MemLp z 2 P := by
    apply MemLp.of_bound mz.aestronglyMeasurable (1/c)
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ A
    · simp only [z,indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos (one_div_pos.2 (hc.trans_le (floor x hx)))]
      exact one_div_le_one_div_of_le hc (floor x hx)
    · simp [z,hx,hc.le]
  have la : MemLp a 2 P := by
    apply MemLp.of_bound ma'.aestronglyMeasurable (1/c^2)
    apply Filter.Eventually.of_forall
    intro y
    simpa [a] using norm_integral_le_of_norm_le_const (μ := P) (f := fun x => H x y)
      (.of_forall fun x => cap x y)
  refine ⟨(mz.sub measurable_const).sub ma', (lz.sub (memLp_const _)).sub la, ?_⟩
  have iz := lz.integrable (by norm_num)
  have ia := la.integrable (by norm_num)
  dsimp only [ψ]
  rw [integral_sub (f := fun y => z y - ∫ x, z x ∂P) (iz.sub (integrable_const _)) ia,integral_sub iz (integrable_const _)]
  have hH : Integrable (Function.uncurry H) (P.prod P) := by
    apply (integrable_const (μ := P.prod P) (1/c^2)).mono' mh.aestronglyMeasurable
    exact .of_forall fun z => cap z.1 z.2
  have row x : (∫ y, H x y ∂P) = 0 := by
    dsimp only [H]
    rw [integral_const_mul, integral_sub (iy x) (integrable_const _)]
    simp [q]
  have centered : (∫ y, a y ∂P) = 0 := by
    change (∫ y, ∫ x, H x y ∂P ∂P) = 0
    rw [← integral_integral_swap hH]
    simp only [row, integral_zero]
  simp [centered]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter
namespace EconometricsGuide.ScoreCLT

/-- Gaussian limit for the fixed-horizon observed hazard, given its
asymptotic linear representation with the risk-set influence function. -/
theorem observedHazardGaussian {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A) (c : ℝ) (hc : 0 < c) [DecidablePred (· ∈ A)] (est : ℕ → Ω → ℝ) :
    let μ := P.map (X 0)
    let q := fun x => ∫ y, (if time x ≤ time y then (1:ℝ) else 0) ∂μ
    let z := A.indicator (fun x => 1/q x)
    let target := ∫ x, z x ∂μ
    let a := fun y => ∫ x, A.indicator (fun u => 1/(q u)^2) x *
      ((if time x ≤ time y then (1:ℝ) else 0) - q x) ∂μ
    let ψ := fun y => z y - target - a y
    let err := fun (n : ℕ) ω => Real.sqrt n * (est n ω - target) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i ω)
    (∀ x ∈ A, c ≤ q x) →
    (∀ n, AEMeasurable (err n) P) → TendstoInMeasure P err atTop (fun _ => 0) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (est n ω-target))
      atTop id (fun _ => P) (gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal) := by
  intro μ q z target a ψ err floor me small
  have mx := (ident 0).aemeasurable_fst
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply_of_aemeasurable mx]⟩
  obtain ⟨ms, mom, zero⟩ := hazardInfluenceMoments μ time mt A ma c hc floor
  change Measurable ψ at ms
  change MemLp ψ 2 μ at mom
  change (∫ x, ψ x ∂μ) = 0 at zero
  have lp : MemLp (ψ ∘ X 0) 2 P := (memLp_map_measure_iff ms.aestronglyMeasurable mx).1 mom
  have mean : (∫ ω, ψ (X 0 ω) ∂P) = 0 := by
    rw [← integral_map mx ms.aestronglyMeasurable]; exact zero
  let G := gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal
  have normal := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω => ψ (X i ω))
    (show HasLaw id G G from ⟨aemeasurable_id,Measure.map_id⟩) lp
    (ind.comp (fun _ => ψ) (fun _ => ms)) (fun i => (ident i).comp ms)
  simp only [mean,mul_zero,sub_zero] at normal
  apply (normal.add_of_tendstoInMeasure_const small me).congr _ (.of_forall fun _ => add_zero _)
  intro n
  exact .of_forall fun ω => by dsimp only [Pi.add_apply,err]; ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Fixed-horizon Nelson–Aalen CLT for the empirical risk-set estimator. -/
theorem nelsonAalenCLT {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (τ c : ℝ) (hc : 0 < c) (horizon : ∀ z ∈ A, time z ≤ τ) :
    let μ := P.map (X 0)
    let Y := fun t z => if t ≤ time z then (1:ℝ) else 0
    let q := fun t => ∫ z, Y t z ∂μ
    let m := A.indicator (fun _ => (1:ℝ))
    let z := A.indicator (fun x => 1/q (time x))
    let target := ∫ x, z x ∂μ
    let B := A.indicator (fun x => 1/(q (time x))^2)
    let a := fun y => ∫ x, B x*(Y (time x) y-q (time x)) ∂μ
    let p := fun n ω t => (∑ j : Fin n, Y t (X j ω))/(n:ℝ)
    let est := fun n ω => (∑ i : Fin n, m (X i ω)/p n ω (time (X i ω)))/(n:ℝ)
    let ψ := fun x => z x-target-a x
    c < q τ → TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(est n ω-target))
      atTop id (fun _ => P) (gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal) := by
  intro μ Y q m z target B a p est ψ floor
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply_of_aemeasurable (mx 0).aemeasurable]⟩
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
  apply observedHazardGaussian P X ind ident time mt A ma c hc est bound
  · intro n
    have ms := (hazardInfluenceMoments μ time mt A ma c hc bound).1
    change Measurable ψ at ms
    have mm : Measurable m := measurable_const.indicator ma
    have mp (i : Fin n) : Measurable (fun ω => p n ω (time (X i ω))) := by
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro j _
      exact measurable_const.piecewise (measurableSet_le (mt.comp (mx i)) (mt.comp (mx j))) measurable_const
    have mest : Measurable (est n) := ((Finset.measurable_sum univ fun (i : Fin n) _ =>
      (mm.comp (mx i)).div (mp i)).div_const _)
    change AEMeasurable (fun ω => Real.sqrt n*(est n ω-target) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ range n, ψ (X i ω)) P
    fun_prop
  · exact EconometricsGuide.Survival.observedHazardLinear P X mx ind μ
      (fun i => (ident i).map_eq) time mt A ma τ c hc horizon floor
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT
/-- Influence variance of a discrete hazard jump. A failure at the date
requires membership in its risk set, including same-date censoring. -/
theorem hazardJumpVariance {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (A Y : Set T) (ma : MeasurableSet A) (my : MeasurableSet Y)
    (sub : A ⊆ Y) (pos : 0 < P.real Y) :
    let h := P.real A / P.real Y
    let D := A.indicator (fun _ => (1:ℝ))
    let R := Y.indicator (fun _ => (1:ℝ))
    let ψ := fun x => (D x-h*R x)/P.real Y
    (∫ x, ψ x ∂P) = 0 ∧ (∫ x, (ψ x)^2 ∂P) = h*(1-h)/P.real Y := by
  intro h D R ψ
  have di : Integrable D P := (integrable_const _).indicator ma
  have ri : Integrable R P := (integrable_const _).indicator my
  have de : (∫ x, D x ∂P) = P.real A := by simp [D,integral_indicator ma]
  have re : (∫ x, R x ∂P) = P.real Y := by simp [R,integral_indicator my]
  constructor
  · simp only [ψ,integral_div,integral_sub di (ri.const_mul h),integral_const_mul,de,re,h]
    field_simp [pos.ne']; ring
  · have point x : (ψ x)^2 = ((1-2*h)*D x+h^2*R x)/(P.real Y)^2 := by
      dsimp only [ψ]; rw [div_pow]
      by_cases a : x ∈ A
      · simp [D,R,a,sub a]; ring
      · by_cases y : x ∈ Y <;> simp [D,R,a,y]
    simp_rw [point]
    rw [integral_div,integral_add (di.const_mul _) (ri.const_mul _),integral_const_mul,
      integral_const_mul,de,re]
    dsimp only [h]; field_simp [pos.ne']; ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- Hazard influence contributions at two ordered dates have zero cross
moment. Individuals still at risk later were at risk earlier and could
not have failed on the earlier date. -/
theorem hazardJumpCrossMoment {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (A Y B Z : Set T) (mb : MeasurableSet B)
    (mz : MeasurableSet Z) (bz : B ⊆ Z) (zy : Z ⊆ Y) (az : Disjoint A Z)
    (pz : 0 < P.real Z) :
    let score := fun (d r : Set T) x => (d.indicator (fun _ => (1:ℝ)) x -
      (P.real d / P.real r) * r.indicator (fun _ => (1:ℝ)) x)/P.real r
    (∫ x, score A Y x * score B Z x ∂P) = 0 := by
  intro score
  have point x : score A Y x * score B Z x =
      (-(P.real A/P.real Y)/P.real Y) * score B Z x := by
    by_cases hx : x ∈ Z
    · have ha : x ∉ A := fun h => Set.disjoint_left.mp az h hx
      simp [score,ha,zy hx]
    · have hb : x ∉ B := fun h => hx (bz h)
      simp [score,hb,hx]
  simp_rw [point]
  rw [integral_const_mul]
  have zero : (∫ x, score B Z x ∂P) = 0 := (hazardJumpVariance P B Z mb mz bz pz).1
  simp [zero]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- The unnormalized failure-minus-risk scores used by the product-limit
CLT have the Greenwood diagonal moment matrix on ordered event dates. -/
theorem observedGridHazardMoments {J T : Type*} [LinearOrder J] [MeasurableSpace T]
    (P : Measure T) [IsProbabilityMeasure P] (A Y : J → Set T)
    (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j))
    (risk : ∀ j, A j ⊆ Y j) (nested : Antitone Y)
    (exit : ∀ i j, i < j → Disjoint (A i) (Y j)) (pos : ∀ j, 0 < P.real (Y j)) :
    let r := fun j => P.real (Y j)
    let h := fun j => P.real (A j)/r j
    let u := fun j x => (A j).indicator (fun _ => (1:ℝ)) x -
      h j*(Y j).indicator (fun _ => (1:ℝ)) x
    (∀ j, (∫ x, u j x ∂P) = 0) ∧ ∀ i j, (∫ x, u i x*u j x ∂P) =
      (Matrix.diagonal (fun k => r k*h k*(1-h k))) i j := by
  intro r h u
  let s := fun j x => u j x/r j
  have scale j x : u j x = r j*s j x := by
    dsimp only [s]; rw [mul_comm, div_mul_cancel₀ _ (pos j).ne']
  have mom j := hazardJumpVariance P (A j) (Y j) (ma j) (my j) (risk j) (pos j)
  have cross i j (lt : i < j) : (∫ x, s i x*s j x ∂P) = 0 :=
    hazardJumpCrossMoment P (A i) (Y i) (A j) (Y j) (ma j) (my j) (risk j)
      (nested lt.le) (exit i j lt) (pos j)
  constructor
  · intro j
    conv_lhs => enter [2,x]; rw [scale]
    rw [integral_const_mul, show (∫ x, s j x ∂P) = 0 from (mom j).1,mul_zero]
  intro i j
  have eqn x : u i x*u j x = (r i*r j)*(s i x*s j x) := by
    rw [scale i x,scale j x]; ring
  simp_rw [eqn]; rw [integral_const_mul]
  rcases lt_trichotomy i j with lt | eq | gt
  · simp [cross i j lt,Matrix.diagonal_apply_ne _ lt.ne]
  · subst j
    simp only [← sq,Matrix.diagonal_apply_eq]
    change (r i)^2 * (∫ x, (s i x)^2 ∂P) = _
    rw [show (∫ x, (s i x)^2 ∂P) = h i*(1-h i)/r i from (mom i).2]
    field_simp [(pos i).ne']
  · simp_rw [mul_comm (s i _) (s j _)]
    simp [cross j i gt,Matrix.diagonal_apply_ne _ gt.ne']
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT
/-- Variance of a linear contrast of observed finite-grid hazard scores. -/
theorem observedGridContrastVariance {J T : Type*} [Fintype J] [LinearOrder J] [MeasurableSpace T]
    (P : Measure T) [IsProbabilityMeasure P] (A Y : J → Set T)
    (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j))
    (risk : ∀ j, A j ⊆ Y j) (nested : Antitone Y)
    (exit : ∀ i j, i < j → Disjoint (A i) (Y j)) (pos : ∀ j, 0 < P.real (Y j)) (w : J → ℝ) :
    let r := fun j => P.real (Y j)
    let h := fun j => P.real (A j)/r j
    let u := fun j x => (A j).indicator (fun _ => (1:ℝ)) x -
      h j*(Y j).indicator (fun _ => (1:ℝ)) x
    Var[fun x => ∑ j, w j*u j x; P] = ∑ j, (w j)^2*r j*h j*(1-h j) := by
  intro r h u
  have moments := observedGridHazardMoments P A Y ma my risk nested exit pos
  have lp j : MemLp (u j) 2 P :=
    ((memLp_const (1:ℝ)).indicator (ma j).nullMeasurableSet).sub
      (((memLp_const (1:ℝ)).indicator (my j).nullMeasurableSet).const_mul (h j))
  have wl j := (lp j).const_mul (w j)
  have mean : (∫ x, ∑ j, w j*u j x ∂P) = 0 := by
    rw [integral_finsetSum _ fun j _ => (wl j).integrable (by norm_num)]
    apply sum_eq_zero
    intro j _
    rw [integral_const_mul,show (∫ x, u j x ∂P) = 0 from moments.1 j,mul_zero]
  rw [variance_eq_integral (memLp_finsetSum univ fun j _ => wl j).aestronglyMeasurable.aemeasurable,mean]
  simp only [sub_zero,pow_two,sum_mul,mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    swap
    · exact fun j _ => (wl j).integrable_mul (wl i)
    have term j : (∫ x, w j*u j x*(w i*u i x) ∂P) =
        (w i*w j)*(Matrix.diagonal (fun k => r k*h k*(1-h k))) i j := by
      simp_rw [show ∀ x, w j*u j x*(w i*u i x) = (w i*w j)*(u i x*u j x) by intro; ring]
      rw [integral_const_mul,moments.2 i j]
    simp_rw [term]
    simp [Matrix.diagonal_apply]; ring
  · exact fun i _ => integrable_finsetSum _ fun j _ => (wl j).integrable_mul (wl i)

/-- Greenwood variance of the observed subject-level Kaplan–Meier influence function. -/
theorem observedGreenwoodVariance {J T : Type*} [Fintype J] [LinearOrder J] [MeasurableSpace T]
    (P : Measure T) [IsProbabilityMeasure P] (A Y : J → Set T)
    (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j))
    (risk : ∀ j, A j ⊆ Y j) (nested : Antitone Y)
    (exit : ∀ i j, i < j → Disjoint (A i) (Y j)) (pos : ∀ j, 0 < P.real (Y j)) :
    let r := fun j => P.real (Y j)
    let h := fun j => P.real (A j)/r j
    let u := fun j x => (A j).indicator (fun _ => (1:ℝ)) x -
      h j*(Y j).indicator (fun _ => (1:ℝ)) x
    let S := ∏ j, (1-h j)
    (∀ j, h j < 1) →
    Var[fun x => ∑ j, (-S/(r j*(1-h j)))*u j x; P] =
      S^2 * ∑ j, h j/(r j*(1-h j)) := by
  intro r h u S hh
  rw [observedGridContrastVariance P A Y ma my risk nested exit pos
    (fun j => -S/(r j*(1-h j))),mul_sum]
  apply sum_congr rfl
  intro j _
  change (-S/(r j*(1-h j)))^2*r j*h j*(1-h j) = S^2*(h j/(r j*(1-h j)))
  field_simp [(pos j).ne',(sub_pos.mpr (hh j)).ne'] <;> ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT

/-- Sample-size times the Greenwood estimate from observed counts converges
almost surely on a finite grid with positive probability remaining at risk
after the failures at each included date. -/
theorem empiricalGreenwoodConsistency {J Ω T : Type*} [Fintype J] [MeasurableSpace Ω]
    [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (A Y : J → Set T) (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j)) :
    let count := fun (E : Set T) (n : ℕ) ω => ∑ i ∈ range n, E.indicator (fun _ => (1:ℝ)) (X i ω)
    let prob := fun (E : Set T) => ∫ ω, E.indicator (fun _ => (1:ℝ)) (X 0 ω) ∂P
    let D := fun n ω j => count (A j) n ω
    let R := fun n ω j => count (Y j) n ω
    let d := fun j => prob (A j)
    let r := fun j => prob (Y j)
    (∀ j, 0 < r j) → (∀ j, d j < r j) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n:ℝ)*(∏ j, (1-D n ω j/R n ω j))^2 *
      ∑ j, D n ω j/(R n ω j*(R n ω j-D n ω j))) atTop
      (𝓝 ((∏ j, (1-d j/r j))^2 * ∑ j, d j/(r j*(r j-d j)))) := by
  intro count prob D R d r pos remain
  have ll (E : Set T) (me : MeasurableSet E) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => count E n ω/(n:ℝ)) atTop (𝓝 (prob E)) := by
    let f := E.indicator (fun _ => (1:ℝ))
    have mf : Measurable f := measurable_const.indicator me
    have integ : Integrable (fun ω => f (X 0 ω)) P := by
      apply (integrable_const (μ := P) (1:ℝ)).mono'
        (mf.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
      exact .of_forall fun ω => by by_cases h : X 0 ω ∈ E <;> simp [f,h]
    exact strong_law_ae_real (fun i ω => f (X i ω)) integ
      (fun i j h => (ind i j h).comp mf mf) (fun i => (ident i).comp mf)
  filter_upwards [ae_all_iff.mpr (fun j => ll (A j) (ma j)),
    ae_all_iff.mpr (fun j => ll (Y j) (my j))] with ω hd hr
  have survival := tendsto_finsetProd univ (fun j _ => (tendsto_const_nhds (x := (1:ℝ))).sub
    ((hd j).div (hr j) (pos j).ne'))
  have relative := tendsto_finsetSum univ (fun j _ => (hd j).div
    ((hr j).mul ((hr j).sub (hd j))) (mul_ne_zero (pos j).ne' (sub_pos.mpr (remain j)).ne'))
  apply ((survival.pow 2).mul relative).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∏ j, (1-(D n ω j/n)/(R n ω j/n)))^2 *
    (∑ j, (D n ω j/n)/((R n ω j/n)*(R n ω j/n-D n ω j/n))) = _
  simp only [div_div_div_cancel_right₀ nn,← sub_div,div_mul_div_comm]
  rw [mul_assoc (n:ℝ),mul_left_comm (n:ℝ)]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  field_simp [nn] <;> ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Given the fixed-grid survival CLT, the conventional sample Greenwood
standard error yields a standard normal statistic for positive limit variance. -/
theorem empiricalGreenwoodStudentization {J Ω T : Type*} [Fintype J] [MeasurableSpace Ω]
    [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (A Y : J → Set T) (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j)) :
    let count := fun (E : Set T) (n : ℕ) ω => ∑ i ∈ range n, E.indicator (fun _ => (1:ℝ)) (X i ω)
    let prob := fun (E : Set T) => ∫ ω, E.indicator (fun _ => (1:ℝ)) (X 0 ω) ∂P
    let D := fun n ω j => count (A j) n ω
    let R := fun n ω j => count (Y j) n ω
    let d := fun j => prob (A j)
    let r := fun j => prob (Y j)
    let S := ∏ j, (1-d j/r j)
    let fit := fun n ω => ∏ j, (1-D n ω j/R n ω j)
    let var := S^2 * ∑ j, d j/(r j*(r j-d j))
    let V := fun n ω => (fit n ω)^2 * ∑ j, D n ω j/(R n ω j*(R n ω j-D n ω j))
    (∀ j, 0 < r j) → (∀ j, d j < r j) → 0 < var →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-S)) atTop id
      (fun _ => P) (gaussianReal 0 var.toNNReal) →
    TendstoInDistribution (fun n ω => (fit n ω-S)/Real.sqrt (V n ω)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  intro count prob D R d r S fit var V pos remain hv clt
  have mc (E : Set T) (me : MeasurableSet E) n : AEMeasurable (count E n) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (measurable_const.indicator me).comp_aemeasurable
      (ident i).aemeasurable_fst
  have md n j : AEMeasurable (fun ω => D n ω j) P := mc _ (ma j) n
  have mr n j : AEMeasurable (fun ω => R n ω j) P := mc _ (my j) n
  have meas (n : ℕ) : AEMeasurable (fun ω => (n:ℝ)*V n ω) P := by dsimp only [V,fit]; fun_prop
  have ae := empiricalGreenwoodConsistency P X ind ident A Y ma my pos remain
  have lim : TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)*V n ω) atTop (fun _ => (var.toNNReal:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (meas n).aestronglyMeasurable)
    simpa only [Real.coe_toNNReal _ hv.le,V,fit,var,S,mul_assoc] using ae
  have result := EconometricsGuide.Wald.studentizedContrast P _ _ var.toNNReal
    (Real.toNNReal_pos.mpr hv) clt lim meas
  apply result.congr _ (.of_forall fun _ => rfl)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  by_cases hn : n = 0
  · simp [hn,V,D,R,count]
  · dsimp only
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    exact mul_div_mul_left _ _ (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- On a fixed grid with positive population risk, the ordinary count
ratios eventually have the exact centered-score representation at all dates. -/
theorem empiricalHazardScoreIdentity {J Ω T : Type*} [Fintype J] [MeasurableSpace Ω]
    [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) (A Y : J → Set T)
    (my : ∀ j, MeasurableSet (Y j)) (h : J → ℝ) :
    let d := fun j => (A j).indicator (fun _ => (1:ℝ))
    let y := fun j => (Y j).indicator (fun _ => (1:ℝ))
    let r := fun n ω j => ∑ i ∈ range n, y j (X i ω)
    let f := fun n ω j => ∑ i ∈ range n, d j (X i ω)
    (∀ j, 0 < ∫ ω, y j (X 0 ω) ∂P) →
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ j, 0 < r n ω j ∧
      Real.sqrt n*(f n ω j/r n ω j-h j) =
        ((r n ω j/(n:ℝ))⁻¹)*((Real.sqrt n)⁻¹ *
          ∑ i ∈ range n, (d j (X i ω)-h j*y j (X i ω))) := by
  intro d y r f pos
  have ll j : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω j/(n:ℝ)) atTop
      (𝓝 (∫ ω, y j (X 0 ω) ∂P)) := by
    have meas : Measurable (y j) := measurable_const.indicator (my j)
    have integ : Integrable (fun ω => y j (X 0 ω)) P := by
      apply (integrable_const (μ := P) (1:ℝ)).mono'
        (meas.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
      exact .of_forall fun ω => by by_cases hz : X 0 ω ∈ Y j <;> simp [y,hz]
    exact strong_law_ae_real (fun i ω => y j (X i ω)) integ
      (fun i k hk => (ind i k hk).comp meas meas) (fun i => (ident i).comp meas)
  filter_upwards [ae_all_iff.mpr ll] with ω large
  have allpos : ∀ᶠ n : ℕ in atTop, ∀ j, 0 < r n ω j/(n:ℝ) :=
    eventually_all.mpr fun j => (large j).eventually (lt_mem_nhds (pos j))
  filter_upwards [allpos,eventually_gt_atTop 0] with n hn nn
  intro j
  have ns : 0 < (n:ℝ) := by exact_mod_cast nn
  have rs : 0 < r n ω j := (div_pos_iff_of_pos_right ns).mp (hn j)
  refine ⟨rs,?_⟩
  rw [sum_sub_distrib,← mul_sum]
  change Real.sqrt n*(f n ω j/r n ω j-h j) =
    (r n ω j/(n:ℝ))⁻¹*((Real.sqrt n)⁻¹*(f n ω j-h j*r n ω j))
  field_simp [ns.ne',rs.ne',(Real.sqrt_pos.2 ns).ne']
  nlinarith [Real.sq_sqrt ns.le, congrArg (fun z : ℝ => z*(f n ω j-h j*r n ω j)) (Real.sq_sqrt ns.le)]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Joint consistency and measurability of the count-based fitted hazards
and inverse empirical risk fractions on a fixed grid. -/
theorem empiricalGridFit {J Ω T : Type*} [Fintype J] [MeasurableSpace Ω]
    [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (A Y : J → Set T) (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j)) :
    let count := fun (E : Set T) (n : ℕ) ω => ∑ i ∈ range n, E.indicator (fun _ => (1:ℝ)) (X i ω)
    let prob := fun (E : Set T) => ∫ ω, E.indicator (fun _ => (1:ℝ)) (X 0 ω) ∂P
    let D := fun n ω j => count (A j) n ω
    let R := fun n ω j => count (Y j) n ω
    let d := fun j => prob (A j)
    let r := fun j => prob (Y j)
    let fit := fun n ω => ((fun j => D n ω j/R n ω j),(fun j => (R n ω j/(n:ℝ))⁻¹))
    (∀ j, 0 < r j) → (∀ n, AEMeasurable (fit n) P) ∧
      TendstoInMeasure P fit atTop (fun _ => ((fun j => d j/r j),(fun j => (r j)⁻¹))) := by
  intro count prob D R d r fit pos
  have mc (E : Set T) (me : MeasurableSet E) n : AEMeasurable (count E n) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (measurable_const.indicator me).comp_aemeasurable
      (ident i).aemeasurable_fst
  have mf n : AEMeasurable (fit n) P := by
    apply AEMeasurable.prodMk
    · exact aemeasurable_pi_lambda fun j => (mc _ (ma j) n).div (mc _ (my j) n)
    · exact aemeasurable_pi_lambda fun j => ((mc _ (my j) n).div_const _).inv
  refine ⟨mf,tendstoInMeasure_of_tendsto_ae (fun n => (mf n).aestronglyMeasurable) ?_⟩
  have ll (E : Set T) (me : MeasurableSet E) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => count E n ω/(n:ℝ)) atTop (𝓝 (prob E)) := by
    let f := E.indicator (fun _ => (1:ℝ))
    have mf : Measurable f := measurable_const.indicator me
    have integ : Integrable (fun ω => f (X 0 ω)) P := by
      apply (integrable_const (μ := P) (1:ℝ)).mono'
        (mf.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable
      exact .of_forall fun ω => by by_cases h : X 0 ω ∈ E <;> simp [f,h]
    exact strong_law_ae_real (fun i ω => f (X i ω)) integ
      (fun i j h => (ind i j h).comp mf mf) (fun i => (ident i).comp mf)
  filter_upwards [ae_all_iff.mpr (fun j => ll (A j) (ma j)),
    ae_all_iff.mpr (fun j => ll (Y j) (my j))] with ω hd hr
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro j
    apply ((hd j).div (hr j) (pos j).ne').congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) _ _
  · exact tendsto_pi_nhds.mpr fun j => (hr j).inv₀ (pos j).ne'
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Matrix RealInnerProductSpace
open scoped Classical
namespace EconometricsGuide.ScoreCLT
/-- Vector moments of one observed subject on the ordered event grid. -/
theorem observedGridScoreVector {J T : Type*} [Fintype J] [LinearOrder J] [MeasurableSpace T]
    (P : Measure T) [IsProbabilityMeasure P] (A Y : J → Set T)
    (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j))
    (risk : ∀ j, A j ⊆ Y j) (nested : Antitone Y)
    (exit : ∀ i j, i < j → Disjoint (A i) (Y j)) (pos : ∀ j, 0 < P.real (Y j)) :
    let r := fun j => P.real (Y j)
    let h := fun j => P.real (A j)/r j
    let u := fun j x => (A j).indicator (fun _ => (1:ℝ)) x -
      h j*(Y j).indicator (fun _ => (1:ℝ)) x
    let U := fun x => (WithLp.toLp 2 (fun j => u j x) : EuclideanSpace ℝ J)
    let D := Matrix.diagonal (fun j => r j*h j*(1-h j))
    MemLp U 2 P ∧ (∫ x, U x ∂P) = 0 ∧ ∀ t : EuclideanSpace ℝ J,
      Var[fun x => ⟪U x,t⟫;P] = t ⬝ᵥ D *ᵥ t := by
  intro r h u U D
  have lp j : MemLp (u j) 2 P :=
    ((memLp_const (1:ℝ)).indicator (ma j).nullMeasurableSet).sub
      (((memLp_const (1:ℝ)).indicator (my j).nullMeasurableSet).const_mul (h j))
  refine ⟨MemLp.of_eval_piLp lp, ?_, ?_⟩
  · ext j
    rw [eval_integral_piLp (f := U) (fun k => (lp k).integrable (by norm_num))]
    exact (observedGridHazardMoments P A Y ma my risk nested exit pos).1 j
  · intro t
    have eqn x : ⟪U x,t⟫ = ∑ j, t j*u j x := by
      simp [PiLp.inner_apply,U]
    simp_rw [eqn]
    rw [observedGridContrastVariance P A Y ma my risk nested exit pos]
    change (∑ j, (t j)^2*r j*h j*(1-h j)) = _
    simp only [D,mulVec_diagonal,dotProduct]
    apply sum_congr rfl
    intro j _
    ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter Matrix RealInnerProductSpace
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Fixed-grid Kaplan–Meier CLT for the unmodified sample count ratios. -/
theorem empiricalKaplanMeierCLT {J Ω T : Type*} [Fintype J] [LinearOrder J]
    [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → T) (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (A Y : J → Set T) (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j))
    (risk : ∀ j, A j ⊆ Y j) (nested : Antitone Y)
    (exit : ∀ i j, i < j → Disjoint (A i) (Y j)) :
    let μ := P.map (X 0)
    let r := fun j => μ.real (Y j)
    let h := fun j => μ.real (A j)/r j
    let S := ∏ j, (1-h j)
    let count := fun (E : Set T) n ω => ∑ i ∈ range n, E.indicator (fun _ => (1:ℝ)) (X i ω)
    let fit := fun n ω => ((fun j => count (A j) n ω/count (Y j) n ω),
      (fun j => (count (Y j) n ω/(n:ℝ))⁻¹))
    (∀ j, 0 < r j) → (∀ j, h j < 1) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*((∏ j, (1-(fit n ω).1 j))-S))
      atTop id (fun _ => P) (gaussianReal 0 (S^2*∑ j, h j/(r j*(1-h j))).toNNReal) := by
  intro μ r h S count fit pos hh
  have mx := (ident 0).aemeasurable_fst
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply_of_aemeasurable mx]⟩
  let U := fun x => (WithLp.toLp 2 (fun j => (A j).indicator (fun _ => (1:ℝ)) x -
    h j*(Y j).indicator (fun _ => (1:ℝ)) x) : EuclideanSpace ℝ J)
  let D := Matrix.diagonal (fun j => r j*h j*(1-h j))
  have mU : Measurable U := by
    apply (PiLp.continuous_toLp _ _).measurable.comp
    exact Measurable.of_eval fun j => (measurable_const.indicator (ma j)).sub
      ((measurable_const.indicator (my j)).const_mul _)
  obtain ⟨lp,center,cov⟩ := observedGridScoreVector μ A Y ma my risk nested exit pos
  change MemLp U 2 μ at lp
  change (∫ x, U x ∂μ) = 0 at center
  have cov' t : Var[fun ω => ⟪U (X 0 ω),t⟫;P] = t ⬝ᵥ D *ᵥ t := by
    have mi : Measurable (fun x => ⟪U x,t⟫) := by fun_prop
    exact (variance_map mi.aemeasurable mx).symm.trans (cov t)
  have prob (E : Set T) (me : MeasurableSet E) :
      (∫ ω, E.indicator (fun _ => (1:ℝ)) (X 0 ω) ∂P) = μ.real E := by
    rw [← integral_map mx (measurable_const.indicator me).aestronglyMeasurable]
    simp [integral_indicator me,μ]
  have hr j : 0 < ∫ ω, (Y j).indicator (fun _ => (1:ℝ)) (X 0 ω) ∂P := by
    rw [prob _ (my j)]; exact pos j
  have joint := empiricalGridFit P X (fun _ _ h => ind.indepFun h) ident A Y ma my hr
  have consistent : TendstoInMeasure P fit atTop (fun _ => (h,fun j => (r j)⁻¹)) := by
    simpa only [prob _ (ma _),prob _ (my _)] using joint.2
  have hp j : 0 ≤ h j := div_nonneg measureReal_nonneg (pos j).le
  have psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun j =>
    mul_nonneg (mul_nonneg (pos j).le (hp j)) (sub_pos.mpr (hh j)).le
  have km := kaplanMeierLimitEventually P univ.toList h (fun j => (r j)⁻¹)
    (fun i ω => U (X i ω)) ((memLp_map_measure_iff mU.aestronglyMeasurable mx).1 lp)
    ((integral_map mx mU.aestronglyMeasurable).symm.trans center)
    (ind.comp (fun _ => U) (fun _ => mU)) (fun i => (ident i).comp mU)
    D psd cov' fit consistent joint.1
  have eqn := empiricalHazardScoreIdentity P X (fun _ _ h => ind.indepFun h) ident A Y my h hr
  have law := km (by
    filter_upwards [eqn] with ω hw
    filter_upwards [hw] with n hn
    intro j
    simpa [U,fit,count,PiLp.smul_apply] using (hn j).2)
  have target := kaplanMeierGreenwoodLaw h r pos hp hh
  refine ⟨?_,aemeasurable_id,?_⟩
  · intro n
    simpa [S,prod_map_toList] using law.forall_aemeasurable n
  · have l := law.tendsto
    simpa only [prod_map_toList,D,target.map_eq,Measure.map_id,S] using l
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Count-based Kaplan–Meier statistic with the sample Greenwood standard error. -/
theorem kaplanMeierGreenwoodStatistic {J Ω T : Type*} [Fintype J] [LinearOrder J]
    [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → T) (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (A Y : J → Set T) (ma : ∀ j, MeasurableSet (A j)) (my : ∀ j, MeasurableSet (Y j))
    (risk : ∀ j, A j ⊆ Y j) (nested : Antitone Y)
    (exit : ∀ i j, i < j → Disjoint (A i) (Y j)) :
    let count := fun (E : Set T) (n : ℕ) ω => ∑ i ∈ range n, E.indicator (fun _ => (1:ℝ)) (X i ω)
    let prob := fun (E : Set T) => ∫ ω, E.indicator (fun _ => (1:ℝ)) (X 0 ω) ∂P
    let D := fun n ω j => count (A j) n ω
    let R := fun n ω j => count (Y j) n ω
    let d := fun j => prob (A j)
    let r := fun j => prob (Y j)
    let S := ∏ j, (1-d j/r j)
    let fit := fun n ω => ∏ j, (1-D n ω j/R n ω j)
    let var := S^2 * ∑ j, d j/(r j*(r j-d j))
    let V := fun n ω => (fit n ω)^2 * ∑ j, D n ω j/(R n ω j*(R n ω j-D n ω j))
    (∀ j, 0 < r j) → (∀ j, d j < r j) → 0 < var →
    TendstoInDistribution (fun n ω => (fit n ω-S)/Real.sqrt (V n ω)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  intro count prob D R d r S fit var V pos remain hv
  apply empiricalGreenwoodStudentization P X (fun _ _ h => ind.indepFun h) ident
    A Y ma my pos remain hv
  let μ := P.map (X 0)
  have ep E (me : MeasurableSet E) : μ.real E = prob E := by
    dsimp only [prob]
    rw [← integral_map (ident 0).aemeasurable_fst (measurable_const.indicator me).aestronglyMeasurable]
    simp [μ,integral_indicator me]
  have rp j : 0 < μ.real (Y j) := (ep _ (my j)).symm ▸ pos j
  have hp j : μ.real (A j)/μ.real (Y j) < 1 := by
    rw [div_lt_one (rp j),ep _ (ma j),ep _ (my j)]; exact remain j
  have clt := empiricalKaplanMeierCLT P X ind ident A Y ma my risk nested exit rp hp
  have term j : (d j/r j)/(r j*(1-d j/r j)) = d j/(r j*(r j-d j)) := by
    have h := (pos j).ne'
    have k := (sub_pos.mpr (remain j)).ne'
    field_simp [h,k] <;> ring
  change TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-S))
    atTop id (fun _ => P) (gaussianReal 0 var.toNNReal)
  dsimp only at clt
  simp_rw [show ∀ j, (P.map (X 0)).real (A j) = d j from fun j => ep _ (ma j),
    show ∀ j, (P.map (X 0)).real (Y j) = r j from fun j => ep _ (my j),term] at clt
  exact clt
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- Exponentiating a consistent cumulative hazard with a Gaussian limit
multiplies the root-n variance by squared population survival. -/
theorem exponentialSurvivalOfRootNLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : ℕ → Ω → ℝ) (a : ℝ) (v : NNReal)
    (clt : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(H n ω-a))
      atTop id (fun _ => P) (gaussianReal 0 v)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(Real.exp (-H n ω)-Real.exp (-a)))
      atTop id (fun _ => P) (gaussianReal 0 (NNReal.mk (Real.exp (-a)^2) (sq_nonneg _)*v)) := by
  let f := fun t : ℝ => Real.exp (-t)
  have df : HasDerivAt f (-Real.exp (-a)) a := by
    simpa [f] using ((hasDerivAt_id a).neg.exp)
  have cont : Continuous (dslope f a) := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : x=a
    · subst x; exact continuousAt_dslope_same.2 df.differentiableAt
    · exact (continuousAt_dslope_of_ne hx).2 (by dsimp [f]; fun_prop)
  let k := fun n : ℕ => (Real.sqrt n)⁻¹
  have shrink : Tendsto k atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have small : TendstoInMeasure P (fun n _ => k n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => shrink)
  have law := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => dslope f a (a+p.2*p.1) * p.1) (by fun_prop) small (fun _ => aemeasurable_const)
  have tr := law.congr (Y := fun (n : ℕ) ω => Real.sqrt n*(f (H n ω)-f a))
    (T := fun z : ℝ => -Real.exp (-a)*z) (fun n => .of_forall fun ω => by
      change dslope f a (a+k n*(Real.sqrt n*(H n ω-a)))*(Real.sqrt n*(H n ω-a)) = Real.sqrt n*(f (H n ω)-f a)
      by_cases hn : n = 0
      · simp [hn,k]
      have sn := (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ)<n)).ne'
      simp only [k,inv_mul_cancel_left₀ sn,add_sub_cancel] 
      rw [← sub_smul_dslope f a (H n ω),smul_eq_mul]; ring)
    (.of_forall fun z => by simp [dslope_same,df.deriv])
  have gauss := gaussianReal_const_mul
    (show HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) from ⟨aemeasurable_id,Measure.map_id⟩)
    (-Real.exp (-a))
  have mapped := gauss.map_eq
  simp only [id_eq,mul_zero,neg_sq] at mapped
  refine ⟨tr.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [id_eq,Measure.map_id,mapped,mul_zero,neg_sq,f] using tr.tendsto

theorem exponentialSurvivalCLT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : ℕ → Ω → ℝ) (a : ℝ) (v : NNReal)
    (mh : ∀ n, AEMeasurable (H n) P) (consistent : TendstoInMeasure P H atTop (fun _ => a))
    (clt : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(H n ω-a))
      atTop id (fun _ => P) (gaussianReal 0 v)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(Real.exp (-H n ω)-Real.exp (-a)))
      atTop id (fun _ => P) (gaussianReal 0 (NNReal.mk (Real.exp (-a)^2) (sq_nonneg _)*v)) :=
  exponentialSurvivalOfRootNLimit P H a v clt
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- At any collection of observed event times, the difference between
exponential Nelson–Aalen survival and the Kaplan–Meier product is bounded
by the sum of squared hazard jumps. -/
theorem productLimitJumpBound {I : Type*} (s : Finset I) (h : I → ℝ)
    (valid : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1) :
    0 ≤ Real.exp (-(∑ i ∈ s, h i)) - ∏ i ∈ s, (1-h i) ∧
    Real.exp (-(∑ i ∈ s, h i)) - (∏ i ∈ s, (1-h i)) ≤ ∑ i ∈ s, (h i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₁ := valid i (mem_insert_self ..)
    have hs j (hj : j ∈ s) := valid j (mem_insert_of_mem hj)
    obtain ⟨lo,up⟩ := ih hs
    have single : 0 ≤ Real.exp (-h i)-(1-h i) := by linarith [add_one_le_exp (-h i)]
    have hi' : Real.exp (-h i)-(1-h i) ≤ (h i)^2 := by
      have aux : Real.exp (-h i) ≤ (1+h i)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (h i)])
      have calc' : (1+h i)⁻¹ ≤ 1-h i+(h i)^2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0<1+h i)]
        nlinarith [pow_nonneg h₁.1 3]
      linarith
    let S := ∏ j ∈ s, (1-h j)
    have nonneg : 0 ≤ S := prod_nonneg fun j hj => sub_nonneg.mpr (hs j hj).2
    have cap : S ≤ 1 := Finset.prod_le_one₀ (fun j hj => sub_nonneg.mpr (hs j hj).2)
      (fun j hj => by linarith [(hs j hj).1])
    have ex := exp_le_one_iff.mpr (neg_nonpos.mpr h₁.1)
    rw [sum_insert hi,prod_insert hi,sum_insert hi,neg_add,Real.exp_add]
    change 0 ≤ _ - (1-h i)*S ∧ _ - (1-h i)*S ≤ _
    have eqn : Real.exp (-h i)*Real.exp (-(∑ j ∈ s, h j))-(1-h i)*S =
      Real.exp (-h i)*(Real.exp (-(∑ j ∈ s, h j))-S)+(Real.exp (-h i)-(1-h i))*S := by ring
    rw [eqn]
    exact ⟨add_nonneg (mul_nonneg (exp_pos _).le lo) (mul_nonneg single nonneg),
      by linarith [(mul_le_of_le_one_left lo ex).trans up,
        (mul_le_of_le_one_right single cap).trans hi']⟩

/-- For a risk fraction bounded below by c and at most b tied failures per
event time, the survival approximation error is at most b/(c² n).
The bound holds on every prefix of the observed event times. -/
theorem productLimitRiskBound {I : Type*} (s : Finset I) (d r : I → ℝ)
    (n c b : ℝ) (bn : 0 ≤ b) (hn : 0<n) (hc : 0<c) (total : ∑ i ∈ s, d i ≤ n)
    (risk : ∀ i ∈ s, c*n ≤ r i)
    (deaths : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ r i ∧ d i ≤ b) :
    |Real.exp (-(∑ i ∈ s, d i/r i)) - ∏ i ∈ s, (1-d i/r i)| ≤ b/(c^2*n) := by
  have floor := mul_pos hc hn
  have pos i (hi : i ∈ s) := lt_of_lt_of_le floor (risk i hi)
  have h := productLimitJumpBound s (fun i => d i/r i) fun i hi =>
    ⟨div_nonneg (deaths i hi).1 (pos i hi).le,(div_le_one (pos i hi)).mpr (deaths i hi).2.1⟩
  rw [abs_of_nonneg h.1]
  apply h.2.trans
  calc
    _ ≤ ∑ i ∈ s, (b/(c*n)^2)*d i := by
      apply sum_le_sum
      intro i hi
      have di := deaths i hi
      have low := risk i hi
      rw [div_pow]
      calc
        _ ≤ (d i)^2/(c*n)^2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos floor)
          (by nlinarith [mul_self_le_mul_self floor.le low])
        _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right di.2.2 di.1]) (sq_nonneg _)
    _ = (b/(c*n)^2)*(∑ i ∈ s, d i) := (mul_sum ..).symm
    _ ≤ (b/(c*n)^2)*n := mul_le_mul_of_nonneg_left total (div_nonneg bn (sq_nonneg _))
    _ = _ := by field_simp

/-- At a fixed horizon the sample product inherits the Gaussian survival
limit when tied failure counts stay bounded and the risk fraction stays positive. -/
theorem eventTimeProductOfHazardLimit {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : ℕ → Ω → Finset I) (d r : ℕ → Ω → I → ℝ)
    (b c a : ℝ) (v : NNReal) (hb : 0 ≤ b) (hc : 0 < c) :
    let H := fun n ω => ∑ i ∈ s n ω, d n ω i/r n ω i
    let K := fun n ω => ∏ i ∈ s n ω, (1-d n ω i/r n ω i)
    (∀ n, AEMeasurable (H n) P) → (∀ n, AEMeasurable (K n) P) →
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, (∑ i ∈ s n ω, d n ω i) ≤ n ∧
      ∀ i ∈ s n ω, c*n ≤ r n ω i ∧ 0 ≤ d n ω i ∧ d n ω i ≤ r n ω i ∧ d n ω i ≤ b) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(H n ω-a)) atTop id (fun _ => P) (gaussianReal 0 v) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(K n ω-Real.exp (-a))) atTop id
      (fun _ => P) (gaussianReal 0 (NNReal.mk (Real.exp (-a)^2) (sq_nonneg _) * v)) := by
  intro H K mh mk good clt
  let E := fun (n : ℕ) ω => Real.sqrt n*(K n ω-Real.exp (-H n ω))
  have me n : AEMeasurable (E n) P := by dsimp [E]; fun_prop
  have small : TendstoInMeasure P E atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae fun n => (me n).aestronglyMeasurable
    filter_upwards [good] with ω hw
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have lim := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by simpa using lim.const_mul (b/c^2))
    filter_upwards [hw,eventually_gt_atTop 0] with n hn hp
    have np : 0 < (n:ℝ) := by exact_mod_cast hp
    have h := productLimitRiskBound (s n ω) (d n ω) (r n ω) n c b hb np hc hn.1
      (fun i hi => (hn.2 i hi).1) (fun i hi => (hn.2 i hi).2)
    change ‖Real.sqrt n*(K n ω-Real.exp (-H n ω))‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq
    field_simp [hc.ne',np.ne',(Real.sqrt_pos.2 np).ne']
    nlinarith [congrArg (fun x : ℝ => b*x) (Real.sq_sqrt np.le)]
  have expLaw := exponentialSurvivalOfRootNLimit P H a v clt
  apply (expLaw.add_of_tendstoInMeasure_const small me).congr _ (.of_forall fun _ => add_zero _)
  exact fun n => .of_forall fun ω => by dsimp only [Pi.add_apply,E]; ring

theorem eventTimeProductCLT {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : ℕ → Ω → Finset I) (d r : ℕ → Ω → I → ℝ)
    (b c a : ℝ) (v : NNReal) (hb : 0 ≤ b) (hc : 0 < c) :
    let H := fun n ω => ∑ i ∈ s n ω, d n ω i/r n ω i
    let K := fun n ω => ∏ i ∈ s n ω, (1-d n ω i/r n ω i)
    (∀ n, AEMeasurable (H n) P) → (∀ n, AEMeasurable (K n) P) →
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, (∑ i ∈ s n ω, d n ω i) ≤ n ∧
      ∀ i ∈ s n ω, c*n ≤ r n ω i ∧ 0 ≤ d n ω i ∧ d n ω i ≤ r n ω i ∧ d n ω i ≤ b) →
    TendstoInMeasure P H atTop (fun _ => a) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(H n ω-a)) atTop id (fun _ => P) (gaussianReal 0 v) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(K n ω-Real.exp (-a))) atTop id
      (fun _ => P) (gaussianReal 0 (NNReal.mk (Real.exp (-a)^2) (sq_nonneg _) * v)) := by
  intro H K mh mk good _ clt
  exact eventTimeProductOfHazardLimit P s d r b c a v hb hc mh mk good clt
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- Atomlessness is needed only on marked failures. Censoring times can
have atoms, including a common administrative censoring time. -/
theorem observedFailureTimesDistinct {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (t : T → ℝ) (mt : Measurable t) (A : Set T) (ma : MeasurableSet A)
    (noAtom : ∀ u, μ {z | z ∈ A ∧ t z = u} = 0) :
    ∀ᵐ ω ∂P, Set.InjOn (fun i => t (X i ω)) {i | X i ω ∈ A} := by
  let B := {p : T × T | p.2 ∈ A ∧ t p.2 = t p.1}
  have mb : MeasurableSet B := (ma.preimage measurable_snd).inter
    (measurableSet_eq_fun (mt.comp measurable_snd) (mt.comp measurable_fst))
  have zero : (μ.prod μ) B = 0 := by
    rw [Measure.prod_apply mb]
    exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x => noAtom (t x))
  have pair i j : ∀ᵐ ω ∂P, X j ω ∈ A → t (X i ω) = t (X j ω) → i = j := by
    by_cases ij : i = j
    · exact .of_forall fun _ _ _ => ij
    have prod := (indepFun_iff_map_prod_eq_prod_map_map (mx i).aemeasurable
      (mx j).aemeasurable).1 (ind i j ij)
    rw [law i,law j] at prod
    have null : P ((fun ω => (X i ω,X j ω)) ⁻¹' B) = 0 := by
      rw [← Measure.map_apply ((mx i).prodMk (mx j)) mb,prod,zero]
    have avoid := (ae_iff.mpr (by simpa [Set.preimage] using null) : ∀ᵐ ω ∂P, ω ∉ (fun ω => (X i ω,X j ω)) ⁻¹' B)
    filter_upwards [avoid] with ω ok
    exact fun hj eq => False.elim (ok ⟨hj,eq.symm⟩)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (pair i)] with ω good
  exact fun i _ j hj eq => good i j hj eq
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Sampling bounds at the actual distinct event dates. Only marked
failures must be atomless; censoring may have point masses. -/
theorem observedEventCountBounds {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (t : T → ℝ) (mt : Measurable t) (A : Set T) (ma : MeasurableSet A)
    (noAtom : ∀ u, (P.map (X 0)) {z | z ∈ A ∧ t z = u} = 0)
    (τ c : ℝ) (horizon : ∀ z ∈ A, t z ≤ τ)
    (floor : c < ∫ ω, (if τ ≤ t (X 0 ω) then (1:ℝ) else 0) ∂P) :
    let failures := fun n ω => (Finset.range n).filter fun i => X i ω ∈ A
    let dates := fun n ω => (failures n ω).image fun i => t (X i ω)
    let deaths := fun n ω u => ((failures n ω).filter fun i => t (X i ω) = u).card
    let risk := fun n ω u => ∑ i ∈ Finset.range n, if u ≤ t (X i ω) then (1:ℝ) else 0
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (∑ u ∈ dates n ω, deaths n ω u) ≤ n ∧
      ∀ u ∈ dates n ω, deaths n ω u = 1 ∧ c*n ≤ risk n ω u ∧ 1 ≤ risk n ω u := by
  intro failures dates deaths risk
  let : IsProbabilityMeasure (P.map (X 0)) := ⟨by simp [Measure.map_apply_of_aemeasurable (mx 0).aemeasurable]⟩
  have distinct := observedFailureTimesDistinct P X mx ind _ (fun i => (ident i).map_eq) t mt A ma noAtom
  have lower := EconometricsGuide.Survival.horizonRiskFloor P X ind ident t mt τ c floor
  filter_upwards [distinct,lower] with ω inj low
  filter_upwards [low,eventually_gt_atTop 0] with n hn np
  have one u (hu : u ∈ dates n ω) : deaths n ω u = 1 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext k
    simp only [mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hk,eq⟩
      exact inj (mem_filter.mp hk).2 (mem_filter.mp hi).2 eq
    · rintro rfl; exact ⟨hi,rfl⟩
  constructor
  · calc
      _ = (dates n ω).card := by rw [sum_congr rfl one]; simp
      _ ≤ (failures n ω).card := card_image_le
      _ ≤ n := (card_filter_le ..).trans_eq (card_range _)
  intro u hu
  refine ⟨one u hu,?_,?_⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact (le_div_iff₀ (by exact_mod_cast np : (0:ℝ)<n)).1
      (hn _ (horizon _ (mem_filter.mp hi).2)).1
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have b := single_le_sum (f := fun k => if t (X i ω) ≤ t (X k ω) then (1:ℝ) else 0)
      (fun k _ => by split_ifs <;> norm_num) (mem_filter.mp hi).1
    simpa [risk] using b
end EconometricsGuide.ScoreCLT
open Finset
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- Grouping observed failures by exit date gives the subject-level
Nelson–Aalen estimator for every sample, including samples with ties. -/
theorem observedHazardGroupByDate {T : Type*} (X : ℕ → T) (n : ℕ) (time : T → ℝ)
    (A : Set T) :
    let failures := (range n).filter fun i => X i ∈ A
    let dates := failures.image fun i => time (X i)
    let count := fun t => (failures.filter fun i => time (X i) = t).card
    let Y := fun t i => if t ≤ time (X i) then (1:ℝ) else 0
    let risk := fun t => ∑ i ∈ range n, Y t i
    let p := fun t => (∑ i : Fin n, Y t i)/(n:ℝ)
    let m := A.indicator (fun _ => (1:ℝ))
    (∑ t ∈ dates, (count t:ℝ)/risk t) =
      (∑ i : Fin n, m (X i)/p (time (X i)))/(n:ℝ) := by
  intro failures dates count Y risk p m
  by_cases hz : n=0
  · subst n; simp [failures,dates]
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hz
  have frac t : p t = risk t/(n:ℝ) := congrArg (fun z : ℝ => z/n) (Fin.sum_univ_eq_sum_range (Y t) n)
  calc
    _ = ∑ t ∈ dates, ∑ i ∈ failures.filter (fun i => time (X i)=t), 1/risk (time (X i)) := by
      apply sum_congr rfl
      intro t ht
      simp_rw [show (count t:ℝ)/risk t = ∑ _i ∈ failures.filter (fun i => time (X i)=t), 1/risk t by simp [count,div_eq_mul_inv]]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = ∑ i ∈ failures, 1/risk (time (X i)) :=
      sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (fun i => time (X i)) hi) _
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => m (X i)/p (time (X i))) n,sum_div]
      simp only [failures,sum_filter]
      apply sum_congr rfl
      intro i _
      rw [frac]
      by_cases ha : X i ∈ A <;> simp [m,ha,div_eq_mul_inv,nn,mul_assoc,mul_left_comm,mul_comm]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- Measurability of the product over random observed failure dates when
marked times are almost surely distinct. The subject-indexed factors use
the inclusive risk set, so simultaneous censoring is counted. -/
theorem observedEventProductMeasurable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (X : ℕ → Ω → T) (mx : ∀ i, Measurable (X i))
    (t : T → ℝ) (mt : Measurable t) (A : Set T) (ma : MeasurableSet A)
    (distinct : ∀ᵐ ω ∂P, Set.InjOn (fun i => t (X i ω)) {i | X i ω ∈ A}) (n : ℕ) :
    let failures := fun ω => (Finset.range n).filter fun i => X i ω ∈ A
    let dates := fun ω => (failures ω).image fun i => t (X i ω)
    let deaths := fun ω u => ((failures ω).filter fun i => t (X i ω)=u).card
    let risk := fun ω u => ∑ i ∈ Finset.range n, if u ≤ t (X i ω) then (1:ℝ) else 0
    AEMeasurable (fun ω => ∏ u ∈ dates ω, (1-(deaths ω u:ℝ)/risk ω u)) P := by
  intro failures dates deaths risk
  let F := fun i ω => if X i ω ∈ A then 1-1/risk ω (t (X i ω)) else 1
  have mf i : Measurable (F i) := by
    have mr : Measurable (fun ω => risk ω (t (X i ω))) :=
      Finset.measurable_sum _ fun j _ => measurable_const.piecewise
        (measurableSet_le (mt.comp (mx i)) (mt.comp (mx j))) measurable_const
    exact (measurable_const.sub (measurable_const.div mr)).piecewise (ma.preimage (mx i)) measurable_const
  apply (Finset.measurable_prod (Finset.range n) fun i _ => mf i).aemeasurable.congr
  filter_upwards [distinct] with ω inj
  have restricted : Set.InjOn (fun i => t (X i ω)) (failures ω) :=
    inj.mono fun i hi => (Finset.mem_filter.mp hi).2
  change (∏ i ∈ Finset.range n, F i ω) = ∏ u ∈ (failures ω).image _, _
  rw [Finset.prod_image restricted]
  have one i (hi : i ∈ failures ω) : deaths ω (t (X i ω)) = 1 := by
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨hj,eq⟩ => restricted hj hi eq, fun e => by subst j; exact ⟨hi,rfl⟩⟩
  calc
    _ = ∏ i ∈ failures ω, (1-1/risk ω (t (X i ω))) := by simp [failures,prod_filter,F]
    _ = _ := prod_congr rfl fun i hi => by rw [one i hi]; norm_num
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Fixed-horizon product-limit law on the sample's observed failure dates. -/
theorem observedEventKaplanMeierCLT {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time : T → ℝ) (mt : Measurable time) (A : Set T) (ma : MeasurableSet A)
    (τ c : ℝ) (hc : 0 < c) (horizon : ∀ z ∈ A, time z ≤ τ)
    (noAtom : ∀ u, (P.map (X 0)) {z | z ∈ A ∧ time z = u} = 0) :
    let μ := P.map (X 0)
    let Y := fun t z => if t ≤ time z then (1:ℝ) else 0
    let q := fun t => ∫ z, Y t z ∂μ
    let m := A.indicator (fun _ => (1:ℝ))
    let z := A.indicator (fun x => 1/q (time x))
    let target := ∫ x, z x ∂μ
    let B := A.indicator (fun x => 1/(q (time x))^2)
    let a := fun y => ∫ x, B x*(Y (time x) y-q (time x)) ∂μ
    let p := fun n ω t => (∑ j : Fin n, Y t (X j ω))/(n:ℝ)
    let est := fun n ω => (∑ i : Fin n, m (X i ω)/p n ω (time (X i ω)))/(n:ℝ)
    let ψ := fun x => z x-target-a x
    let failures := fun n ω => (Finset.range n).filter fun i => X i ω ∈ A
    let dates := fun n ω => (failures n ω).image fun i => time (X i ω)
    let deaths := fun n ω u => ((failures n ω).filter fun i => time (X i ω) = u).card
    let risk := fun n ω u => ∑ i ∈ Finset.range n, if u ≤ time (X i ω) then (1:ℝ) else 0
    let S := Real.exp (-target)
    c < q τ → TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*
      ((∏ u ∈ dates n ω, (1-(deaths n ω u:ℝ)/risk n ω u))-S))
      atTop id (fun _ => P) (gaussianReal 0 (NNReal.mk (S^2) (sq_nonneg _) *
        (Var[ψ ∘ X 0;P]).toNNReal)) := by
  intro μ Y q m z target B a p est ψ failures dates deaths risk S floor
  let H := fun n ω => ∑ u ∈ dates n ω, (deaths n ω u:ℝ)/risk n ω u
  have group n ω : H n ω = est n ω :=
    observedHazardGroupByDate (fun i => X i ω) n time A
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply_of_aemeasurable (mx 0).aemeasurable]⟩
  have distinct := observedFailureTimesDistinct P X mx (fun _ _ h => ind.indepFun h)
    μ (fun i => (ident i).map_eq) time mt A ma noAtom
  have prob : (∫ ω, Y τ (X 0 ω) ∂P) = q τ := by
    have my : Measurable (Y τ) := measurable_const.piecewise (measurableSet_le measurable_const mt) measurable_const
    exact (integral_map (mx 0).aemeasurable my.aestronglyMeasurable).symm
  have bounds := observedEventCountBounds P X mx (fun _ _ h => ind.indepFun h)
    ident time mt A ma noAtom τ c horizon (prob.symm ▸ floor)
  apply eventTimeProductOfHazardLimit P dates (fun n ω u => (deaths n ω u:ℝ)) risk
    1 c target _ (by norm_num) hc
  · intro n
    change AEMeasurable (H n) P
    have mp (i : Fin n) : Measurable (fun ω => p n ω (time (X i ω))) := by
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro j _
      exact measurable_const.piecewise (measurableSet_le (mt.comp (mx i)) (mt.comp (mx j))) measurable_const
    have mm : Measurable m := measurable_const.indicator ma
    have me : Measurable (est n) := (Finset.measurable_sum univ fun (i : Fin n) _ =>
      (mm.comp (mx i)).div (mp i)).div_const _
    exact me.aemeasurable.congr (.of_forall fun ω => (group n ω).symm)
  · exact observedEventProductMeasurable P X mx time mt A ma distinct
  · filter_upwards [bounds] with ω hw
    filter_upwards [hw] with n hn
    constructor
    · exact_mod_cast hn.1
    · intro u hu
      obtain ⟨one,low,le⟩ := hn.2 u hu
      change deaths n ω u = 1 at one
      change c*n ≤ risk n ω u ∧ 0 ≤ (deaths n ω u:ℝ) ∧ _ 
      simp only [one,Nat.cast_one,zero_le_one,le_refl,true_and,and_true]; exact ⟨low,le⟩
  · have law := nelsonAalenCLT P X mx ind ident time mt A ma τ c hc horizon floor
    apply law.congr _ (.of_forall fun _ => rfl)
    exact fun n => .of_forall fun ω => by
      change Real.sqrt n*(est n ω-target) = Real.sqrt n*(H n ω-target)
      rw [group]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT
/-- Cancel the centering terms to express the hazard influence as the
observed failure contribution minus the integral up to the subject's exit. -/
theorem hazardInfluenceAtExit {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (time : T → ℝ) (mt : Measurable time)
    (A : Set T) (ma : MeasurableSet A) (c : ℝ) (hc : 0 < c) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂P
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    let z := A.indicator (fun x => 1/q x)
    let ψ := fun y => z y - (∫ x, z x ∂P) - a y
    (∀ x ∈ A, c ≤ q x) → ∀ y, ψ y = z y - ∫ x, B x * Y x y ∂P := by
  intro Y q B H a z ψ floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mz : Measurable z := (measurable_const.div mq).indicator ma
  have iz : Integrable z P := by
    apply (integrable_const (μ := P) (1/c)).mono' mz.aestronglyMeasurable
    filter_upwards with x
    by_cases h : x ∈ A
    · simp only [z,indicator_of_mem h,Real.norm_eq_abs,abs_of_pos (one_div_pos.2 (hc.trans_le (floor x h)))]
      exact one_div_le_one_div_of_le hc (floor x h)
    · simp [z,h,hc.le]
  have bq x : B x*q x = z x := by
    by_cases h : x ∈ A
    · simp only [B,z,indicator_of_mem h]
      field_simp [(hc.trans_le (floor x h)).ne']
    · simp [B,z,h]
  intro y
  have ib : Integrable (fun x => B x*Y x y) P := by
    apply (integrable_const (μ := P) (1/c^2)).mono'
      (mb.mul (my.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    filter_upwards with x
    change ‖B x*Y x y‖ ≤ 1/c^2
    by_cases h : x ∈ A
    · have cap := one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (floor x h) 2)
      dsimp only [B,Y]; rw [indicator_of_mem h]
      split_ifs <;> simp_all [sq_nonneg]
    · simp [B,h,sq_nonneg]
  have eqn x : H x y = B x*Y x y-z x := by simp only [H,mul_sub,bq]
  change z y-(∫ x, z x ∂P)-(∫ x, H x y ∂P) = _
  simp_rw [eqn]
  rw [integral_sub ib iz]; ring
end EconometricsGuide.ScoreCLT
open MeasureTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- Squaring an integral supported on atomless marked event times gives
twice the ordered-pair integral. Other exit times may have atoms. -/
theorem markedTimeSquareIntegral {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (t : T → ℝ) (mt : Measurable t) (A : Set T)
    (ma : MeasurableSet A) (noAtom : ∀ u, P {z | z ∈ A ∧ t z = u} = 0)
    (f : T → ℝ) (hf : Integrable f P) (support : ∀ x ∉ A, f x = 0) :
    (∫ x, f x ∂P)^2 = 2 * ∫ x, f x * (∫ y in {y | t y ≤ t x}, f y ∂P) ∂P := by
  let E := {z : T × T | t z.2 ≤ t z.1}
  let F := E.indicator (fun z : T × T => f z.1 * f z.2)
  have mE : MeasurableSet E := measurableSet_le (mt.comp measurable_snd) (mt.comp measurable_fst)
  have hF : Integrable F (P.prod P) := (hf.mul_prod hf).indicator mE
  let D := {z : T × T | z.2 ∈ A ∧ t z.2 = t z.1}
  have mD : MeasurableSet D := (ma.preimage measurable_snd).inter
    (measurableSet_eq_fun (mt.comp measurable_snd) (mt.comp measurable_fst))
  have null : (P.prod P) D = 0 := by
    rw [Measure.prod_apply mD]
    exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x => noAtom (t x))
  have split : (fun z : T × T => f z.1*f z.2) =ᵐ[P.prod P] fun z => F z + F z.swap := by
    have avoid : ∀ᵐ z ∂P.prod P, z ∉ D := ae_iff.mpr (by simpa using null)
    filter_upwards [avoid] with z hz
    by_cases eq : t z.2 = t z.1
    · have zero := support z.2 (fun h => hz ⟨h,eq⟩)
      simp [F,E,indicator_apply,zero]
    · rcases lt_or_gt_of_ne eq with lt | gt
      · simp [F,E,indicator_apply,lt.le,not_le_of_gt lt]
      · simp [F,E,indicator_apply,gt.le,not_le_of_gt gt,mul_comm]
  have triangle : (∫ z, F z ∂P.prod P) =
      ∫ x, f x * (∫ y in {y | t y ≤ t x}, f y ∂P) ∂P := by
    rw [integral_prod F hF]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    dsimp only
    rw [← integral_const_mul, ← integral_indicator (measurableSet_le mt measurable_const)]
    rfl
  rw [pow_two,← integral_prod_mul,integral_congr_ae split,integral_add (g := fun z : T × T => F z.swap) hF hF.swap,
    integral_prod_swap,triangle]
  ring
end EconometricsGuide.ScoreCLT
open MeasureTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- The squared accumulated risk integral through any exit date is a
single integral of its current weight times its accumulated value. -/
theorem markedCumulativeSquare {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (t : T → ℝ) (mt : Measurable t) (A : Set T)
    (ma : MeasurableSet A) (noAtom : ∀ u, P {z | z ∈ A ∧ t z = u} = 0)
    (B : T → ℝ) (ib : Integrable B P) (support : ∀ x ∉ A, B x = 0) :
    let C := fun u => ∫ x in {x | t x ≤ u}, B x ∂P
    ∀ u, (C u)^2 = 2 * ∫ x in {x | t x ≤ u}, B x * C (t x) ∂P := by
  intro C u
  let E := fun u => {x | t x ≤ u}
  have me v : MeasurableSet (E v) := measurableSet_le mt measurable_const
  let f := (E u).indicator B
  have supp x (hx : x ∉ A) : f x = 0 := by
    by_cases h : x ∈ E u <;> simp [f,h,support x hx]
  have sq := markedTimeSquareIntegral P t mt A ma noAtom f (ib.indicator (me u)) supp
  change (∫ x in E u, B x ∂P)^2 = 2 * ∫ x in E u, B x*C (t x) ∂P
  rw [← integral_indicator (me u),← integral_indicator (me u)]
  refine sq.trans ?_
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ E u
  · have sub : E (t x) ⊆ E u := fun y h => le_trans (show t y ≤ t x from h) (show t x ≤ u from hx)
    change f x * (∫ y in E (t x), f y ∂P) = _
    simp only [f,indicator_of_mem hx,setIntegral_indicator (me u),inter_eq_left.mpr sub]
    rfl
  · simp [f,hx]
end EconometricsGuide.ScoreCLT
open MeasureTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- Averaging a stopped integral weights each event by its population risk fraction. -/
theorem averageIntegralAtExit {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (t : T → ℝ) (mt : Measurable t) (g : T → ℝ) (ig : Integrable g P) :
    (∫ y, ∫ x in {x | t x ≤ t y}, g x ∂P ∂P) =
      ∫ x, g x * (∫ y, if t x ≤ t y then (1:ℝ) else 0 ∂P) ∂P := by
  let F := fun x y => if t x ≤ t y then g x else 0
  have iF : Integrable (Function.uncurry F) (P.prod P) :=
    (ig.comp_fst P).indicator (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd))
  have stop y : (∫ x in {x | t x ≤ t y}, g x ∂P) = ∫ x, F x y ∂P := by
    rw [← integral_indicator (measurableSet_le mt measurable_const)]
    rfl
  simp_rw [stop]
  rw [← integral_integral_swap iF]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y => by dsimp [F]; split_ifs <;> simp

/-- The expected square of the accumulated event contribution equals twice
its risk-weighted cross term at exit. -/
theorem expectedMarkedCumulativeSquare {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (t : T → ℝ) (mt : Measurable t) (A : Set T)
    (ma : MeasurableSet A) (noAtom : ∀ u, P {z | z ∈ A ∧ t z = u} = 0)
    (B : T → ℝ) (ib : Integrable B P) (support : ∀ x ∉ A, B x = 0) :
    let C := fun u => ∫ x in {x | t x ≤ u}, B x ∂P
    Integrable (fun x => B x*C (t x)) P →
    (∫ x, (C (t x))^2 ∂P) = 2*(∫ x, B x*C (t x) *
      (∫ y, if t x ≤ t y then (1:ℝ) else 0 ∂P) ∂P) := by
  intro C ic
  have sq := markedCumulativeSquare P t mt A ma noAtom B ib support
  change ∀ u, (C u)^2 = _ at sq
  simp_rw [sq,integral_const_mul]
  rw [averageIntegralAtExit P t mt _ ic]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT
/-- Under atomless marked failure times, the Nelson–Aalen influence
variance is the integral of inverse squared population risk over failures. -/
theorem observedHazardGreenwoodVariance {T : Type*} [MeasurableSpace T] (P : Measure T)
    [IsProbabilityMeasure P] (time : T → ℝ) (mt : Measurable time)
    (A : Set T) (ma : MeasurableSet A) (c : ℝ) (hc : 0 < c)
    (noAtom : ∀ u, P {x | x ∈ A ∧ time x = u} = 0) :
    let Y := fun x y => if time x ≤ time y then (1:ℝ) else 0
    let q := fun x => ∫ y, Y x y ∂P
    let B := A.indicator (fun x => 1/(q x)^2)
    let H := fun x y => B x * (Y x y - q x)
    let a := fun y => ∫ x, H x y ∂P
    let z := A.indicator (fun x => 1/q x)
    let ψ := fun y => z y - (∫ x, z x ∂P) - a y
    (∀ x ∈ A, c ≤ q x) → Var[ψ;P] = ∫ x, B x ∂P := by
  intro Y q B H a z ψ floor
  have my : Measurable (Function.uncurry Y) := measurable_const.piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have mq : Measurable q := my.stronglyMeasurable.integral_prod_right.measurable
  have mb : Measurable B := (measurable_const.div (mq.pow_const 2)).indicator ma
  have mz : Measurable z := (measurable_const.div mq).indicator ma
  have bq x : B x*q x = z x := by
    by_cases h : x ∈ A
    · simp only [B,z,indicator_of_mem h]
      field_simp [(hc.trans_le (floor x h)).ne']
    · simp [B,z,h]
  have zl : MemLp z 2 P := by
    apply MemLp.of_bound mz.aestronglyMeasurable (1/c)
    apply Filter.Eventually.of_forall
    intro x
    by_cases h : x ∈ A
    · simp only [z,indicator_of_mem h,Real.norm_eq_abs,abs_of_pos (one_div_pos.2 (hc.trans_le (floor x h)))]
      exact one_div_le_one_div_of_le hc (floor x h)
    · simp [z,h,hc.le]
  have bl : MemLp B 2 P := by
    apply MemLp.of_bound mb.aestronglyMeasurable (1/c^2)
    apply Filter.Eventually.of_forall
    intro x
    by_cases h : x ∈ A
    · simp only [B,indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/q x^2)]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (floor x h) 2)
    · simp [B,h,sq_nonneg]
  let C := fun y => ∫ x in {x | time x ≤ time y}, B x ∂P
  have form y : ψ y = z y - C y := by
    rw [show ψ y = _ from hazardInfluenceAtExit P time mt A ma c hc floor y]
    congr 1
    change (∫ x, B x*Y x y ∂P) = ∫ x in {x | time x ≤ time y}, B x ∂P
    rw [← integral_indicator (measurableSet_le mt measurable_const)]
    apply integral_congr_ae
    exact .of_forall fun x => by by_cases h : time x ≤ time y <;> simp [Y,indicator_apply,h]
  obtain ⟨mψ,lψ,mean⟩ := hazardInfluenceMoments P time mt A ma c hc floor
  have cl : MemLp C 2 P := (zl.sub lψ).ae_eq (.of_forall fun y => by
    change z y-ψ y = C y
    rw [form]; ring)
  have eqn := expectedMarkedCumulativeSquare P time mt A ma noAtom B (bl.integrable (by norm_num))
    (fun x hx => by simp [B,hx]) (bl.integrable_mul cl)
  change (∫ x, (C x)^2 ∂P) = 2*∫ x, B x*C x*q x ∂P at eqn
  have cross x : B x*C x*q x = z x*C x := by rw [← bq]; ring
  simp_rw [cross] at eqn
  have sq x : (z x)^2 = B x := by
    by_cases h : x ∈ A <;> simp [z,B,h,div_pow]
  have alg x : (ψ x)^2 = B x - 2*(z x*C x) + (C x)^2 := by rw [form,← sq]; ring
  change (∫ x, ψ x ∂P) = 0 at mean
  rw [variance_eq_integral mψ.aemeasurable,mean]
  simp only [sub_zero]
  change (∫ x, (ψ x)^2 ∂P) = _
  simp_rw [alg]
  have ci := (zl.integrable_mul cl).const_mul 2
  rw [integral_add (f := fun x => B x-2*(z x*C x)) ((bl.integrable (by norm_num)).sub ci)
    cl.integrable_sq,integral_sub (g := fun x => 2*(z x*C x)) (bl.integrable (by norm_num)) ci,integral_const_mul,eqn]
  ring
end EconometricsGuide.ScoreCLT
open Finset
namespace EconometricsGuide.ScoreCLT

/-- Linearization of the Cox risk-set mean at a failure date.
The numerator residual is the risk-weighted covariate centered at the
population mean. Only the product of two estimation errors remains. -/
theorem coxRiskMeanExpansion (a b m q c : ℝ) (hc : 0 < c) (hb : c ≤ b) (hq : c ≤ q) :
    let e := a-m*b
    let rem := a/b-m-e/q
    rem = -(e*(b-q))/(b*q) ∧ |rem| ≤ (e^2+(b-q)^2)/(2*c^2) := by
  intro e rem
  have bp := hc.trans_le hb
  have qp := hc.trans_le hq
  have eqn : rem = -(e*(b-q))/(b*q) := by
    dsimp [rem,e]; field_simp [bp.ne',qp.ne']; ring
  refine ⟨eqn,?_⟩
  rw [eqn,abs_div,abs_neg,abs_mul,abs_of_pos (mul_pos bp qp)]
  have den : c^2 ≤ b*q := by simpa [pow_two] using mul_le_mul hb hq hc.le bp.le
  have bound : 2*(|e| * |b-q|) ≤ e^2+(b-q)^2 := by
    nlinarith [sq_nonneg (|e| - |b-q|),sq_abs e,sq_abs (b-q)]
  calc
    _ ≤ |e| * |b-q| / c^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc) den
    _ ≤ _ := by rw [div_le_div_iff₀ (sq_pos_of_pos hc) (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right bound (sq_nonneg c)]

/-- The average nonlinear error in the accumulated Cox score is bounded
by the mean squared numerator residual and mean squared risk error. -/
theorem coxScoreExpansionBound {I : Type*} (s : Finset I) (a b m q : I → ℝ)
    (n c : ℝ) (hn : 0 < n) (hc : 0 < c) (hb : ∀ i ∈ s, c ≤ b i)
    (hq : ∀ i ∈ s, c ≤ q i) :
    let e := fun i => a i-m i*b i
    |(∑ i ∈ s, (a i/b i-m i-e i/q i))/n| ≤
      ((∑ i ∈ s, ((e i)^2+(b i-q i)^2))/n)/(2*c^2) := by
  intro e
  rw [abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hn.le |>.trans
  calc
    _ ≤ (∑ i ∈ s, ((e i)^2+(b i-q i)^2)/(2*c^2))/n := by
      apply div_le_div_of_nonneg_right _ hn.le
      exact sum_le_sum fun i hi => (coxRiskMeanExpansion _ _ _ _ c hc (hb i hi) (hq i hi)).2
    _ = _ := by rw [← sum_div]; ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.ScoreCLT

/-- Squared error for a bounded risk-set contribution evaluated at each
subject and averaged over the same sample, including self observations. -/
theorem weightedRiskMeanSquare {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (W : T × T → ℝ) (mw : Measurable W) (K : ℝ) (hk : 0 < K)
    (cap : ∀ z, |W z| ≤ K) (n : ℕ) (hn : 0 < n) :
    let q := fun x => ∫ y, W (x,y) ∂μ
    let p := fun (i : Fin n) ω => (∑ j : Fin n, W (X i ω,X j ω))/(n:ℝ)
    (∫ ω, (∑ i : Fin n, (p i ω-q (X i ω))^2)/(n:ℝ) ∂P) ≤
      (2*K)^2*(2/n+2/(n:ℝ)^2) := by
  intro q p
  let H := fun z : T × T => (W z-q z.1)/(2*K)
  have scale : 0 < 2*K := by positivity
  have mq : Measurable q := (show StronglyMeasurable (Function.uncurry fun x y => W (x,y)) from mw.stronglyMeasurable).integral_prod_right.measurable
  have mh : Measurable H := (mw.sub (mq.comp measurable_fst)).div_const _
  have bq x : |q x| ≤ K := by
    simpa [q] using norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => W (x,y))
      (.of_forall fun y => cap (x,y))
  have bh z : |H z| ≤ 1 := by
    rw [show H z = _ from rfl,abs_div,abs_of_pos scale,div_le_one scale]
    exact (abs_sub _ _).trans (by linarith [cap z,bq z.1])
  have row : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0 := by
    apply Filter.Eventually.of_forall
    intro x
    have iw : Integrable (fun y => W (x,y)) μ := (integrable_const (μ := μ) K).mono'
      ((mw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (.of_forall fun y => cap (x,y))
    dsimp only [H]
    rw [integral_div,integral_sub iw (integrable_const _)]
    simp [q]
  have base := EconometricsGuide.Survival.averageRiskSecondMoment P X mx ind μ law H mh bh row n hn
  have eqn (i : Fin n) ω : ((∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ)) =
      (p i ω-q (X i ω))/(2*K) := by
    simp only [H,p,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hk.ne',Nat.ne_of_gt hn] <;> ring
  simp_rw [eqn,div_pow,← sum_div,div_right_comm _ ((2*K)^2) (n:ℝ),integral_div] at base
  rw [integral_div,mul_comm ((2*K)^2)]
  exact (div_le_iff₀ (sq_pos_of_pos scale)).1 base
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset
namespace EconometricsGuide.ScoreCLT

/-- Same-sample error bounds for both risk-set rows in the Cox score.
The first row uses the population risk-weighted covariate mean at the
index subject's exit. The weight can be the Cox exponential weight. -/
theorem coxRiskRowMoments {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (time w v m : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mv : Measurable v) (mm : Measurable m) (K L : ℝ) (hk : 0 < K) (hl : 0 < L)
    (bw : ∀ x, |w x| ≤ K) (bv : ∀ x, |v x| ≤ L) (bm : ∀ x, |m x| ≤ L)
    (n : ℕ) (hn : 0 < n) :
    let R := fun x y => if time x ≤ time y then w y else 0
    let q := fun x => ∫ y, R x y ∂μ
    let b := fun (i : Fin n) ω => (∑ j : Fin n, R (X i ω) (X j ω))/(n:ℝ)
    let a := fun (i : Fin n) ω => (∑ j : Fin n, R (X i ω) (X j ω)*v (X j ω))/(n:ℝ)
    (∀ x, (∫ y, R x y*v y ∂μ) = m x*q x) →
    (∫ ω, (∑ i : Fin n, (a i ω-m (X i ω)*b i ω)^2)/(n:ℝ) ∂P) ≤
      (2*K*L)^2*(2/n+2/(n:ℝ)^2) ∧
    (∫ ω, (∑ i : Fin n, (b i ω-q (X i ω))^2)/(n:ℝ) ∂P) ≤
      (2*K)^2*(2/n+2/(n:ℝ)^2) := by
  intro R q b a mean
  have mr : Measurable (Function.uncurry R) := (mw.comp measurable_snd).piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have cap x y : |R x y| ≤ K := by dsimp [R]; split_ifs <;> simp [bw,hk.le]
  refine ⟨?_,weightedRiskMeanSquare P X mx ind μ law _ mr K hk (fun z => cap z.1 z.2) n hn⟩
  let H := fun z : T × T => R z.1 z.2*(v z.2-m z.1)/(2*K*L)
  have scale : 0 < 2*K*L := by positivity
  have mh : Measurable H := (mr.mul ((mv.comp measurable_snd).sub (mm.comp measurable_fst))).div_const _
  have bound z : |H z| ≤ 1 := by
    change |R z.1 z.2*(v z.2-m z.1)/(2*K*L)| ≤ 1
    rw [abs_div,abs_mul,abs_of_pos scale,div_le_one scale]
    have diff := (abs_sub (v z.2) (m z.1)).trans (add_le_add (bv _) (bm _))
    exact (mul_le_mul (cap _ _) diff (abs_nonneg _) hk.le).trans_eq (by ring)
  have center : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) = 0 := by
    apply Filter.Eventually.of_forall
    intro x
    have rwgt : Measurable (R x) := mr.comp (measurable_const.prodMk measurable_id)
    have ir : Integrable (R x) μ := (integrable_const (μ := μ) K).mono' rwgt.aestronglyMeasurable
      (.of_forall fun y => cap x y)
    have iv : Integrable (fun y => R x y*v y) μ := (integrable_const (μ := μ) (K*L)).mono'
      ((rwgt.mul mv).aestronglyMeasurable) (.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul (cap x y) (bv y) (abs_nonneg _) hk.le)
    dsimp only [H]
    simp_rw [mul_sub]
    rw [integral_div,integral_sub iv (ir.mul_const _),integral_mul_const,mean]
    change (m x*q x-q x*m x)/(2*K*L) = 0
    ring
  have result := EconometricsGuide.Survival.averageRiskSecondMoment P X mx ind μ law H mh bound center n hn
  have eqn (i : Fin n) ω : (∑ j : Fin n, H (X i ω,X j ω))/(n:ℝ) =
      (a i ω-m (X i ω)*b i ω)/(2*K*L) := by
    simp only [H,a,b,← sum_div,mul_sub,sum_sub_distrib,← sum_mul]
    ring
  simp_rw [eqn,div_pow,← sum_div,div_right_comm _ ((2*K*L)^2) (n:ℝ),integral_div] at result
  rw [integral_div,mul_comm ((2*K*L)^2)]
  exact (div_le_iff₀ (sq_pos_of_pos scale)).1 result
end EconometricsGuide.ScoreCLT
open MeasureTheory Finset Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT

/-- On the good risk-set event the root-n remainder tail is bounded by
the expected total squared row error, including rows without failures. -/
theorem coxScoreRemainderTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (s : Ω → Finset (Fin n))
    (a b m q : Ω → Fin n → ℝ) (G : Set Ω) (c ε : ℝ) (hc : 0 < c) (he : 0 < ε)
    (floor : ∀ ω ∈ G, ∀ i ∈ s ω, c ≤ b ω i ∧ c ≤ q ω i) :
    let e := fun ω i => a ω i-m ω i*b ω i
    let U := fun ω => (∑ i, (e ω i)^2)/(n:ℝ)
    let V := fun ω => (∑ i, (b ω i-q ω i)^2)/(n:ℝ)
    let R := fun ω => (∑ i ∈ s ω, (a ω i/b ω i-m ω i-e ω i/q ω i))/(n:ℝ)
    Integrable U P → Integrable V P →
    P.real (G ∩ {ω | ε ≤ Real.sqrt n * |R ω|}) ≤
      ((∫ ω, U ω ∂P)+(∫ ω, V ω ∂P))/(ε*(2*c^2)/Real.sqrt n) := by
  intro e U V R iu iv
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sp := Real.sqrt_pos.2 np
  have threshold : 0 < ε*(2*c^2)/Real.sqrt n := by positivity
  have sub : G ∩ {ω | ε ≤ Real.sqrt n * |R ω|} ⊆
      {ω | ε*(2*c^2)/Real.sqrt n ≤ U ω+V ω} := by
    rintro ω ⟨hg,large⟩
    have h := coxScoreExpansionBound (s ω) (a ω) (b ω) (m ω) (q ω) n c np hc
      (fun i hi => (floor ω hg i hi).1) (fun i hi => (floor ω hg i hi).2)
    have incl : (∑ i ∈ s ω, ((e ω i)^2+(b ω i-q ω i)^2))/(n:ℝ) ≤ U ω+V ω := by
      rw [show U ω+V ω = (∑ i, ((e ω i)^2+(b ω i-q ω i)^2))/n by simp [U,V,sum_add_distrib,add_div]]
      exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)) np.le
    have bound : |R ω| *(2*c^2) ≤ U ω+V ω := ((le_div_iff₀ (by positivity : 0<2*c^2)).1 h).trans incl
    change ε ≤ Real.sqrt n * |R ω| at large
    change ε*(2*c^2)/Real.sqrt n ≤ _
    apply (div_le_iff₀ sp).2
    calc
      _ ≤ (Real.sqrt n * |R ω|)*(2*c^2) := mul_le_mul_of_nonneg_right large (by positivity)
      _ = (|R ω| *(2*c^2))*Real.sqrt n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bound sp.le
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (le_div_iff₀ threshold).2
  rw [mul_comm,← integral_add iu iv]
  apply mul_meas_ge_le_integral_of_nonneg (f := fun ω => U ω+V ω) _ (iu.add iv)
  exact .of_forall fun ω => by dsimp [U,V]; positivity
/-- Uniform empirical Cox denominator bound up to a fixed follow-up horizon. -/
theorem coxEmpiricalRiskFloor {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w : T → ℝ) (mt : Measurable time) (τ c d : ℝ)
    (hd : 0 ≤ d) (lower : ∀ z, d ≤ w z)
    (floor : c < ∫ ω, (if τ ≤ time (X 0 ω) then (1:ℝ) else 0) ∂P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ≤ τ, d*c ≤
      (∑ i ∈ range n, if t ≤ time (X i ω) then w (X i ω) else 0)/(n:ℝ) := by
  filter_upwards [EconometricsGuide.Survival.horizonRiskFloor P X ind ident time mt τ c floor]
    with ω hω
  filter_upwards [hω] with n hn
  intro t ht
  calc
    _ ≤ d*((∑ i ∈ range n, if t ≤ time (X i ω) then (1:ℝ) else 0)/n) :=
      mul_le_mul_of_nonneg_left (hn t ht).1 hd
    _ = _ := by rw [← mul_div_assoc, mul_sum]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply sum_le_sum
      intro i hi
      split_ifs <;> simp [lower]


/-- At every date through the horizon, the population weighted risk mass
dominates the horizon survival probability times the minimum risk weight. -/
theorem coxPopulationRiskFloor {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (time w : T → ℝ)
    (mt : Measurable time) (iw : Integrable w μ) (τ c d : ℝ)
    (hd : 0 ≤ d) (lower : ∀ z, d ≤ w z)
    (floor : c ≤ ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ)
    (t : ℝ) (ht : t ≤ τ) :
    d*c ≤ ∫ z, (if t ≤ time z then w z else 0) ∂μ := by
  have ms (u : ℝ) : MeasurableSet {z | u ≤ time z} := measurableSet_le measurable_const mt
  have ii := (integrable_const (μ := μ) (1:ℝ)).indicator (ms τ)
  have ir := iw.indicator (ms t)
  apply (mul_le_mul_of_nonneg_left floor hd).trans
  rw [← integral_const_mul]
  apply integral_mono (ii.const_mul d) ir
  intro z
  by_cases hz : τ ≤ time z
  · simp [hz, ht.trans hz, lower]
  · by_cases hy : t ≤ time z <;> simp [hz, hy, hd.trans (lower z)]


/-- Root-n negligibility of the Cox ratio remainder under a high-probability
denominator floor and a reciprocal-sample-size bound on the row moments. -/
theorem coxScoreRemainderVanishes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : (n : ℕ) → Ω → Finset (Fin n))
    (a b m q : (n : ℕ) → Ω → Fin n → ℝ) (G : ℕ → Set Ω) (c C : ℝ)
    (hc : 0 < c) (good : Tendsto (fun n => P.real (G n)ᶜ) atTop (𝓝 0))
    (floor : ∀ n ω, ω ∈ G n → ∀ i ∈ s n ω, c ≤ b n ω i ∧ c ≤ q n ω i) :
    let e := fun n ω i => a n ω i-m n ω i*b n ω i
    let U := fun n ω => (∑ i, (e n ω i)^2)/(n:ℝ)
    let V := fun n ω => (∑ i, (b n ω i-q n ω i)^2)/(n:ℝ)
    let R := fun n ω => (∑ i ∈ s n ω, (a n ω i/b n ω i-m n ω i-e n ω i/q n ω i))/(n:ℝ)
    (∀ n > 0, Integrable (U n) P ∧ Integrable (V n) P) →
    (∀ n > 0, (∫ ω, U n ω ∂P)+(∫ ω, V n ω ∂P) ≤ C/n) →
    ∀ ε > 0, Tendsto (fun (n : ℕ) => P.real {ω | ε ≤ Real.sqrt n * |R n ω|}) atTop (𝓝 0) := by
  intro e U V R integrable moments ε he
  have inv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := good.add (inv.const_mul (C/(ε*(2*c^2))))
  simp only [mul_zero, add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun n => measureReal_nonneg)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let A := {ω | ε ≤ Real.sqrt n * |R n ω|}
  have incl : A ⊆ (G n)ᶜ ∪ (G n ∩ A) := by intro ω h; by_cases hg : ω ∈ G n <;> simp_all
  have h := coxScoreRemainderTail P n hn (s n) (a n) (b n) (m n) (q n)
    (G n) c ε hc he (floor n) (integrable n hn).1 (integrable n hn).2
  apply ((measureReal_mono incl (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
  apply add_le_add_right
  apply h.trans
  apply (div_le_div_of_nonneg_right (moments n hn) (by positivity)).trans
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sp := Real.sqrt_pos.2 np
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt np.le]

/-- Combined mean-square bound for the iid weighted risk rows in the score expansion. -/
theorem coxCombinedRowMomentRate {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ j, P.map (X j) = μ)
    (time w v m : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mv : Measurable v) (mm : Measurable m) (K L : ℝ) (hk : 0 < K) (hl : 0 < L)
    (bw : ∀ x, |w x| ≤ K) (bv : ∀ x, |v x| ≤ L) (bm : ∀ x, |m x| ≤ L)
    (n : ℕ) (hn : 0 < n) :
    let R := fun x y => if time x ≤ time y then w y else 0
    let q := fun x => ∫ y, R x y ∂μ
    let b := fun (i : Fin n) ω => (∑ j : Fin n, R (X i ω) (X j ω))/(n:ℝ)
    let a := fun (i : Fin n) ω => (∑ j : Fin n, R (X i ω) (X j ω)*v (X j ω))/(n:ℝ)
    (∀ x, (∫ y, R x y*v y ∂μ) = m x*q x) →
    (∫ ω, (∑ i : Fin n, (a i ω-m (X i ω)*b i ω)^2)/(n:ℝ) ∂P) +
    (∫ ω, (∑ i : Fin n, (b i ω-q (X i ω))^2)/(n:ℝ) ∂P) ≤
      (4*((2*K*L)^2+(2*K)^2))/(n:ℝ) := by
  intro R q b a mean
  obtain ⟨hu,hv⟩ := coxRiskRowMoments P X mx ind μ law time w v m mt mw mv mm
    K L hk hl bw bv bm n hn mean
  apply (add_le_add hu hv).trans
  rw [← add_mul]
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have rate : 2/(n:ℝ)+2/(n:ℝ)^2 ≤ 4/n := by
    field_simp
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  calc
    _ ≤ ((2*K*L)^2+(2*K)^2)*(4/n) := mul_le_mul_of_nonneg_left rate (by positivity)
    _ = _ := by ring


/-- A measurable horizon event supplies the denominator floor simultaneously at
all earlier dates, and its complement has vanishing probability. -/
theorem coxGoodRiskEvents {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) (time w : T → ℝ)
    (mt : Measurable time) (mw : Measurable w) (τ c d : ℝ)
    (hd : 0 ≤ d) (lower : ∀ z, d ≤ w z)
    (floor : c < ∫ ω, (if τ ≤ time (X 0 ω) then (1:ℝ) else 0) ∂P) :
    let risk := fun (n : ℕ) ω (t : ℝ) =>
      (∑ i ∈ range n, if t ≤ time (X i ω) then w (X i ω) else 0)/(n:ℝ)
    let G := fun n => {ω | d*c ≤ risk n ω τ}
    Tendsto (fun n => P.real (G n)ᶜ) atTop (𝓝 0) ∧
      ∀ n ω, ω ∈ G n → ∀ t ≤ τ, d*c ≤ risk n ω t := by
  intro risk G
  have mg n : MeasurableSet (G n) := by
    apply measurableSet_le measurable_const
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i hi
    exact ((mw.comp (mx i)).piecewise (measurableSet_le measurable_const
      (mt.comp (mx i))) measurable_const)
  have eventual := coxEmpiricalRiskFloor P X ind ident time w mt τ c d hd lower floor
  constructor
  · let f := fun n => (G n)ᶜ.indicator (fun _ : Ω => (1:ℝ))
    have conv : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
      filter_upwards [eventual] with ω h
      apply tendsto_const_nhds.congr'
      filter_upwards [h] with n hn
      have mem : ω ∈ G n := hn τ le_rfl
      simp [f,mem]
    have lim := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
      (fun n => (measurable_const.indicator (mg n).compl).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => by
        change ‖f n ω‖ ≤ 1
        by_cases h : ω ∈ G n <;> simp [f,h]) conv
    simpa [f,integral_indicator, (mg _).compl, measureReal_def] using lim
  · intro n ω h t ht
    apply h.trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply sum_le_sum
    intro i hi
    split_ifs <;> first | rfl | exact hd.trans (lower _) | grind


/-- Same-sample Cox risk-ratio linearization for failures before a fixed horizon. -/
theorem sampledCoxRiskLinearization {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time w v m : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mv : Measurable v) (mm : Measurable m) (K L d c τ : ℝ)
    (hk : 0 < K) (hl : 0 < L) (hd : 0 < d) (hc : 0 < c)
    (bw : ∀ x, |w x| ≤ K) (bv : ∀ x, |v x| ≤ L) (bm : ∀ x, |m x| ≤ L)
    (lower : ∀ x, d ≤ w x)
    (floor : c < ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ)
    (s : (n : ℕ) → Ω → Finset (Fin n)) (dates : ∀ n ω i, i ∈ s n ω → time (X i ω) ≤ τ) :
    let W := fun x y => if time x ≤ time y then w y else 0
    let q := fun x => ∫ y, W x y ∂μ
    let b := fun n ω (i : Fin n) => (∑ j : Fin n, W (X i ω) (X j ω))/(n:ℝ)
    let a := fun n ω (i : Fin n) => (∑ j : Fin n, W (X i ω) (X j ω)*v (X j ω))/(n:ℝ)
    (∀ x, (∫ y, W x y*v y ∂μ) = m x*q x) →
    ∀ ε > 0, Tendsto (fun (n : ℕ) => P.real {ω | ε ≤ Real.sqrt n *
      |(∑ i ∈ s n ω, (a n ω i/b n ω i-m (X i ω)-
        (a n ω i-m (X i ω)*b n ω i)/q (X i ω)))/(n:ℝ)|}) atTop (𝓝 0) := by
  intro W q b a mean
  have ident i : IdentDistrib (X i) (X 0) P P :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩
  have mi : Measurable (fun z => if τ ≤ time z then (1:ℝ) else 0) :=
    measurable_const.piecewise (measurableSet_le measurable_const mt) measurable_const
  have fp := floor
  rw [← law 0, integral_map (mx 0).aemeasurable mi.aestronglyMeasurable] at fp
  obtain ⟨good,emp⟩ := coxGoodRiskEvents P X mx (fun _ _ h => ind.indepFun h) ident
    time w mt mw τ c d hd.le lower fp
  have iw : Integrable w μ := (integrable_const K).mono' mw.aestronglyMeasurable (.of_forall bw)
  apply coxScoreRemainderVanishes P s a b (fun _ ω i => m (X i ω)) (fun _ ω i => q (X i ω))
    _ (d*c) (4*((2*K*L)^2+(2*K)^2)) (mul_pos hd hc) good
  · intro n ω hg i hi
    have ht := dates n ω i hi
    constructor
    · dsimp only [b]
      rw [Fin.sum_univ_eq_sum_range (fun j => W (X i ω) (X j ω)) n]
      exact emp n ω hg _ ht
    · exact coxPopulationRiskFloor μ time w mt iw τ c d hd.le lower floor.le _ ht
  · intro n hn
    have mW : Measurable (Function.uncurry W) := (mw.comp measurable_snd).piecewise
      (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
    have cap x y : |W x y| ≤ K := by dsimp [W]; split_ifs <;> simp [bw,hk.le]
    have mq : Measurable q := mW.stronglyMeasurable.integral_prod_right.measurable
    have bq x : |q x| ≤ K := by
      simpa [q] using norm_integral_le_of_norm_le_const
        (μ := μ) (f := W x) (.of_forall (cap x))
    have row (i j : Fin n) : Measurable (fun ω => W (X i ω) (X j ω)) :=
      mW.comp ((mx i).prodMk (mx j))
    have lrow (i j : Fin n) : MemLp (fun ω => W (X i ω) (X j ω)) ⊤ P :=
      MemLp.of_bound (row i j).aestronglyMeasurable K (.of_forall fun ω => cap _ _)
    have lv i : MemLp (fun ω => v (X i ω)) ⊤ P :=
      MemLp.of_bound (mv.comp (mx i)).aestronglyMeasurable L (.of_forall fun ω => bv _)
    have lm i : MemLp (fun ω => m (X i ω)) ⊤ P :=
      MemLp.of_bound (mm.comp (mx i)).aestronglyMeasurable L (.of_forall fun ω => bm _)
    have lq i : MemLp (fun ω => q (X i ω)) ⊤ P :=
      MemLp.of_bound (mq.comp (mx i)).aestronglyMeasurable K (.of_forall fun ω => bq _)
    have lb (i : Fin n) : MemLp (fun ω => b n ω i) ⊤ P := by
      simpa [b,div_eq_mul_inv] using (memLp_finsetSum _ (fun j _ => lrow i j)).mul_const (n:ℝ)⁻¹
    have la (i : Fin n) : MemLp (fun ω => a n ω i) ⊤ P := by
      simpa [a,div_eq_mul_inv] using (memLp_finsetSum _ (fun j _ => (lrow i j).mul (lv j))).mul_const (n:ℝ)⁻¹
    constructor
    · apply Integrable.div_const
      apply integrable_finsetSum
      intro i hi
      exact (((la i).sub ((lm i).mul (lb i))).mono_exponent (by simp : (2:ENNReal) ≤ ⊤)).integrable_sq
    · apply Integrable.div_const
      apply integrable_finsetSum
      intro i hi
      exact (((lb i).sub (lq i)).mono_exponent (by simp : (2:ENNReal) ≤ ⊤)).integrable_sq
  · intro n hn
    exact coxCombinedRowMomentRate P X mx ind μ law time w v m mt mw mv mm K L hk hl bw bv bm n hn mean


/-- Project the Cox risk-set correction onto its second subject.
B is the failure mark divided by the population risk at the index exit. -/
theorem coxKernelProjection {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (B m v : T → ℝ) (W : T → T → ℝ)
    (iw : ∀ x, Integrable (W x) μ)
    (iv : ∀ x, Integrable (fun y => W x y * v y) μ)
    (mean : ∀ x, (∫ y, W x y*v y ∂μ) = m x*(∫ y, W x y ∂μ)) :
    let H := fun x y => B x*(W x y*(v y-m x))
    let a := fun y => ∫ x, H x y ∂μ
    Integrable (Function.uncurry H) (μ.prod μ) →
    (∫ y, a y ∂μ) = 0 ∧
      (∀ᵐ x ∂μ, (∫ y, H x y-a y ∂μ) = 0) ∧
      (∀ᵐ y ∂μ, (∫ x, H x y-a y ∂μ) = 0) := by
  intro H a ih
  have row x : (∫ y, H x y ∂μ) = 0 := by
    dsimp only [H]
    rw [integral_const_mul]
    simp only [mul_sub]
    rw [integral_sub (iv x) ((iw x).mul_const _),integral_mul_const,mean]
    ring
  have centered : (∫ y, a y ∂μ) = 0 := by
    change (∫ y, ∫ x, H x y ∂μ ∂μ) = 0
    rw [← integral_integral_swap ih]
    simp [row]
  refine ⟨centered,?_,?_⟩
  · filter_upwards [ih.prod_right_ae] with x hx
    rw [integral_sub (f := H x) (g := a) hx ih.integral_prod_right,row,centered,sub_zero]
  · filter_upwards [ih.prod_left_ae] with y hy
    rw [integral_sub (f := fun x => H x y) hy (integrable_const _)]
    simp [a]

/-- Finite-sample second moment of the projected off-diagonal Cox correction. -/
theorem coxOffDiagonalProjectionRate {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (B m v : T → ℝ) (W : T → T → ℝ)
    (iw : ∀ x, Integrable (W x) μ) (iv : ∀ x, Integrable (fun y => W x y*v y) μ)
    (mean : ∀ x, (∫ y, W x y*v y ∂μ) = m x*(∫ y, W x y ∂μ))
    (K : ℝ) (hk : 0 ≤ K) (n : ℕ) (hn : 0 < n) :
    let H := fun x y => B x*(W x y*(v y-m x))
    let a := fun y => ∫ x, H x y ∂μ
    Measurable (Function.uncurry H) → (∀ x y, |H x y| ≤ K) →
    (∫ ω, ((∑ ij : Fin n × Fin n, if ij.1 = ij.2 then 0 else
      H (X ij.1 ω) (X ij.2 ω)-a (X ij.2 ω))/(n:ℝ)^2)^2 ∂P) ≤ 8*K^2/(n:ℝ)^2 := by
  intro H a mh cap
  have ih : Integrable (Function.uncurry H) (μ.prod μ) :=
    (integrable_const K).mono' mh.aestronglyMeasurable (.of_forall fun z => cap z.1 z.2)
  have h := coxKernelProjection μ B m v W iw iv mean ih
  have ma : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  have ba y : |a y| ≤ K := by
    simpa [a] using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => H x y)
      (.of_forall fun x => cap x y)
  apply (EconometricsGuide.Survival.iidPairRemainderBound P X mx ind μ law
    (fun z => H z.1 z.2-a z.2) (mh.sub (ma.comp measurable_snd)) (2*K) (by positivity)
    (fun z => (abs_sub _ _).trans (by linarith [cap z.1 z.2, ba z.2]))
    h.2.1 h.2.2 n hn).trans
  exact le_of_eq (by ring)

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology Classical
namespace EconometricsGuide.ScoreCLT

theorem coxFullPairRate {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (B m v : T → ℝ) (W : T → T → ℝ)
    (iw : ∀ x, Integrable (W x) μ) (iv : ∀ x, Integrable (fun y => W x y*v y) μ)
    (mean : ∀ x, (∫ y, W x y*v y ∂μ) = m x*(∫ y, W x y ∂μ))
    (K : ℝ) (hk : 0 ≤ K) (n : ℕ) (hn : 0 < n) :
    let H := fun x y => B x*(W x y*(v y-m x))
    let a := fun y => ∫ x, H x y ∂μ
    Measurable (Function.uncurry H) → (∀ x y, |H x y| ≤ K) →
    (∫ ω, ((∑ i : Fin n, ∑ j : Fin n, (H (X i ω) (X j ω)-a (X j ω)))/(n:ℝ)^2)^2 ∂P)
      ≤ 24*K^2/(n:ℝ)^2 := by
  intro H a mh bound
  have mproj : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  have ba y : |a y| ≤ K := by
    simpa [a] using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => H x y)
      (.of_forall fun x => bound x y)
  have cap x y : |H x y-a y| ≤ 2*K := (abs_sub _ _).trans (by linarith [bound x y,ba y])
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
  have moment : (∫ ω, (off ω)^2 ∂P) ≤ 8*K^2/(n:ℝ)^2 :=
    coxOffDiagonalProjectionRate P X mx ind μ law B m v W iw iv mean K hk n hn mh bound
  change (∫ ω, ((∑ i, ∑ j, k i j ω)/(n:ℝ)^2)^2 ∂P) ≤ _
  simp_rw [split]
  calc
    _ ≤ ∫ ω, 2*(off ω)^2 + 2*((2*K)/(n:ℝ))^2 ∂P := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        ((olp.integrable_sq.const_mul 2).add (integrable_const _))
      apply Filter.Eventually.of_forall
      intro ω
      have db := EconometricsGuide.Survival.pairDiagonalBound n hn (fun i => k i i ω) (2*K) (fun i => cap _ _)
      have ds : (diag ω)^2 ≤ ((2*K)/(n:ℝ))^2 := by
        simpa [diag] using pow_le_pow_left₀ (abs_nonneg _) db 2
      change (off ω + diag ω)^2 ≤ 2*(off ω)^2 + 2*((2*K)/(n:ℝ))^2
      nlinarith [sq_nonneg (off ω-diag ω)]
    _ ≤ _ := by
      rw [integral_add (f := fun ω => 2*(off ω)^2) (olp.integrable_sq.const_mul 2)
        (integrable_const _),integral_const_mul]
      simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      calc
        _ ≤ 2*(8*K^2/(n:ℝ)^2) + 2*((2*K)/(n:ℝ))^2 := by linarith
        _ = _ := by ring

theorem coxFullPairSmall {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (B m v : T → ℝ) (W : T → T → ℝ)
    (iw : ∀ x, Integrable (W x) μ) (iv : ∀ x, Integrable (fun y => W x y*v y) μ)
    (mean : ∀ x, (∫ y, W x y*v y ∂μ) = m x*(∫ y, W x y ∂μ))
    (K : ℝ) (hk : 0 ≤ K) :
    let H := fun x y => B x*(W x y*(v y-m x))
    let a := fun y => ∫ x, H x y ∂μ
    let pair := fun (n : ℕ) ω =>
      (∑ i : Fin n, ∑ j : Fin n, (H (X i ω) (X j ω)-a (X j ω)))/(n:ℝ)^2
    Measurable (Function.uncurry H) → (∀ x y, |H x y| ≤ K) →
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * pair n ω) atTop (fun _ => 0) := by
  intro H a pair mh bound
  have mproj : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  have ba y : |a y| ≤ K := by
    simpa [a] using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => H x y)
      (.of_forall fun x => bound x y)
  have cap x y : |H x y-a y| ≤ 2*K := (abs_sub _ _).trans (by linarith [bound x y,ba y])
  have lp (n : ℕ) : MemLp (pair n) 2 P := by
    have term (i j : Fin n) : MemLp (fun ω => H (X i ω) (X j ω)-a (X j ω)) 2 P :=
      MemLp.of_bound (((mh.comp ((mx _).prodMk (mx _))).sub (mproj.comp (mx _))).aestronglyMeasurable)
        _ (.of_forall fun ω => cap _ _)
    simpa [pair,div_eq_mul_inv,mul_comm] using
      (memLp_finsetSum univ fun i _ => memLp_finsetSum univ fun j _ => term i j).const_mul ((n:ℝ)^2)⁻¹
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε he
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _
    (tendsto_const_div_atTop_nhds_zero_nat (24*K^2/ε^2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  let Z := fun ω => Real.sqrt n * pair n ω
  have sets : {ω | ε ≤ dist (Z ω) 0} = {ω | ε^2 ≤ (Z ω)^2} := by
    ext ω
    simp only [mem_ofPred_eq,Real.dist_eq,sub_zero,sq_le_sq,abs_of_pos he]
  change P.real {ω | ε ≤ dist (Z ω) 0} ≤ _
  rw [sets]
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (Z ω)^2)
    (.of_forall fun _ => sq_nonneg _) (((lp n).const_mul (Real.sqrt n)).integrable_sq) (ε^2)
  have moment : (∫ ω, (pair n ω)^2 ∂P) ≤ 24*K^2/(n:ℝ)^2 :=
    coxFullPairRate P X mx ind μ law B m v W iw iv mean K hk n hn mh bound
  simp only [Z,mul_pow,Real.sq_sqrt nn.le,integral_const_mul] at mark
  apply (le_div_iff₀ nn).2
  apply (le_div_iff₀ (sq_pos_of_pos he)).2
  have h := mark.trans (mul_le_mul_of_nonneg_left moment nn.le)
  field_simp [nn.ne'] at h
  change _ ≤ 24*K^2
  simp only [Z,mul_pow,Real.sq_sqrt nn.le]
  nlinarith only [h]

/-- Exact decomposition of the average Cox score, with a failure indicator
(or scalar mark) for each exit and all subjects retained in each risk row. -/
theorem coxSampleScoreIdentity (n : ℕ) (hn : 0 < n)
    (D v m q proj : Fin n → ℝ) (W : Fin n → Fin n → ℝ) :
    let b := fun i => (∑ j, W i j)/(n:ℝ)
    let a := fun i => (∑ j, W i j*v j)/(n:ℝ)
    let H := fun i j => (D i/q i)*(W i j*(v j-m i))
    let rem := fun i => a i/b i-m i-(a i-m i*b i)/q i
    (∑ i, D i*(v i-a i/b i))/(n:ℝ) =
      (∑ i, (D i*(v i-m i)-proj i))/(n:ℝ) -
      (∑ i, ∑ j, (H i j-proj j))/(n:ℝ)^2 -
      (∑ i, D i*rem i)/(n:ℝ) := by
  intro b a H rem
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have row i : (∑ j, H i j)/(n:ℝ) = D i*((a i-m i*b i)/q i) := by
    simp only [H,a,b,← mul_sum,mul_sub,sum_sub_distrib,← sum_mul]
    ring
  have each i : D i*(v i-a i/b i) =
      D i*(v i-m i) - (∑ j, H i j)/(n:ℝ) - D i*rem i := by
    rw [row]
    dsimp only [rem]
    ring
  simp_rw [each]
  simp only [sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [nn]
  ring


/-- Gaussian limit of the linearized Cox score, including the centered pair
correction. The population event score z is centered at the parameter tested. -/
theorem coxLinearizedScoreGaussian {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (B m v z : T → ℝ) (W : T → T → ℝ)
    (iw : ∀ x, Integrable (W x) μ) (iv : ∀ x, Integrable (fun y => W x y*v y) μ)
    (mean : ∀ x, (∫ y, W x y*v y ∂μ) = m x*(∫ y, W x y ∂μ))
    (mz : Measurable z) (lz : MemLp z 2 μ) (center : (∫ x, z x ∂μ) = 0)
    (K : ℝ) (hk : 0 ≤ K) :
    let H := fun x y => B x*(W x y*(v y-m x))
    let a := fun y => ∫ x, H x y ∂μ
    let ψ := fun x => z x-a x
    let pair := fun (n : ℕ) ω =>
      (∑ i : Fin n, ∑ j : Fin n, (H (X i ω) (X j ω)-a (X j ω)))/(n:ℝ)^2
    Measurable (Function.uncurry H) → (∀ x y, |H x y| ≤ K) →
    TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt n)⁻¹*(∑ i ∈ range n, ψ (X i ω))-Real.sqrt n*pair n ω)
      atTop id (fun _ => P) (gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal) := by
  intro H a ψ pair mh cap
  have ma : Measurable a := mh.stronglyMeasurable.integral_prod_left.measurable
  have la : MemLp a 2 μ := by
    apply MemLp.of_bound ma.aestronglyMeasurable K
    exact .of_forall fun y => by
      simpa [a] using norm_integral_le_of_norm_le_const
        (μ := μ) (f := fun x => H x y) (.of_forall fun x => cap x y)
  have ih : Integrable (Function.uncurry H) (μ.prod μ) :=
    (integrable_const K).mono' mh.aestronglyMeasurable (.of_forall fun p => cap p.1 p.2)
  have ca := (coxKernelProjection μ B m v W iw iv mean ih).1
  have ms : Measurable ψ := mz.sub ma
  have lp : MemLp ψ 2 (P.map (X 0)) := law 0 ▸ lz.sub la
  have zero : (∫ ω, ψ (X 0 ω) ∂P) = 0 := by
    rw [← integral_map (mx 0).aemeasurable ms.aestronglyMeasurable,law 0]
    change (∫ x, z x-a x ∂μ) = 0
    rw [integral_sub (lz.integrable (by norm_num)) (la.integrable (by norm_num)),center,ca,sub_zero]
  let G := gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal
  have ident i : IdentDistrib (X i) (X 0) P P :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩
  have normal := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω => ψ (X i ω))
    (show HasLaw id G G from ⟨aemeasurable_id,Measure.map_id⟩)
    ((memLp_map_measure_iff ms.aestronglyMeasurable (mx 0).aemeasurable).1 lp)
    (ind.comp (fun _ => ψ) (fun _ => ms)) (fun i => (ident i).comp ms)
  simp only [zero,mul_zero,sub_zero] at normal
  have small := coxFullPairSmall P X mx ind μ law B m v W iw iv mean K hk mh cap
  have meas n : Measurable (pair n) := by
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i hi
    apply Finset.measurable_fun_sum
    intro j hj
    exact (mh.comp ((mx i).prodMk (mx j))).sub (ma.comp (mx j))
  have tr := normal.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1-p.2) (by fun_prop) small
    (fun n => ((meas n).const_mul _).aemeasurable)
  exact tr.congr (fun _ => .of_forall fun _ => rfl) (.of_forall fun _ => sub_zero _)

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Classical Topology
namespace EconometricsGuide.ScoreCLT
/-- Scalar fixed-horizon Cox score CLT at a centered population score. -/
theorem observedCoxScoreGaussian {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time w v m : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mv : Measurable v) (mm : Measurable m) (K L d c τ : ℝ)
    (hk : 0 < K) (hl : 0 < L) (hd : 0 < d) (hc : 0 < c)
    (bw : ∀ x, |w x| ≤ K) (bv : ∀ x, |v x| ≤ L) (bm : ∀ x, |m x| ≤ L)
    (lower : ∀ x, d ≤ w x)
    (floor : c < ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ x ∈ A, time x ≤ τ) :
    let W := fun x y => if time x ≤ time y then w y else 0
    let q := fun x => ∫ y, W x y ∂μ
    let D := A.indicator (fun _ => (1:ℝ))
    let z := fun x => D x*(v x-m x)
    let H := fun x y => (D x/q x)*(W x y*(v y-m x))
    let proj := fun y => ∫ x, H x y ∂μ
    let ψ := fun y => z y-proj y
    let b := fun n ω (i : Fin n) => (∑ j : Fin n, W (X i ω) (X j ω))/(n:ℝ)
    let a := fun n ω (i : Fin n) => (∑ j : Fin n, W (X i ω) (X j ω)*v (X j ω))/(n:ℝ)
    (∀ x, (∫ y, W x y*v y ∂μ) = m x*q x) → (∫ x, z x ∂μ) = 0 →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*
      ((∑ i : Fin n, D (X i ω)*(v (X i ω)-a n ω i/b n ω i))/(n:ℝ)))
      atTop id (fun _ => P) (gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal) := by
  intro W q D z H proj ψ b a mean center
  have mW : Measurable (Function.uncurry W) := (mw.comp measurable_snd).piecewise
    (measurableSet_le (mt.comp measurable_fst) (mt.comp measurable_snd)) measurable_const
  have cap x y : |W x y| ≤ K := by dsimp [W]; split_ifs <;> simp [bw,hk.le]
  have iw x : Integrable (W x) μ := (integrable_const K).mono'
    ((mW.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (.of_forall (cap x))
  have iv x : Integrable (fun y => W x y*v y) μ := (integrable_const (K*L)).mono'
    (((mW.comp (measurable_const.prodMk measurable_id)).mul mv).aestronglyMeasurable)
    (.of_forall fun y => by simpa [abs_mul] using mul_le_mul (cap x y) (bv y) (abs_nonneg _) hk.le)
  have mq : Measurable q := mW.stronglyMeasurable.integral_prod_right.measurable
  have md : Measurable D := measurable_const.indicator ma
  have mz : Measurable z := md.mul (mv.sub mm)
  have md1 x : |D x| ≤ 1 := by by_cases h : x ∈ A <;> simp [D,h]
  have diff x y : |v y-m x| ≤ 2*L := (abs_sub _ _).trans (by linarith [bv y,bm x])
  have lz : MemLp z 2 μ := MemLp.of_bound mz.aestronglyMeasurable (2*L)
    (.of_forall fun x => by simpa [z,abs_mul] using mul_le_mul (md1 x) (diff x x) (abs_nonneg _) zero_le_one)
  have mwInt : Integrable w μ := (integrable_const K).mono' mw.aestronglyMeasurable (.of_forall bw)
  have dc : 0 < d*c := mul_pos hd hc
  have bb x : |D x/q x| ≤ 1/(d*c) := by
    by_cases hx : x ∈ A
    · have low : d*c ≤ q x := coxPopulationRiskFloor μ time w mt mwInt τ c d hd.le lower floor.le _ (horizon x hx)
      simpa [D,hx,abs_div,abs_of_pos (dc.trans_le low)] using one_div_le_one_div_of_le dc low
    · simp [D,hx]
      positivity
  have mh : Measurable (Function.uncurry H) := ((md.div mq).comp measurable_fst).mul
    (mW.mul ((mv.comp measurable_snd).sub (mm.comp measurable_fst)))
  have bound x y : |H x y| ≤ (1/(d*c))*(K*(2*L)) := by
    simp only [H,abs_mul]
    exact mul_le_mul (bb x) (mul_le_mul (cap x y) (diff x y) (abs_nonneg _) hk.le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have lawL := coxLinearizedScoreGaussian P X mx ind μ law (fun x => D x/q x) m v z W
    iw iv mean mz lz center _ (by positivity) mh bound
  let r := fun n ω (i : Fin n) => a n ω i/b n ω i-m (X i ω)-
    (a n ω i-m (X i ω)*b n ω i)/q (X i ω)
  let err := fun (n : ℕ) ω => Real.sqrt n*((∑ i : Fin n, D (X i ω)*r n ω i)/(n:ℝ))
  let s := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
  have tail := sampledCoxRiskLinearization P X mx ind μ law time w v m mt mw mv mm K L d c τ
    hk hl hd hc bw bv bm lower floor s (fun _ _ _ hi => horizon _ (mem_filter.mp hi).2) mean
  have small : TendstoInMeasure P err atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε he
    have t := tail ε he
    change Tendsto (fun (n : ℕ) => P.real {ω | ε ≤ Real.sqrt n*|(∑ i ∈ s n ω, r n ω i)/(n:ℝ)|}) atTop (𝓝 0) at t
    simpa only [err,s,sum_filter,D,Set.indicator,ite_mul,one_mul,zero_mul,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] using t
  have me n : AEMeasurable (err n) P := by
    have row (i j : Fin n) : Measurable (fun ω => W (X i ω) (X j ω)) :=
      mW.comp ((mx i).prodMk (mx j))
    have mb (i : Fin n) : Measurable (fun ω => b n ω i) :=
      (Finset.measurable_fun_sum _ fun j _ => row i j).div_const _
    have ma' (i : Fin n) : Measurable (fun ω => a n ω i) :=
      (Finset.measurable_fun_sum _ fun j _ => (row i j).mul (mv.comp (mx j))).div_const _
    exact (((Finset.measurable_fun_sum _ fun (i : Fin n) _ => (md.comp (mx i)).mul
      ((((ma' i).div (mb i)).sub (mm.comp (mx i))).sub
      (((ma' i).sub ((mm.comp (mx i)).mul (mb i))).div (mq.comp (mx i))))).div_const _).const_mul _).aemeasurable
  have tr := lawL.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1-p.2) (by fun_prop) small me
  apply tr.congr _ (.of_forall fun _ => sub_zero _)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  by_cases hn : n = 0
  · subst n; simp [err]
  have np : 0 < n := Nat.pos_of_ne_zero hn
  have eqn := coxSampleScoreIdentity n np (fun i => D (X i ω)) (fun i => v (X i ω))
    (fun i => m (X i ω)) (fun i => q (X i ω)) (fun i => proj (X i ω)) (fun i j => W (X i ω) (X j ω))
  change _ = Real.sqrt n*((∑ i : Fin n, D (X i ω)*(v (X i ω)-a n ω i/b n ω i))/(n:ℝ))
  rw [eqn]
  have scale : Real.sqrt n/(n:ℝ) = (Real.sqrt n)⁻¹ := by
    have pos : (0:ℝ) < n := by exact_mod_cast np
    field_simp
    nlinarith [Real.sq_sqrt pos.le]
  let J := ∑ i : Fin n, ψ (X i ω)
  let V := (∑ i : Fin n, ∑ j : Fin n, (H (X i ω) (X j ω)-proj (X j ω)))/(n:ℝ)^2
  let R := (∑ i : Fin n, D (X i ω)*r n ω i)/(n:ℝ)
  change (Real.sqrt n)⁻¹*(∑ j ∈ range n, ψ (X j ω))-Real.sqrt n*V-Real.sqrt n*R =
    Real.sqrt n*(J/(n:ℝ)-V-R)
  rw [← Fin.sum_univ_eq_sum_range (fun j => ψ (X j ω)) n]
  change (Real.sqrt n)⁻¹*J-_ - _ = _
  rw [← scale]
  ring

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- A fitted scalar score root has sandwich variance when its negative
secant slope converges to positive information. Sample slopes may vanish. -/
theorem coxFittedCoefficientGaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (score : ℕ → Ω → ℝ → ℝ)
    (fit : ℕ → Ω → ℝ) (β J : ℝ) (hJ : 0 < J) (V : NNReal)
    (mf : ∀ n, AEMeasurable (fit n) P)
    (root : ∀ n, ∀ᵐ ω ∂P, score n ω (fit n ω) = 0)
    (law : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*score n ω β)
      atTop id (fun _ => P) (gaussianReal 0 V)) :
    let I := fun n ω => -dslope (score n ω) β (fit n ω)
    (∀ n, AEMeasurable (I n) P) → TendstoInMeasure P I atTop (fun _ => J) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β))
      atTop id (fun _ => P) (gaussianReal 0 (V / NNReal.mk (J^2) (sq_nonneg _))) := by
  intro I mi consistent
  have inv : TendstoInMeasure P (fun n ω => (I n ω)⁻¹) atTop (fun _ => J⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mi n).inv.aestronglyMeasurable)).2
    intro ns hns
    obtain ⟨seq,hs,h⟩ := (consistent.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨seq,hs,h.mono fun ω hw => hw.inv₀ hJ.ne'⟩
  let Q := fun (n : ℕ) ω => (Real.sqrt n*score n ω β)*(I n ω)⁻¹
  have quotient := law.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop) inv (fun n => (mi n).inv)
  let E := fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β)-Q n ω
  have me n : AEMeasurable (E n) P :=
    (((mf n).sub aemeasurable_const).const_mul _).sub (quotient.forall_aemeasurable n)
  have small : TendstoInMeasure P E atTop (fun _ => 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (me n).aestronglyMeasurable)).2
    intro ns hns
    obtain ⟨seq,hs,h⟩ := (consistent.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨seq,hs,?_⟩
    filter_upwards [h,ae_all_iff.2 root] with ω hw hr
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually_ne hJ.ne'] with k hi
    let n := ns (seq k)
    change I n ω ≠ 0 at hi
    change 0 = Real.sqrt n*(fit n ω-β)-(Real.sqrt n*score n ω β)*(I n ω)⁻¹
    have eqn : I n ω*(fit n ω-β) = score n ω β := by
      dsimp only [I]
      have hh := sub_smul_dslope (score n ω) β (fit n ω)
      rw [hr n,smul_eq_mul] at hh
      rw [neg_mul,mul_comm,hh]
      ring
    rw [← eqn]
    field_simp
    ring
  have tr := quotient.add_of_tendstoInMeasure_const small me
  have fitlaw := tr.congr (Y := fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β))
    (T := fun z : ℝ => z/J) (fun n => .of_forall fun ω => by
      change Q n ω+(Real.sqrt n*(fit n ω-β)-Q n ω) = _
      ring) (.of_forall fun z => by simp [div_eq_mul_inv])
  refine ⟨fitlaw.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [Measure.map_id,gaussianReal_map_div_const,zero_div] using fitlaw.tendsto

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Compare the secant information in the score equation to the information
at the true coefficient, including a fit exactly at the truth. -/
theorem coxSecantInformationBound (score info : ℝ → ℝ) (β b L : ℝ) (hl : 0 ≤ L)
    (der : ∀ t, HasDerivAt score (-info t) t)
    (lip : ∀ t, |info t-info β| ≤ L*|t-β|) :
    |-dslope score β b-info β| ≤ L*|b-β| := by
  have derivable : Differentiable ℝ score := fun t => (der t).differentiableAt
  have between x y (h : x < y) : ∃ t ∈ Set.Ioo x y, -slope score x y = info t := by
    obtain ⟨t,ht,eqn⟩ := exists_deriv_eq_slope' score h derivable.continuous.continuousOn
      derivable.differentiableOn
    exact ⟨t,ht,by rw [← eqn,(der t).deriv,neg_neg]⟩
  rcases lt_trichotomy β b with lt|eq|gt
  · obtain ⟨t,ht,h⟩ := between _ _ lt
    rw [dslope_of_ne _ lt.ne',h]
    apply (lip t).trans
    apply mul_le_mul_of_nonneg_left _ hl
    rw [abs_of_pos (sub_pos.2 ht.1),abs_of_pos (sub_pos.2 lt)]
    linarith [ht.2]
  · subst b
    simp [dslope_same,(der β).deriv]
  · obtain ⟨t,ht,h⟩ := between _ _ gt
    rw [dslope_of_ne _ gt.ne,slope_comm score β b,h]
    apply (lip t).trans
    apply mul_le_mul_of_nonneg_left _ hl
    rw [abs_of_neg (sub_neg.2 ht.2),abs_of_neg (sub_neg.2 gt)]
    linarith [ht.1]

/-- Consistency of the fitted coefficient transfers convergence of the
information at truth to convergence of the random secant information. -/
theorem coxSecantInformationConsistent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (score info : ℕ → Ω → ℝ → ℝ)
    (fit : ℕ → Ω → ℝ) (β J L : ℝ) (hl : 0 ≤ L)
    (der : ∀ n ω t, HasDerivAt (score n ω) (-info n ω t) t)
    (lip : ∀ n ω t, |info n ω t-info n ω β| ≤ L*|t-β|)
    (consistent : TendstoInMeasure P fit atTop (fun _ => β))
    (atTruth : TendstoInMeasure P (fun n ω => info n ω β) atTop (fun _ => J))
    (ms : ∀ n, AEMeasurable (fun ω => -dslope (score n ω) β (fit n ω)) P) :
    TendstoInMeasure P (fun n ω => -dslope (score n ω) β (fit n ω)) atTop (fun _ => J) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (ms n).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨s,hs,hf⟩ := (consistent.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨r,hr,ht⟩ := ((atTruth.comp hns.tendsto_atTop).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s ∘ r,hs.comp hr,?_⟩
  filter_upwards [hf,ht] with ω f h
  have fc := f.comp hr.tendsto_atTop
  let k := ns ∘ s ∘ r
  change Tendsto (fun j => fit (k j) ω) atTop (𝓝 β) at fc
  change Tendsto (fun j => info (k j) ω β) atTop (𝓝 J) at h
  have lim := ((fc.sub_const β).abs).const_mul L
  simp only [sub_self,abs_zero,mul_zero] at lim
  have err : Tendsto (fun j => -dslope (score (k j) ω) β (fit (k j) ω)-info (k j) ω β) atTop (𝓝 0) := squeeze_zero_norm (fun j => coxSecantInformationBound (score (k j) ω)
    (info (k j) ω) β (fit (k j) ω) L hl (der _ _) (lip _ _)) lim
  change Tendsto (fun j => -dslope (score (k j) ω) β (fit (k j) ω)) atTop (𝓝 J)
  simpa only [sub_add_cancel,zero_add] using err.add h

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace EconometricsGuide.ScoreCLT

/-- Pointwise convergence at the two endpoints of each neighborhood of a
strictly identified root suffices for consistency of a decreasing score root. -/
theorem coxScoreRootConsistent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (score : ℕ → Ω → ℝ → ℝ) (u : ℝ → ℝ)
    (fit : ℕ → Ω → ℝ) (β : ℝ)
    (root : ∀ n, ∀ᵐ ω ∂P, score n ω (fit n ω) = 0 ∧ Antitone (score n ω))
    (pointwise : ∀ t, TendstoInMeasure P (fun n ω => score n ω t) atTop (fun _ => u t))
    (identified : ∀ ε > 0, 0 < u (β-ε) ∧ u (β+ε) < 0) :
    TendstoInMeasure P fit atTop (fun _ => β) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε he
  let l := β-ε
  let r := β+ε
  obtain ⟨hl,hr⟩ := identified ε he
  have left := (tendstoInMeasure_iff_measureReal_dist.1 (pointwise l)) (u l) hl
  have right := (tendstoInMeasure_iff_measureReal_dist.1 (pointwise r)) (-u r) (neg_pos.2 hr)
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (by simpa using left.add right)
  apply Filter.Eventually.of_forall
  intro n
  let L := {ω | u l ≤ dist (score n ω l) (u l)}
  let R := {ω | -u r ≤ dist (score n ω r) (u r)}
  apply le_trans _ (measureReal_union_le (μ := P) L R)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [root n] with ω h
  intro bad
  change ε ≤ |fit n ω-β| at bad
  rcases le_or_gt (fit n ω) l with low|low
  · left
    have z := h.2 low
    rw [h.1] at z
    change u l ≤ |score n ω l-u l|
    linarith [neg_le_abs (score n ω l-u l)]
  · right
    have high : r ≤ fit n ω := by
      dsimp [r,l] at *
      rcases le_abs.mp bad with h|h <;> linarith
    have z := h.2 high
    rw [h.1] at z
    change -u r ≤ |score n ω r-u r|
    linarith [le_abs_self (score n ω r-u r)]

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical
namespace EconometricsGuide.ScoreCLT

/-- Joint consistency and scalar sandwich limit for an identified Cox score
root. At coincidence the secant equals the information at truth. -/
theorem identifiedCoxRootGaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (score info : ℕ → Ω → ℝ → ℝ)
    (u : ℝ → ℝ) (fit : ℕ → Ω → ℝ) (β J L : ℝ) (hJ : 0 < J) (hl : 0 ≤ L)
    (V : NNReal) (mf : ∀ n, Measurable (fit n))
    (mi : ∀ n, AEMeasurable (fun ω => info n ω β) P)
    (root : ∀ n, ∀ᵐ ω ∂P, score n ω (fit n ω) = 0 ∧ Antitone (score n ω))
    (pointwise : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => score n ω t) atTop (𝓝 (u t)))
    (mscore : ∀ n t, AEMeasurable (fun ω => score n ω t) P)
    (identified : ∀ ε > 0, 0 < u (β-ε) ∧ u (β+ε) < 0)
    (der : ∀ n ω t, HasDerivAt (score n ω) (-info n ω t) t)
    (lip : ∀ n ω t, |info n ω t-info n ω β| ≤ L*|t-β|)
    (information : ∀ᵐ ω ∂P, Tendsto (fun n => info n ω β) atTop (𝓝 J))
    (law : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*score n ω β)
      atTop id (fun _ => P) (gaussianReal 0 V)) :
    TendstoInMeasure P fit atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β))
      atTop id (fun _ => P) (gaussianReal 0 (V / NNReal.mk (J^2) (sq_nonneg _))) := by
  have consistent := coxScoreRootConsistent P score u fit β root (fun t =>
    tendstoInMeasure_of_tendsto_ae (fun n => (mscore n t).aestronglyMeasurable) (pointwise t)) identified
  refine ⟨consistent,?_⟩
  have msec n : AEMeasurable (fun ω => -dslope (score n ω) β (fit n ω)) P := by
    let S := {ω | fit n ω = β}
    have hs : MeasurableSet S := measurableSet_eq_fun (mf n) measurable_const
    have h := ((mi n).indicator hs).add
      (((mscore n β).div ((mf n).aemeasurable.sub (aemeasurable_const (b := β)))).indicator hs.compl)
    apply h.congr
    filter_upwards [root n] with ω hr
    by_cases eqn : fit n ω = β
    · simp [S,Set.indicator,eqn,dslope_same,(der n ω β).deriv]
    · simp [S,Set.indicator,eqn,dslope_of_ne _ eqn,slope_def_field,hr.1,neg_div]
  apply coxFittedCoefficientGaussian P score fit β J hJ V (fun n => (mf n).aemeasurable)
    (fun n => (root n).mono fun ω h => h.1) law msec
  exact coxSecantInformationConsistent P score info fit β J L hl der lip consistent
    (tendstoInMeasure_of_tendsto_ae (fun n => (mi n).aestronglyMeasurable) information) msec

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Local positive information and a small score at truth trap every
root of the decreasing score without identification tests at remote coefficients. -/
theorem coxRootInNeighborhood (score info : ℝ → ℝ) (β b δ J L : ℝ)
    (hδ : 0 < δ) (hl : 0 ≤ L) (locality : L*δ ≤ J/2)
    (der : ∀ t, HasDerivAt score (-info t) t)
    (lip : ∀ t, |info t-info β| ≤ L*|t-β|)
    (curvature : J ≤ info β) (small : |score β| < δ*(J/2))
    (mono : Antitone score) (root : score b = 0) :
    |b-β| < δ := by
  have edge t (ht : |t-β| = δ) : J/2 ≤ -dslope score β t := by
    have h := coxSecantInformationBound score info β t L hl der lip
    rw [ht] at h
    linarith [(abs_le.mp h).1]
  have right := edge (β+δ) (by simp [abs_of_pos hδ])
  have left := edge (β-δ) (by simp [abs_of_pos hδ])
  have slope t := sub_smul_dslope score β t
  have hr := slope (β+δ)
  have hl' := slope (β-δ)
  simp only [smul_eq_mul,add_sub_cancel_left,sub_sub_cancel_left] at hr hl'
  rw [abs_lt] at small ⊢
  constructor
  · by_contra! h
    have hb := mono (show b ≤ β-δ by linarith)
    rw [root] at hb
    nlinarith [mul_le_mul_of_nonneg_left left hδ.le]
  · by_contra! h
    have hb := mono (show β+δ ≤ b by linarith)
    rw [root] at hb
    nlinarith [mul_le_mul_of_nonneg_left right hδ.le]

/-- Consistency from score and information convergence at truth alone. -/
theorem coxLocalRootConsistent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (score info : ℕ → Ω → ℝ → ℝ) (fit : ℕ → Ω → ℝ)
    (β J L : ℝ) (hJ : 0 < J) (hL : 0 ≤ L)
    (der : ∀ n ω t, HasDerivAt (score n ω) (-info n ω t) t)
    (lip : ∀ n ω t, |info n ω t-info n ω β| ≤ L*|t-β|)
    (root : ∀ n, ∀ᵐ ω ∂P, score n ω (fit n ω) = 0 ∧ Antitone (score n ω))
    (small : TendstoInMeasure P (fun n ω => score n ω β) atTop (fun _ => 0))
    (information : TendstoInMeasure P (fun n ω => info n ω β) atTop (fun _ => J)) :
    TendstoInMeasure P fit atTop (fun _ => β) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at small information ⊢
  intro ε he
  let δ := min ε ((J/4)/(L+1))
  have hd : 0 < δ := lt_min he (by positivity)
  have loc : L*δ ≤ J/2/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < L+1)).1
      (show δ ≤ (J/4)/(L+1) from min_le_right _ _)
    nlinarith
  have lim := (small (δ*(J/2/2)) (by positivity)).add (information (J/2) (by positivity))
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (by simpa using lim)
  apply Filter.Eventually.of_forall
  intro n
  apply le_trans _ (measureReal_union_le (μ := P) _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [root n] with ω hw
  intro bad
  by_contra outside
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le,Real.dist_eq] at outside
  have close := coxRootInNeighborhood (score n ω) (info n ω) β (fit n ω) δ (J/2) L hd hL loc
    (der _ _) (lip _ _) (by linarith [(abs_lt.mp outside.2).1]) outside.1 hw.2 hw.1
  exact (not_lt_of_ge (show ε ≤ |fit n ω-β| from bad)) (close.trans_le (min_le_left _ _))
end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Finset Real EconometricsGuide.Survival
open scoped Topology Classical
namespace EconometricsGuide.ScoreCLT
/-- Inference for a root of the actual finite-risk-set score, given its
pointwise sampling laws. The derivatives and monotonicity are proved here. -/
theorem finiteRiskSetCoxFit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (events : (n : ℕ) → Ω → Finset (Fin n))
    (risk : (n : ℕ) → Ω → Fin n → Finset (Fin n))
    (η x : (n : ℕ) → Ω → Fin n → ℝ) (fit : ℕ → Ω → ℝ) (β J K : ℝ)
    (hJ : 0 < J) (hk : 0 ≤ K) (V : NNReal) (mf : ∀ n, Measurable (fit n))
    (bound : ∀ n ω j, |x n ω j| ≤ K)
    (member : ∀ n ω i, i ∈ events n ω → i ∈ risk n ω i) :
    let m := fun n ω i (k : ℕ) t =>
      (∑ j ∈ risk n ω i, Real.exp (η n ω j+t*x n ω j)*(x n ω j)^k)/
      (∑ j ∈ risk n ω i, Real.exp (η n ω j+t*x n ω j))
    let U := fun n ω t => (∑ i ∈ events n ω, (x n ω i-m n ω i 1 t))/(n:ℝ)
    let I := fun n ω t => (∑ i ∈ events n ω, (m n ω i 2 t-(m n ω i 1 t)^2))/(n:ℝ)
    (∀ n, ∀ᵐ ω ∂P, U n ω (fit n ω) = 0) →
    (∀ n, AEMeasurable (fun ω => I n ω β) P) →
    (∀ n, AEMeasurable (fun ω => U n ω β) P) →
    TendstoInMeasure P (fun n ω => U n ω β) atTop (fun _ => 0) →
    TendstoInMeasure P (fun n ω => I n ω β) atTop (fun _ => J) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*U n ω β) atTop id (fun _ => P) (gaussianReal 0 V) →
    TendstoInMeasure P fit atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β))
      atTop id (fun _ => P) (gaussianReal 0 (V / NNReal.mk (J^2) (sq_nonneg _))) := by
  intro m U I root mi mu small information law
  have der n ω t : HasDerivAt (U n ω) (-I n ω t) t := by
    simpa only [U,I,m,pow_one] using coxSampleScoreDerivative n (events n ω) (risk n ω)
      (η n ω) (x n ω) (member n ω) t
  have lip n ω t : |I n ω t-I n ω β| ≤ 6*K^3*|t-β| := by
    by_cases hn : n = 0
    · subst n; simp [I]; positivity
    exact coxSampleInformationChange n (Nat.pos_of_ne_zero hn) (events n ω) (risk n ω)
      (η n ω) (x n ω) (member n ω) K hk (bound n ω) β t
  have mono n ω : Antitone (U n ω) := by
    simpa only [U,m,pow_one] using coxSampleScoreAntitone n (events n ω) (risk n ω)
      (η n ω) (x n ω) (member n ω)
  have cons := coxLocalRootConsistent P U I fit β J _ hJ (by positivity) der lip
    (fun n => (root n).mono fun ω h => ⟨h,mono n ω⟩) small information
  refine ⟨cons,?_⟩
  have ms n : AEMeasurable (fun ω => -dslope (U n ω) β (fit n ω)) P := by
    let S := {ω | fit n ω = β}
    have hs : MeasurableSet S := measurableSet_eq_fun (mf n) measurable_const
    apply (((mi n).indicator hs).add (((mu n).div
      ((mf n).aemeasurable.sub (aemeasurable_const (b := β)))).indicator hs.compl)).congr
    filter_upwards [root n] with ω hr
    by_cases h : fit n ω = β
    · simp [S,Set.indicator,h,dslope_same,(der n ω β).deriv]
    · simp [S,Set.indicator,h,dslope_of_ne _ h,slope_def_field,hr,neg_div]
  exact coxFittedCoefficientGaussian P U fit β J hJ V (fun n => (mf n).aemeasurable)
    root law ms (coxSecantInformationConsistent P U I fit β J _ (by positivity) der lip cons information ms)
end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Classical
namespace EconometricsGuide.ScoreCLT
/-- The ratio of normalized risk sums equals the weighted raw moment in
the risk set, including every subject whose exit equals the failure date. -/
theorem observedCoxRiskMoment (n : ℕ) (t w v : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    let risk := univ.filter (fun j => t i ≤ t j)
    let W := fun j => if t i ≤ t j then w j else 0
    ((∑ j, W j*(v j)^k)/(n:ℝ))/((∑ j, W j)/(n:ℝ)) =
      (∑ j ∈ risk, w j*(v j)^k)/(∑ j ∈ risk, w j) := by
  intro risk W
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  simp only [risk,W,sum_filter,ite_mul,zero_mul]
  field_simp [hn]

/-- Gaussian limit of the score written with the observed event and risk sets. -/
theorem observedRiskSetScoreGaussian {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time w v m : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mv : Measurable v) (mm : Measurable m) (K L d c τ : ℝ)
    (hk : 0 < K) (hl : 0 < L) (hd : 0 < d) (hc : 0 < c)
    (bw : ∀ x, |w x| ≤ K) (bv : ∀ x, |v x| ≤ L) (bm : ∀ x, |m x| ≤ L)
    (lower : ∀ x, d ≤ w x)
    (floor : c < ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ x ∈ A, time x ≤ τ) :
    let W := fun x y => if time x ≤ time y then w y else 0
    let q := fun x => ∫ y, W x y ∂μ
    let D := A.indicator (fun _ => (1:ℝ))
    let z := fun x => D x*(v x-m x)
    let H := fun x y => (D x/q x)*(W x y*(v y-m x))
    let proj := fun y => ∫ x, H x y ∂μ
    let ψ := fun y => z y-proj y
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let M := fun n ω i => (∑ j ∈ risk n ω i, w (X j ω)*v (X j ω))/(∑ j ∈ risk n ω i, w (X j ω))
    (∀ x, (∫ y, W x y*v y ∂μ) = m x*q x) → (∫ x, z x ∂μ) = 0 →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*
      ((∑ i ∈ events n ω, (v (X i ω)-M n ω i))/(n:ℝ)))
      atTop id (fun _ => P) (gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal) := by
  intro W q D z H proj ψ risk events M mean center
  have clt := observedCoxScoreGaussian P X mx ind μ law time w v m mt mw mv mm K L d c τ
    hk hl hd hc bw bv bm lower floor A ma horizon mean center
  apply clt.congr _ (.of_forall fun _ => rfl)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  have row (i : Fin n) := observedCoxRiskMoment n (fun j => time (X j ω))
    (fun j => w (X j ω)) (fun j => v (X j ω)) i 1
  simp only [pow_one] at row
  simp only [events,sum_filter]
  congr 2
  apply sum_congr rfl
  intro i hi
  by_cases h : X (i:Fin n) ω ∈ A
  · simp only [indicator_of_mem h,one_mul,ite_eq_left h]
    rw [row i]
  · simp [h]

end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Finset Set EconometricsGuide.Survival
open scoped Topology Classical
namespace EconometricsGuide.ScoreCLT
/-- Subject-level information law for the exact risk sets used in the fit. -/
theorem observedRiskSetInformationLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w v : T → ℝ) (mt : Measurable time) (mw : Measurable w) (mv : Measurable v)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let W := fun (k : ℕ) z => w z*(v z)^k
    let Y := fun k t z => if t ≤ time z then W k z else 0
    let p := fun k t => ∫ ω, Y k t (X 0 ω) ∂P
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let M := fun n ω i (k : ℕ) => (∑ j ∈ risk n ω i, w (X j ω)*(v (X j ω))^k)/
      (∑ j ∈ risk n ω i, w (X j ω))
    let V := fun t => p 2 t/p 0 t-(p 1 t/p 0 t)^2
    (∀ k ≤ 2, Integrable (fun ω => W k (X 0 ω)) P) →
    (∀ t ∈ S, 2*c ≤ p 0 t) → (∀ t ∈ S, |p 1 t/p 0 t| ≤ K ∧ |p 2 t/p 0 t| ≤ K^2) →
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => (∑ i ∈ events n ω, (M n ω i 2-(M n ω i 1)^2))/(n:ℝ))
      atTop (𝓝 (∫ ω, A.indicator (fun z => V (time z)) (X 0 ω) ∂P)) := by
  intro W Y p risk events M V iw floor bound
  have law := sampledCoxInformationLimit P X ind ident time w v mt mw mv S compact c K hc hk A ma horizon atom iw floor bound
  filter_upwards [law] with ω lim
  apply lim.congr
  intro n
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [events,sum_filter]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases h : X (i : Fin n) ω ∈ A
  · simp only [indicator_of_mem h,ite_eq_left h]
    have row (k : ℕ) := observedCoxRiskMoment n (fun j => time (X j ω)) (fun j => w (X j ω))
      (fun j => v (X j ω)) i k
    simp only [← Fin.sum_univ_eq_sum_range,pow_zero,mul_one]
    simp only [ite_mul,zero_mul] at row
    rw [row 2,row 1]
  · simp [h]
end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter Finset Set EconometricsGuide.Survival
open scoped Topology Classical
namespace EconometricsGuide.ScoreCLT
/-- Strong law for the normalized score over the finite risk sets. -/
theorem observedRiskSetScoreLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w v : T → ℝ) (mt : Measurable time) (mw : Measurable w) (mv : Measurable v)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (vb : ∀ z ∈ A, |v z| ≤ K)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let W := fun (k : ℕ) z => w z*(v z)^k
    let Y := fun k t z => if t ≤ time z then W k z else 0
    let p := fun k t => ∫ ω, Y k t (X 0 ω) ∂P
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let M := fun n ω i (k : ℕ) => (∑ j ∈ risk n ω i, w (X j ω)*(v (X j ω))^k)/
      (∑ j ∈ risk n ω i, w (X j ω))
    let V := fun t => p 1 t/p 0 t
    (∀ k ≤ 1, Integrable (fun ω => W k (X 0 ω)) P) →
    (∀ t ∈ S, 2*c ≤ p 0 t) → (∀ t ∈ S, |p 1 t/p 0 t| ≤ K) →
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => (∑ i ∈ events n ω, (v (X i ω)-M n ω i 1))/(n:ℝ))
      atTop (𝓝 (∫ ω, A.indicator (fun z => v z-V (time z)) (X 0 ω) ∂P)) := by
  intro W Y p risk events M V iw floor bound
  have law := sampledCoxScoreLimit P X ind ident time w v mt mw mv S compact c K hc hk A ma horizon vb atom iw floor bound
  filter_upwards [law] with ω lim
  apply lim.congr
  intro n
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [events,sum_filter]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases h : X (i : Fin n) ω ∈ A
  · simp only [indicator_of_mem h,ite_eq_left h]
    have row (k : ℕ) := observedCoxRiskMoment n (fun j => time (X j ω)) (fun j => w (X j ω))
      (fun j => v (X j ω)) i k
    simp only [← Fin.sum_univ_eq_sum_range,pow_zero,mul_one]
    simp only [ite_mul,zero_mul] at row
    rw [row 1]
  · simp [h]
/-- Subject-level scalar Cox coefficient limit, with a fixed log-risk offset,
a measurable score root and positive population information. -/
theorem sampledCoxCoefficientGaussian {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time η v : T → ℝ) (mt : Measurable time) (mη : Measurable η) (mv : Measurable v)
    (β τ c d K L : ℝ) (hc : 0 < c) (hd : 0 < d) (hk : 0 < K) (hl : 0 < L)
    (S : Set ℝ) (compact : IsCompact S) (A : Set T) (ma : MeasurableSet A)
    (horizon : ∀ z ∈ A, time z ∈ S ∧ time z ≤ τ)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t)
    (floor : c < ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ)
    (bv : ∀ z, |v z| ≤ L) (fit : ℕ → Ω → ℝ) (mf : ∀ n, Measurable (fit n)) :
    let w := fun z => Real.exp (η z+β*v z)
    let W := fun x y => if time x ≤ time y then w y else 0
    let p := fun (k : ℕ) t => ∫ ω, (if t ≤ time (X 0 ω) then w (X 0 ω)*(v (X 0 ω))^k else 0) ∂P
    let m := fun x => p 1 (time x)/p 0 (time x)
    let q := fun x => ∫ y, W x y ∂μ
    let D := A.indicator (fun _ => (1:ℝ))
    let z := fun x => D x*(v x-m x)
    let ψ := fun y => z y-∫ x, (D x/q x)*(W x y*(v y-m x)) ∂μ
    let J := ∫ ω, A.indicator (fun x => p 2 (time x)/p 0 (time x)-(m x)^2) (X 0 ω) ∂P
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let M := fun n ω i (k : ℕ) t => (∑ j ∈ risk n ω i, Real.exp (η (X j ω)+t*v (X j ω))*(v (X j ω))^k)/
      (∑ j ∈ risk n ω i, Real.exp (η (X j ω)+t*v (X j ω)))
    let U := fun n ω t => (∑ i ∈ events n ω, (v (X i ω)-M n ω i 1 t))/(n:ℝ)
    (∀ x, |w x| ≤ K) → (∀ x, d ≤ w x) → (∀ t ∈ S, 2*c ≤ p 0 t) →
    (∀ x, |m x| ≤ L) → (∀ t ∈ S, |p 1 t/p 0 t| ≤ L ∧ |p 2 t/p 0 t| ≤ L^2) →
    (∀ x, (∫ y, W x y*v y ∂μ) = m x*q x) → (∫ x, z x ∂μ) = 0 → 0 < J →
    (∀ n, ∀ᵐ ω ∂P, U n ω (fit n ω) = 0) →
    TendstoInMeasure P fit atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β)) atTop id (fun _ => P)
      (gaussianReal 0 ((Var[ψ ∘ X 0;P]).toNNReal / NNReal.mk (J^2) (sq_nonneg _))) := by
  intro w W p m q D z ψ J risk events M U bw lower riskFloor bm ratios mean center hJ root
  have mw : Measurable w := (mη.add (mv.const_mul β)).exp
  have iw k : Integrable (fun ω => w (X 0 ω)*(v (X 0 ω))^k) P := by
    apply (integrable_const (μ := P) (K*L^k)).mono' (((mw.mul (mv.pow_const k)).comp (mx 0)).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro ω
    change |w (X 0 ω)*(v (X 0 ω))^k| ≤ K*L^k
    simpa only [Real.norm_eq_abs,abs_mul,abs_pow] using
      mul_le_mul (bw _) (pow_le_pow_left₀ (abs_nonneg _) (bv _) k) (pow_nonneg (abs_nonneg _) _) hk.le
  have mp k : Measurable (p k) := (riskTailContinuous P (fun ω => time (X 0 ω)) _
    ((mt.comp (mx 0)).aemeasurable) (iw k) atom).measurable
  have mm : Measurable m := ((mp 1).comp mt).div ((mp 0).comp mt)
  have ident i : IdentDistrib (X i) (X 0) P P :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩
  have i2 i j (h : i ≠ j) := ind.indepFun h
  have mo n (i : Fin n) k : Measurable (fun ω => M n ω i k β) := by
    simp only [M,risk,sum_filter]
    apply Measurable.div
    · exact Finset.measurable_fun_sum univ fun (j : Fin n) _ => (((mw.mul (mv.pow_const k)).comp (mx j)).piecewise
        (measurableSet_le (mt.comp (mx i)) (mt.comp (mx j))) measurable_const)
    · exact Finset.measurable_fun_sum univ fun (j : Fin n) _ => ((mw.comp (mx j)).piecewise (measurableSet_le (mt.comp (mx i)) (mt.comp (mx j))) measurable_const)
  have measSum n (f : Fin n → Ω → ℝ) (h : ∀ i, Measurable (f i)) :
      Measurable (fun ω => (∑ i ∈ events n ω, f i ω)/(n:ℝ)) := by
    simp only [events,sum_filter]
    exact (Finset.measurable_fun_sum _ fun i _ => (h i).piecewise (ma.preimage (mx i)) measurable_const).div_const _
  have mu n := measSum n _ (fun i => (mv.comp (mx i)).sub (mo n i 1))
  have mi n := measSum n _ (fun i => (mo n i 2).sub ((mo n i 1).pow_const 2))
  apply finiteRiskSetCoxFit P events risk (fun n ω (i : Fin n) => η (X i ω))
    (fun n ω (i : Fin n) => v (X i ω)) fit β J L hJ hl.le _ mf (fun _ _ _ => bv _)
    (fun _ _ _ _ => mem_filter.mpr ⟨mem_univ _,le_rfl⟩) root
    (fun n => (mi n).aemeasurable) (fun n => (mu n).aemeasurable)
  · apply tendstoInMeasure_of_tendsto_ae (fun n => (mu n).aestronglyMeasurable)
    have lim := observedRiskSetScoreLimit P X i2 ident time w v mt mw mv S compact c L hc hl.le
      A ma (fun x hx => (horizon x hx).1) (fun x _ => bv x) atom (fun k _ => iw k)
      riskFloor (fun t ht => (ratios t ht).1)
    have mz : Measurable z := (measurable_const.indicator ma).mul (mv.sub mm)
    have zero : (∫ ω, z (X 0 ω) ∂P) = 0 := by
      rw [← integral_map (mx 0).aemeasurable mz.aestronglyMeasurable,law 0,center]
    have event z' : A.indicator (fun x => v x-m x) z' = z z' := by by_cases h : z' ∈ A <;> simp [z,D,h]
    change ∀ᵐ ω ∂P, Tendsto (fun n => U n ω β) atTop (𝓝 (∫ ω, A.indicator (fun x => v x-m x) (X 0 ω) ∂P)) at lim
    change ∀ᵐ ω ∂P, Tendsto (fun n => U n ω β) atTop (𝓝 0)
    simpa only [event,zero] using lim
  · apply tendstoInMeasure_of_tendsto_ae (fun n => (mi n).aestronglyMeasurable)
    exact observedRiskSetInformationLimit P X i2 ident time w v mt mw mv S compact c L hc hl.le A ma
      (fun x hx => (horizon x hx).1) atom (fun k _ => iw k) riskFloor ratios
  · have clt := observedRiskSetScoreGaussian P X mx ind μ law time w v m mt mw mv mm K L d c τ
      hk hl hd hc bw bv bm lower floor A ma (fun x hx => (horizon x hx).2) mean center
    simpa only [pow_one] using clt
end EconometricsGuide.ScoreCLT

open MeasureTheory ProbabilityTheory Filter
namespace EconometricsGuide.ScoreCLT

/-- Equation 19 reports a one-unit hazard ratio. Transfer the fitted
log-hazard coefficient limit to that scale. -/
theorem coxHazardRatioGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (fit : ℕ → Ω → ℝ) (β : ℝ) (V : NNReal)
    (law : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(fit n ω-β))
      atTop id (fun _ => P) (gaussianReal 0 V)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(Real.exp (fit n ω)-Real.exp β))
      atTop id (fun _ => P) (gaussianReal 0 (NNReal.mk (Real.exp β^2) (sq_nonneg _)*V)) := by
  have sym := law.continuous_comp (g := fun x : ℝ => -x) continuous_neg
  have tr := sym.congr (Y := fun (n : ℕ) ω => Real.sqrt n*(-fit n ω-(-β)))
    (T := fun z : ℝ => -z) (fun n => .of_forall fun ω => by dsimp; ring)
    (.of_forall fun _ => rfl)
  have negLaw : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(-fit n ω-(-β)))
      atTop id (fun _ => P) (gaussianReal 0 V) := by
    refine ⟨tr.forall_aemeasurable,aemeasurable_id,?_⟩
    simpa [gaussianReal_map_neg] using tr.tendsto
  simpa only [neg_neg] using exponentialSurvivalOfRootNLimit P (fun n ω => -fit n ω) (-β) V negLaw

open Set
open scoped Topology
/-- Coverage of the exponentiated log-coefficient Wald interval when the
sample-size-scaled variance estimate consistently estimates the limit variance. -/
theorem coxHazardRatioInterval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (est V : ℕ → Ω → ℝ) (θ c : ℝ)
    (hc : 0 ≤ c) (v : NNReal) (hv : 0 < v)
    (law : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*(est n ω-θ)) atTop id
      (fun _ => P) (gaussianReal 0 v))
    (cv : TendstoInMeasure P V atTop (fun _ => (v:ℝ))) (mv : ∀ n, AEMeasurable (V n) P)
    (pos : ∀ n > 0, ∀ᵐ ω ∂P, 0 < V n ω) :
    Tendsto (fun (n : ℕ) => P {ω | Real.exp θ ∈ Icc
      (Real.exp (est n ω-c*Real.sqrt (V n ω)/Real.sqrt n))
      (Real.exp (est n ω+c*Real.sqrt (V n ω)/Real.sqrt n))})
      atTop (𝓝 ((gaussianReal 0 1) (Icc (-c) c))) := by
  have pivot := EconometricsGuide.Wald.studentizedContrast P _ V v hv law cv mv
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hf : (gaussianReal 0 1) (frontier (Icc (-c) c)) = 0 := by
    rw [frontier_Icc (by linarith : -c ≤ c)]
    exact ((Set.finite_singleton c).insert (-c)).measure_zero _
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' pivot.tendsto
    (E := Icc (-c) c) (by change ((gaussianReal 0 1).map id) _ = 0; rwa [Measure.map_id])
  simp only [Measure.map_id] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ((P.map _) (Icc (-c) c)) = _
  rw [Measure.map_apply_of_aemeasurable (pivot.forall_aemeasurable n) measurableSet_Icc]
  apply measure_congr
  filter_upwards [pos n hn] with ω h
  have hn' : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs := Real.sqrt_pos.mpr h
  simp only [Set.mem_ofPred_eq,Set.mem_Icc,Real.exp_le_exp] at *
  change (-c ≤ Real.sqrt n*(est n ω-θ)/Real.sqrt (V n ω) ∧ _ ≤ c) ↔ (_ ≤ θ ∧ θ ≤ _)
  rw [le_div_iff₀ hs,div_le_iff₀ hs]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> field_simp [hn'.ne'] at * <;> nlinarith

end EconometricsGuide.ScoreCLT
open Matrix MeasureTheory ProbabilityTheory Finset Filter EconometricsGuide.FeasibleGLS
open scoped Topology Matrix Matrix.Norms.Elementwise RealInnerProductSpace
namespace EconometricsGuide.ScoreCLT
/-- IID overidentified IV score representation under population rank and
jointly square-integrable centered instrument-error scores. -/
theorem iidTwoStageSampleScore {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P)
    (ident : ∀ i, IdentDistrib (R i) (R 0) P P) (q k : ℕ)
    (u : T → ℝ) (mu : Measurable u) (S : Matrix (Fin q) (Fin q) ℝ) (psd : S.PosSemidef)
    (z : Fin q → T → ℝ) (x : Fin k → T → ℝ)
    (mz : ∀ i, Measurable (z i)) (mx : ∀ i, Measurable (x i))
    (zx : ∀ i j, Integrable ((z i*x j) ∘ R 0) P)
    (zz : ∀ i j, Integrable ((z i*z j) ∘ R 0) P) :
    let D := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*x j (R t ω))/n
    let A := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*z j (R t ω))/n
    let G := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*x j (R 0 ω) ∂P
    let Q := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*z j (R 0 ω) ∂P
    let score := fun (n : ℕ) ω (i : Fin q) =>
      (∑ t ∈ range n, z i (R t ω)*u (R t ω))/Real.sqrt n
    let row := fun r => WithLp.toLp 2 (fun i => z i r*u r)
    MemLp (row ∘ R 0) 2 P → (∫ ω, row (R 0 ω) ∂P) = 0 →
    (∀ t : EuclideanSpace ℝ (Fin q), Var[fun ω => ⟪row (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t) →
    Q.det ≠ 0 → (Gᵀ*Q⁻¹*G).det ≠ 0 →
    (∀ n, AEStronglyMeasurable (fun ω => (A n ω)⁻¹) P) →
    (∀ n, AEStronglyMeasurable (fun ω => gmmMap (D n ω) (A n ω)⁻¹) P) →
    TendstoInDistribution (fun n ω => gmmMap (D n ω) (A n ω)⁻¹ *ᵥ score n ω)
      atTop (fun ω : EuclideanSpace ℝ (Fin q) => gmmMap G Q⁻¹ *ᵥ ω.ofLp) (fun _ => P) (multivariateGaussian 0 S) := by
  intro D A G Q score row lp center cov rankQ rankG mi mg
  have mr : Measurable row := by dsimp [row]; fun_prop
  have clt := (iidScore P (fun i => row ∘ R i) lp center
    (ind.comp (fun _ => row) (fun _ => mr)) (fun i => (ident i).comp mr) S psd cov).continuous_comp
    (g := fun v => v.ofLp) (by fun_prop)
  apply twoStageSampleScoreLimit P R (fun i j h => ind.indepFun h) ident q k
    (multivariateGaussian 0 S) u _ z x mz mx zx zz _ rankQ rankG mi mg
  apply clt.congr _ (.of_forall fun _ => rfl)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  ext i
  simp [row,div_eq_mul_inv,mul_comm,WithLp.ofLp_sum]
end EconometricsGuide.ScoreCLT
open Matrix MeasureTheory ProbabilityTheory Finset Filter EconometricsGuide.FeasibleGLS
open scoped Topology Matrix Matrix.Norms.Elementwise RealInnerProductSpace
namespace EconometricsGuide.ScoreCLT
/-- The 2SLS coefficient fitted to the observed instrument-outcome moments
has a Gaussian limit under population rank, allowing singular finite samples. -/
theorem iidFittedTwoStage {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → T)
    (ind : iIndepFun R P)
    (ident : ∀ i, IdentDistrib (R i) (R 0) P P) (q k : ℕ)
    (β : Fin k → ℝ) (u : T → ℝ) (mu : Measurable u) (S : Matrix (Fin q) (Fin q) ℝ) (psd : S.PosSemidef)
    (z : Fin q → T → ℝ) (x : Fin k → T → ℝ)
    (mz : ∀ i, Measurable (z i)) (mx : ∀ i, Measurable (x i))
    (zx : ∀ i j, Integrable ((z i*x j) ∘ R 0) P)
    (zz : ∀ i j, Integrable ((z i*z j) ∘ R 0) P) :
    let D := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*x j (R t ω))/n
    let A := fun (n : ℕ) ω => Matrix.of fun i j => (∑ t ∈ range n, z i (R t ω)*z j (R t ω))/n
    let G := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*x j (R 0 ω) ∂P
    let Q := Matrix.of fun i j => ∫ ω, z i (R 0 ω)*z j (R 0 ω) ∂P
    let score := fun (n : ℕ) ω (i : Fin q) =>
      (∑ t ∈ range n, z i (R t ω)*u (R t ω))/Real.sqrt n
    let row := fun r => WithLp.toLp 2 (fun i => z i r*u r)
    let y := fun r => (∑ j, x j r * β j) + u r
    let b := fun (n : ℕ) ω (i : Fin q) => (∑ t ∈ range n, z i (R t ω)*y (R t ω))/n
    let fit := fun n ω => gmmMap (D n ω) (A n ω)⁻¹ *ᵥ b n ω
    MemLp (row ∘ R 0) 2 P → (∫ ω, row (R 0 ω) ∂P) = 0 →
    (∀ t : EuclideanSpace ℝ (Fin q), Var[fun ω => ⟪row (R 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t) →
    Q.det ≠ 0 → (Gᵀ*Q⁻¹*G).det ≠ 0 →
    (∀ n, AEStronglyMeasurable (fun ω => (A n ω)⁻¹) P) →
    (∀ n, AEStronglyMeasurable (fun ω => gmmMap (D n ω) (A n ω)⁻¹) P) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (fit n ω - β))
      atTop (fun ω : EuclideanSpace ℝ (Fin q) => gmmMap G Q⁻¹ *ᵥ ω.ofLp) (fun _ => P) (multivariateGaussian 0 S) := by
  intro D A G Q score row y b fit lp center cov rankQ rankG mi mg
  have law := iidTwoStageSampleScore P R ind ident q k u mu S psd z x mz mx zx zz
    lp center cov rankQ rankG mi mg
  have joint := instrumentMomentLimit P R (fun i j h => ind.indepFun h) ident q k z x mz mx zx zz rankQ mi
  have mR (i : ℕ) := (ident i).aemeasurable_fst
  have my : Measurable y := by dsimp [y]; fun_prop
  have mb (n : ℕ) : AEMeasurable (b n) P := by dsimp [b]; fun_prop
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin k) (Fin q) ℝ) := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin q → ℝ))
  letI : BorelSpace (Matrix (Fin k) (Fin q) ℝ) := inferInstanceAs (BorelSpace (Fin k → Fin q → ℝ))
  have me (n : ℕ) : AEMeasurable (fun ω => Real.sqrt n • (fit n ω - β)) P := by
    have ma := (mg n).aemeasurable
    dsimp only [fit]
    fun_prop
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ law _ me
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((me n).sub (law.forall_aemeasurable n)).aestronglyMeasurable)).2
  intro ns hn
  obtain ⟨js,hj,ha⟩ := (joint.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js,hj,ha.mono fun ω hω => ?_⟩
  let detG := fun p : Matrix (Fin q) (Fin k) ℝ × Matrix (Fin q) (Fin q) ℝ =>
    (p.1ᵀ*p.2*p.1).det
  have cont : Continuous detG := by dsimp [detG]; fun_prop
  have nz := (cont.continuousAt.tendsto.comp hω).eventually
    (isOpen_ne.mem_nhds (show detG (G,Q⁻¹) ≠ 0 from rankG))
  apply tendsto_const_nhds.congr'
  filter_upwards [nz, (hn.comp hj).tendsto_atTop.eventually (eventually_gt_atTop 0)] with r hr hpos
  let n := ns (js r)
  let M := gmmMap (D n ω) (A n ω)⁻¹
  have inv : M * D n ω = 1 := by
    dsimp only [M,gmmMap]
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr)
  have pos : (0:ℝ) < n := by exact_mod_cast hpos
  let e := fun i => (∑ t ∈ range n, z i (R t ω)*u (R t ω))/(n:ℝ)
  have decomp : b n ω = D n ω *ᵥ β + e := by
    ext i
    simp only [b,y,D,e,Pi.add_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_add,
      sum_add_distrib,add_div]
    congr 1
    simp only [Finset.mul_sum, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_assoc,Finset.sum_div]
  have sc : Real.sqrt n • e = score n ω := by
    ext i
    change Real.sqrt n * (_ / (n:ℝ)) = _ / Real.sqrt n
    field_simp [(Real.sqrt_pos.mpr pos).ne',pos.ne']
    linear_combination (∑ t ∈ range n, z i (R t ω)*u (R t ω)) * Real.sq_sqrt pos.le
  change 0 = Real.sqrt n • (M *ᵥ b n ω - β) - M *ᵥ score n ω
  rw [decomp,mulVec_add,mulVec_mulVec,inv,one_mulVec,add_sub_cancel_left,← mulVec_smul,sc,sub_self]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace Topology
namespace EconometricsGuide.ScoreCLT
/-- With common Breslow risk weights, the scalar score for a linear
combination of covariates is exactly the same combination of their scores. -/
theorem coxScoreLinear (n : ℕ) (e : Finset (Fin n)) (risk : Fin n → Finset (Fin n))
    (w x y : Fin n → ℝ) (a b : ℝ) :
    let U := fun (v : Fin n → ℝ) => (∑ i ∈ e,
      (v i-(∑ j ∈ risk i, w j*v j)/(∑ j ∈ risk i, w j)))/Real.sqrt n
    U (fun j => a*x j+b*y j) = a*U x+b*U y := by
  intro U
  have row i : (a*x i+b*y i)-(∑ j ∈ risk i, w j*(a*x j+b*y j))/(∑ j ∈ risk i, w j) =
      a*(x i-(∑ j ∈ risk i,w j*x j)/(∑ j ∈ risk i,w j))+
      b*(y i-(∑ j ∈ risk i,w j*y j)/(∑ j ∈ risk i,w j)) := by
    simp_rw [mul_add,mul_left_comm (w _) a,mul_left_comm (w _) b]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    ring
  dsimp only [U]
  simp_rw [row,sum_add_distrib,← mul_sum]
  ring

/-- Directional sampling limits for actual observed risk-set scores imply
joint convergence of the two score coordinates, with a common limiting vector. -/
theorem coxJointScoreOfDirections {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Z : Ω' → EuclideanSpace ℝ (Fin 2)) (mz : AEMeasurable Z Q)
    (events : (n : ℕ) → Ω → Finset (Fin n)) (risk : (n : ℕ) → Ω → Fin n → Finset (Fin n))
    (w x y : (n : ℕ) → Ω → Fin n → ℝ) :
    let U := fun n ω (v : Fin n → ℝ) => (∑ i ∈ events n ω,
      (v i-(∑ j ∈ risk n ω i, w n ω j*v j)/(∑ j ∈ risk n ω i, w n ω j)))/Real.sqrt n
    let pair := fun n ω => WithLp.toLp 2 ![U n ω (x n ω), U n ω (y n ω)]
    (∀ n, AEMeasurable (pair n) P) →
    (∀ t : EuclideanSpace ℝ (Fin 2), TendstoInDistribution
      (fun n ω => U n ω (fun j => t 0*x n ω j+t 1*y n ω j))
      atTop (fun z => ⟪Z z,t⟫) (fun _ => P) Q) →
    TendstoInDistribution pair atTop Z (fun _ => P) Q := by
  intro U pair mp dirs
  apply TendstoInDistribution.of_inner mz mp
  intro t
  apply (dirs t).congr _ (.of_forall fun _ => rfl)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  change U n ω (fun j => t 0*x n ω j+t 1*y n ω j) = ⟪pair n ω,t⟫
  rw [show U n ω (fun j => t 0*x n ω j+t 1*y n ω j) = _ from
    coxScoreLinear n (events n ω) (risk n ω) (w n ω) (x n ω) (y n ω) (t 0) (t 1)]
  simp [pair,U,PiLp.inner_apply,Fin.sum_univ_two]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace Matrix Topology
namespace EconometricsGuide.ScoreCLT
/-- Directional scalar Gaussian score laws with a common quadratic variance
yield the observed joint Gaussian score law, including singular covariance. -/
theorem coxJointGaussianScore {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef)
    (events : (n : ℕ) → Ω → Finset (Fin n)) (risk : (n : ℕ) → Ω → Fin n → Finset (Fin n))
    (w x y : (n : ℕ) → Ω → Fin n → ℝ) :
    let U := fun n ω (v : Fin n → ℝ) => (∑ i ∈ events n ω,
      (v i-(∑ j ∈ risk n ω i, w n ω j*v j)/(∑ j ∈ risk n ω i, w n ω j)))/Real.sqrt n
    let pair := fun n ω => WithLp.toLp 2 ![U n ω (x n ω), U n ω (y n ω)]
    (∀ n, AEMeasurable (pair n) P) →
    (∀ t : EuclideanSpace ℝ (Fin 2), TendstoInDistribution
      (fun n ω => U n ω (fun j => t 0*x n ω j+t 1*y n ω j))
      atTop id (fun _ => P) (gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal)) →
    TendstoInDistribution pair atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  intro U pair mp dirs
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  apply coxJointScoreOfDirections P G id aemeasurable_id events risk w x y mp
  intro t
  have law := IsGaussian.map_eq_gaussianReal (μ := G) (innerSL ℝ t)
  have mean : ∫ z, (innerSL ℝ t) z ∂G = 0 := by
    rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
    simp [G]
  have v : Var[⇑(innerSL ℝ t); G] = t ⬝ᵥ S *ᵥ t := by
    change Var[fun z => ⟪t,z⟫; G] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian psd]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  rw [mean,v] at law
  have same : (fun z : EuclideanSpace ℝ (Fin 2) => ⟪id z,t⟫) = innerSL ℝ t :=
    funext fun z => real_inner_comm t z
  refine ⟨(dirs t).forall_aemeasurable, by fun_prop, ?_⟩
  have lim := (dirs t).tendsto
  simpa only [same,law,Measure.map_id] using lim
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory Matrix
namespace EconometricsGuide.ScoreCLT
/-- The subject influence in a projected Breslow score is linear in the
covariate and its population risk mean. Its directional variance includes
the covariance of the two influences on the same subject. -/
theorem coxInfluenceVariance {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] (W : T → T → ℝ) (D q x y mx my : T → ℝ) (a b : ℝ) :
    let H := fun (v m : T → ℝ) s t => (D s/q s)*(W s t*(v t-m s))
    let ψ := fun (v m : T → ℝ) t => D t*(v t-m t)-∫ s, H v m s t ∂μ
    (∀ t, Integrable (fun s => H x mx s t) μ) →
    (∀ t, Integrable (fun s => H y my s t) μ) →
    MemLp (ψ x mx) 2 μ → MemLp (ψ y my) 2 μ →
    Var[ψ (fun t => a*x t+b*y t) (fun t => a*mx t+b*my t); μ] =
      a^2*Var[ψ x mx; μ]+2*a*b*cov[ψ x mx,ψ y my; μ]+b^2*Var[ψ y my; μ] := by
  intro H ψ ix iy lx ly
  have lin : ψ (fun t => a*x t+b*y t) (fun t => a*mx t+b*my t) =
      (fun t => a*ψ x mx t)+(fun t => b*ψ y my t) := by
    funext t
    have ker : (fun s => H (fun r => a*x r+b*y r) (fun r => a*mx r+b*my r) s t) =
        fun s => a*H x mx s t+b*H y my s t := by
      funext s
      dsimp [H]
      ring
    dsimp only [ψ,Pi.add_apply]
    rw [ker,integral_add (f := fun s => a*H x mx s t) (g := fun s => b*H y my s t)
      ((ix t).const_mul a) ((iy t).const_mul b),integral_const_mul,integral_const_mul]
    ring
  rw [lin,variance_add (lx.const_mul a) (ly.const_mul b)]
  simp only [variance_const_mul,covariance_const_mul_left,covariance_const_mul_right]
  ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology ProbabilityTheory
namespace EconometricsGuide.ScoreCLT
/-- A common sample of independent subjects gives a scalar Breslow CLT
in every two-covariate direction from the coordinate risk means and centering. -/
theorem observedCoxDirectionalGaussian {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time w : T → ℝ) (v m : Fin 2 → T → ℝ) (r s : ℝ) (mt : Measurable time) (mw : Measurable w)
    (mv : ∀ j, Measurable (v j)) (mm : ∀ j, Measurable (m j)) (K L d c τ : ℝ)
    (hk : 0 < K) (hl : 0 < L) (hd : 0 < d) (hc : 0 < c)
    (bw : ∀ x, |w x| ≤ K) (bv : ∀ j x, |v j x| ≤ L) (bm : ∀ j x, |m j x| ≤ L)
    (lower : ∀ x, d ≤ w x)
    (floor : c < ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ x ∈ A, time x ≤ τ) :
    let W := fun x y => if time x ≤ time y then w y else 0
    let q := fun x => ∫ y, W x y ∂μ
    let D := A.indicator (fun _ => (1:ℝ))
    let V := fun x => r*v 0 x+s*v 1 x
    let M := fun x => r*m 0 x+s*m 1 x
    let z := fun x => D x*(V x-M x)
    let H := fun x y => (D x/q x)*(W x y*(V y-M x))
    let proj := fun y => ∫ x, H x y ∂μ
    let ψ := fun y => z y-proj y
    let b := fun n ω (i : Fin n) => (∑ j : Fin n, W (X i ω) (X j ω))/(n:ℝ)
    let a := fun n ω (i : Fin n) => (∑ j : Fin n, W (X i ω) (X j ω)*V (X j ω))/(n:ℝ)
    (∀ j x, (∫ y, W x y*v j y ∂μ) = m j x*q x) →
    (∀ j, (∫ x, D x*(v j x-m j x) ∂μ) = 0) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n*
      ((∑ i : Fin n, D (X i ω)*(V (X i ω)-a n ω i/b n ω i))/(n:ℝ)))
      atTop id (fun _ => P) (gaussianReal 0 (Var[ψ ∘ X 0;P]).toNNReal) := by
  intro W q D V M z H proj ψ b a mean center
  have mv' : Measurable V := by dsimp [V]; fun_prop
  have mm' : Measurable M := by dsimp [M]; fun_prop
  let B := (|r|+|s|)*L+1
  have cap (f : Fin 2 → T → ℝ) (hf : ∀ j x, |f j x| ≤ L) x :
      |r*f 0 x+s*f 1 x| ≤ B := by
    have h := abs_add_le (r*f 0 x) (s*f 1 x)
    simp only [abs_mul] at h
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left (hf 0 x) (abs_nonneg r),
      mul_le_mul_of_nonneg_left (hf 1 x) (abs_nonneg s)]
  apply observedCoxScoreGaussian P X mx ind μ law time w V M mt mw mv' mm' K B d c τ hk
    (by dsimp [B]; positivity) hd hc bw (cap v bv) (cap m bm) lower floor A ma horizon
  · intro x
    have iw : Measurable (W x) := mw.piecewise (measurableSet_le measurable_const mt) measurable_const
    have integ j : Integrable (fun y => W x y*v j y) μ := by
      apply (integrable_const (K*L)).mono' ((iw.mul (mv j)).aestronglyMeasurable)
      filter_upwards with y
      simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
      apply mul_le_mul _ (bv j y) (abs_nonneg _) hk.le
      dsimp [W]; split_ifs <;> simp [bw,hk.le]
    have eqn y : W x y*V y = r*(W x y*v 0 y)+s*(W x y*v 1 y) := by dsimp [V]; ring
    change (∫ y, W x y*V y ∂μ) = M x*q x
    simp_rw [eqn]
    rw [integral_add ((integ 0).const_mul r) ((integ 1).const_mul s), integral_const_mul,
      integral_const_mul, mean,mean]
    dsimp [M]; ring
  · have integ j : Integrable (fun x => D x*(v j x-m j x)) μ := by
      apply (integrable_const (L+L)).mono' (((measurable_const.indicator ma).mul ((mv j).sub (mm j))).aestronglyMeasurable)
      filter_upwards with x
      by_cases ha : x ∈ A
      · simpa [D,ha] using (abs_sub (v j x) (m j x)).trans (add_le_add (bv j x) (bm j x))
      · simp [D,ha,hl.le]
    have eqn x : D x*(V x-M x) = r*(D x*(v 0 x-m 0 x))+s*(D x*(v 1 x-m 1 x)) := by dsimp [V,M]; ring
    change (∫ x, D x*(V x-M x) ∂μ) = 0
    simp_rw [eqn]
    rw [integral_add ((integ 0).const_mul r) ((integ 1).const_mul s),integral_const_mul,integral_const_mul,center,center]
    ring
end EconometricsGuide.ScoreCLT
open Matrix MeasureTheory ProbabilityTheory Filter Finset EconometricsGuide.FeasibleGLS
open scoped Matrix Topology Matrix.Norms.Elementwise
namespace EconometricsGuide.ScoreCLT
/-- Joint limit for the fitted two-covariate Breslow root, using the actual
score and the path integral of the risk-set covariance matrix. -/
theorem fittedCoxPairLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Z : Ω' → Fin 2 → ℝ) (events : (n : ℕ) → Ω → Finset (Fin n))
    (risk : (n : ℕ) → Ω → Fin n → Finset (Fin n))
    (member : ∀ n ω, ∀ i ∈ events n ω, i ∈ risk n ω i)
    (η : (n : ℕ) → Ω → Fin n → ℝ) (x : (n : ℕ) → Ω → Fin 2 → Fin n → ℝ)
    (fit : ℕ → Ω → Fin 2 → ℝ) (β : Fin 2 → ℝ)
    (mf : ∀ n, AEMeasurable (fit n) P) (J : Matrix (Fin 2) (Fin 2) ℝ) (rank : J.det ≠ 0) :
    let a := fun n ω => fit n ω-β
    let w := fun n ω t j => Real.exp (η n ω j+t*(a n ω 0*x n ω 0 j+a n ω 1*x n ω 1 j))
    let M := fun n ω i t (v : Fin n → ℝ) =>
      (∑ j ∈ risk n ω i, w n ω t j*v j)/(∑ j ∈ risk n ω i, w n ω t j)
    let S := fun n ω t k => ∑ i ∈ events n ω, (x n ω k i-M n ω i t (x n ω k))
    let H := fun n ω => Matrix.of fun k l => (∫ t in (0:ℝ)..1, ∑ i ∈ events n ω,
      (M n ω i t (fun j => x n ω k j*x n ω l j)-M n ω i t (x n ω k)*M n ω i t (x n ω l)))/(n:ℝ)
    (∀ n, ∀ᵐ ω ∂P, S n ω 1 = 0) →
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • S n ω 0) atTop Z (fun _ => P) Q →
    (∀ i j, TendstoInMeasure P (fun n ω => H n ω i j) atTop (fun _ => J i j)) →
    (∀ n, AEStronglyMeasurable (fun ω => (H n ω)⁻¹) P) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (fit n ω-β))
      atTop (fun z => J⁻¹ *ᵥ Z z) (fun _ => P) Q := by
  intro a w M S H root law entries mi
  apply coxMatrixRootLimit P Q _ _ Z law H J rank entries mi (fun n => by fun_prop)
  intro n
  filter_upwards [root n] with ω h
  have eqn := EconometricsGuide.Survival.coxIntegratedRoot n (events n ω) (risk n ω)
    (η n ω) (x n ω) (member n ω) (a n ω) h
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun k l => ∫ t in (0:ℝ)..1, ∑ i ∈ events n ω,
    (M n ω i t (fun j => x n ω k j*x n ω l j)-M n ω i t (x n ω k)*M n ω i t (x n ω l))
  change B *ᵥ a n ω = S n ω 0 at eqn
  have hb : H n ω = (n:ℝ)⁻¹ • B := by
    ext k l
    change B k l / (n:ℝ) = (n:ℝ)⁻¹ * B k l
    ring
  rw [hb,Matrix.smul_mulVec,mulVec_smul,smul_smul]
  change ((n:ℝ)⁻¹ * Real.sqrt n) • (B *ᵥ a n ω) = _
  rw [eqn]
  by_cases hn : n = 0
  · simp [hn]
  · have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    congr 1
    field_simp [(Real.sqrt_pos.mpr pos).ne',pos.ne']
    nlinarith [Real.sq_sqrt pos.le]
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Matrix Topology Matrix.Norms.Elementwise
namespace EconometricsGuide.ScoreCLT
/-- For a consistent Breslow root with uniformly bounded covariates,
entrywise information consistency at the true coefficient suffices. -/
theorem consistentCoxPairLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Z : Ω' → Fin 2 → ℝ) (events : (n : ℕ) → Ω → Finset (Fin n))
    (risk : (n : ℕ) → Ω → Fin n → Finset (Fin n))
    (member : ∀ n ω, ∀ i ∈ events n ω, i ∈ risk n ω i)
    (η : (n : ℕ) → Ω → Fin n → ℝ) (x : (n : ℕ) → Ω → Fin 2 → Fin n → ℝ)
    (fit : ℕ → Ω → Fin 2 → ℝ) (β : Fin 2 → ℝ)
    (mf : ∀ n, AEMeasurable (fit n) P) (J : Matrix (Fin 2) (Fin 2) ℝ) (rank : J.det ≠ 0)
    (K : ℝ) (hk : 0 ≤ K) (bound : ∀ n ω k j, |x n ω k j| ≤ K)
    (cons : TendstoInMeasure P fit atTop (fun _ => β)) :
    let a := fun n ω => fit n ω-β
    let w := fun n ω t j => Real.exp (η n ω j+t*(a n ω 0*x n ω 0 j+a n ω 1*x n ω 1 j))
    let M := fun n ω i t (v : Fin n → ℝ) =>
      (∑ j ∈ risk n ω i, w n ω t j*v j)/(∑ j ∈ risk n ω i, w n ω t j)
    let S := fun n ω t k => ∑ i ∈ events n ω, (x n ω k i-M n ω i t (x n ω k))
    let H := fun n ω => Matrix.of fun k l => (∫ t in (0:ℝ)..1, ∑ i ∈ events n ω,
      (M n ω i t (fun j => x n ω k j*x n ω l j)-M n ω i t (x n ω k)*M n ω i t (x n ω l)))/(n:ℝ)
    (∀ n, ∀ᵐ ω ∂P, S n ω 1 = 0) →
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • S n ω 0) atTop Z (fun _ => P) Q →
    (∀ k l, TendstoInMeasure P (fun n ω => (∑ i ∈ events n ω,
      (M n ω i 0 (fun j => x n ω k j*x n ω l j)-M n ω i 0 (x n ω k)*M n ω i 0 (x n ω l)))/(n:ℝ))
      atTop (fun _ => J k l)) →
    (∀ n k l, AEStronglyMeasurable (fun ω => H n ω k l) P) →
    (∀ n, AEStronglyMeasurable (fun ω => (H n ω)⁻¹) P) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (fit n ω-β))
      atTop (fun z => J⁻¹ *ᵥ Z z) (fun _ => P) Q := by
  intro a w M S H root law oracle mh mi
  apply fittedCoxPairLimit P Q Z events risk member η x fit β mf J rank root law _ mi
  intro k l
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => mh n k l)).2
  intro ns hn
  obtain ⟨js,hj,ha⟩ := (cons.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ms,hm,hb⟩ := ((oracle k l).comp (hn.comp hj).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨js ∘ ms,hj.comp hm,?_⟩
  filter_upwards [ha,hb] with ω hfit ho
  let N := ns ∘ js ∘ ms
  have hN := (hn.comp (hj.comp hm)).tendsto_atTop
  have coord i : Tendsto (fun r => |a (N r) ω i|) atTop (𝓝 0) := by
    simpa [a,N,Function.comp_def] using (((tendsto_pi_nhds.mp (hfit.comp hm.tendsto_atTop) i).sub_const (β i)).abs)
  have lim := (((coord 0).add (coord 1)).mul_const K).const_mul (6*K^2)
  let O := fun n => (∑ i ∈ events n ω, (M n ω i 0 (fun j => x n ω k j*x n ω l j)-
    M n ω i 0 (x n ω k)*M n ω i 0 (x n ω l)))/(n:ℝ)
  have gap : Tendsto (fun r => H (N r) ω k l-O (N r)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using lim)
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with r hr
    let n := N r
    let D := (|a n ω 0|+|a n ω 1|)*K
    have bd j : |a n ω 0*x n ω 0 j+a n ω 1*x n ω 1 j| ≤ D := by
      apply (abs_add_le ..).trans
      simp only [abs_mul]
      dsimp [D]
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (bound ..) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (bound ..) (abs_nonneg _))
    have h := EconometricsGuide.Survival.coxIntegratedInformationChange n hr (events n ω) (risk n ω)
      (η n ω) (x n ω k) (x n ω l) _ (member n ω) K D hk (by dsimp [D]; positivity)
      (bound n ω k) (bound n ω l) bd
    dsimp only at h
    rw [intervalIntegral.integral_div] at h
    exact h
  have sum := gap.add ho
  simpa [O,N,Function.comp_def] using sum
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Set EconometricsGuide.Survival
open scoped Topology Classical
namespace EconometricsGuide.ScoreCLT
/-- A subject-level strong law for the mixed Breslow information, obtained
by applying the risk-set variance law to x, y, and x+y on the same sample. -/
theorem observedCrossInformationLLN {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w x y : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mx : Measurable x) (my : Measurable y)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let v : Fin 3 → T → ℝ := ![x,y,x+y]
    let p := fun h (k : ℕ) t => ∫ ω, if t ≤ time (X 0 ω) then w (X 0 ω)*(v h (X 0 ω))^k else 0 ∂P
    let J := fun h => ∫ ω, A.indicator (fun z => p h 2 (time z)/p h 0 (time z)-
      (p h 1 (time z)/p h 0 (time z))^2) (X 0 ω) ∂P
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let M := fun n ω i (f : T → ℝ) => (∑ j ∈ risk n ω i, w (X j ω)*f (X j ω))/(∑ j ∈ risk n ω i,w (X j ω))
    (∀ h k, k ≤ 2 → Integrable (fun ω => w (X 0 ω)*(v h (X 0 ω))^k) P) →
    (∀ h t, t ∈ S → 2*c ≤ p h 0 t) →
    (∀ h t, t ∈ S → |p h 1 t/p h 0 t| ≤ K ∧ |p h 2 t/p h 0 t| ≤ K^2) →
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) => (∑ i ∈ events n ω,
      (M n ω i (x*y)-M n ω i x*M n ω i y))/(n:ℝ)) atTop (𝓝 ((J 2-J 0-J 1)/2)) := by
  intro v p J risk events M integ floor cap
  have mv (h : Fin 3) : Measurable (v h) := by fin_cases h <;> first | exact mx | exact my | exact mx.add my
  have diag h : ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ events n ω,
      (M n ω i (v h*v h)-M n ω i (v h)*M n ω i (v h)))/(n:ℝ)) atTop (𝓝 (J h)) := by
    have lim := observedRiskSetInformationLimit P X ind ident time w (v h) mt mw (mv h) S compact c K hc hk
      A ma horizon atom (integ h) (floor h) (cap h)
    simpa only [M,events,risk,J,p,Pi.mul_apply,pow_one,pow_two] using lim
  filter_upwards [diag 0,diag 1,diag 2] with ω h₀ h₁ h₂
  exact coxCrossInformationLimit (fun n => events n ω) (fun n => risk n ω)
    (fun _ j => w (X j ω)) (fun _ j => x (X j ω)) (fun _ j => y (X j ω))
    (J 0) (J 1) (J 2) h₀ h₁ h₂
end EconometricsGuide.ScoreCLT
open Real Finset EconometricsGuide.Survival
namespace EconometricsGuide.ScoreCLT
/-- A uniform curvature floor at the true index localizes every joint
two-coordinate score root. Directions are normalized in the one-norm. -/
theorem coxPairRootNeighborhood (n : ℕ) (hn : 0 < n) (ev : Finset (Fin n))
    (risk : Fin n → Finset (Fin n)) (η x y : Fin n → ℝ) (mem : ∀ i ∈ ev, i ∈ risk i)
    (a b K δ J : ℝ) (hk : 0 ≤ K) (hx : ∀ i, |x i| ≤ K) (hy : ∀ i, |y i| ≤ K)
    (hδ : 0 < δ) (locality : (6*K^3)*δ ≤ J/2) :
    let M := fun (z v : Fin n → ℝ) i => (∑ j ∈ risk i, Real.exp (z j)*v j)/(∑ j ∈ risk i, Real.exp (z j))
    let U := fun z v => (∑ i ∈ ev, (v i-M z v i))/(n:ℝ)
    let V := fun v => (∑ i ∈ ev, (M η (fun j => (v j)^2) i-(M η v i)^2))/(n:ℝ)
    let fit := fun j => η j+(a*x j+b*y j)
    (∀ r s : ℝ, |r|+|s| = 1 → J ≤ V (fun j => r*x j+s*y j)) →
    max |U η x| |U η y| < δ*(J/2) → U fit x = 0 → U fit y = 0 → |a|+|b| < δ := by
  intro M U V fit curv small rx ry
  let L := |a|+|b|
  by_cases zero : L = 0
  · simpa [show |a|+|b| = 0 from zero] using hδ
  have pos : 0 < L := lt_of_le_of_ne (by dsimp [L]; positivity) (Ne.symm zero)
  let r := a/L
  let s := b/L
  have unit : |r|+|s| = 1 := by simp [r,s,abs_div,abs_of_pos pos,← add_div,L,zero]
  let v := fun j => r*x j+s*y j
  have lin z : U z v = r*U z x+s*U z y := by
    have h := coxScoreLinear n ev risk (fun j => Real.exp (z j)) x y r s
    dsimp only at h
    have hpos := (Real.sqrt_pos.mpr (by exact_mod_cast hn : (0:ℝ)<n)).ne'
    field_simp [hpos] at h
    dsimp only [U,M,v]
    field_simp [show (n:ℝ) ≠ 0 by positivity]
    linarith
  have bound j : |v j| ≤ K := by
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    calc
      _ ≤ |r| *K+|s| *K := add_le_add (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))
      _ = K := by rw [← add_mul,unit,one_mul]
  let z := fun t j => η j+t*v j
  let score := fun t => U (z t) v
  let info := fun t => (∑ i ∈ ev, (M (z t) (fun j => (v j)^2) i-(M (z t) v i)^2))/(n:ℝ)
  have start : z 0 = η := by funext j; simp [z]
  have finish : z L = fit := by funext j; dsimp [z,v,r,s,fit]; field_simp [pos.ne']
  have hroot : score L = 0 := by dsimp [score]; rw [finish,lin,rx,ry]; ring
  have hsmall : |score 0| < δ*(J/2) := by
    change |U (z 0) v| < _
    rw [start,lin]
    apply lt_of_le_of_lt ((abs_add_le ..).trans _) small
    simp only [abs_mul]
    calc
      _ ≤ |r| *max |U η x| |U η y|+|s| *max |U η x| |U η y| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg _))
      _ = _ := by rw [← add_mul,unit,one_mul]
  have h := coxRootInNeighborhood score info 0 L δ J (6*K^3) hδ (by positivity) locality
    (coxSampleScoreDerivative n ev risk η v mem)
    (fun t => by simpa only [info,M,z,pow_one] using coxSampleInformationChange n hn ev risk η v mem K hk bound 0 t)
    (by simpa only [info,start] using curv r s unit) hsmall
    (coxSampleScoreAntitone n ev risk η v mem) hroot
  simpa only [sub_zero,abs_of_pos pos] using h
end EconometricsGuide.ScoreCLT
open Filter Finset
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Entrywise convergence of the two diagonal and one mixed information
entries gives an eventual curvature floor simultaneous in all directions. -/
theorem coxUniformCurvature {A B C : ℕ → ℝ} {a b c J : ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) (hc : Tendsto C atTop (𝓝 c))
    (hj : 0 < J) (floor : ∀ r s : ℝ, |r|+|s| = 1 → J ≤ r^2*a+2*r*s*b+s^2*c) :
    ∀ᶠ n in atTop, ∀ r s : ℝ, |r|+|s| = 1 → J/2 ≤ r^2*A n+2*r*s*B n+s^2*C n := by
  have close {F : ℕ → ℝ} {z : ℝ} (h : Tendsto F atTop (𝓝 z)) :=
    Metric.tendsto_nhds.mp h (J/2) (half_pos hj)
  filter_upwards [close ha, close hb, close hc] with n ea eb ec
  simp only [Real.dist_eq] at ea eb ec
  intro r s unit
  have p : |r^2*(A n-a)| ≤ |r|^2*(J/2) := by
    rw [abs_mul,abs_pow]; gcongr
  have q : |2*r*s*(B n-b)| ≤ 2*|r| *|s| *(J/2) := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  have u : |s^2*(C n-c)| ≤ |s|^2*(J/2) := by
    rw [abs_mul,abs_pow]; gcongr
  have weight : |r|^2*(J/2)+2*|r| *|s| *(J/2)+|s|^2*(J/2) = J/2 := by
    calc
      _ = (|r|+|s|)^2*(J/2) := by ring
      _ = _ := by rw [unit]; ring
  linarith only [(abs_le.mp p).1,(abs_le.mp q).1,(abs_le.mp u).1,weight,floor r s unit]
end EconometricsGuide.ScoreCLT
open Real Finset Filter
open scoped Topology
namespace EconometricsGuide.ScoreCLT
/-- Pathwise consistency of any joint Breslow root under two score laws
and the three information-entry laws, with positive population curvature. -/
theorem coxPairRootConsistency (events : (n : ℕ) → Finset (Fin n))
    (risk : (n : ℕ) → Fin n → Finset (Fin n)) (η x y : (n : ℕ) → Fin n → ℝ)
    (mem : ∀ n, ∀ i ∈ events n, i ∈ risk n i)
    (a b : ℕ → ℝ) (K J A B C : ℝ) (hk : 0 ≤ K) (hj : 0 < J)
    (hx : ∀ n i, |x n i| ≤ K) (hy : ∀ n i, |y n i| ≤ K) :
    let M := fun n (z v : Fin n → ℝ) i => (∑ j ∈ risk n i, Real.exp (z j)*v j)/(∑ j ∈ risk n i, Real.exp (z j))
    let U := fun n z v => (∑ i ∈ events n, (v i-M n z v i))/(n:ℝ)
    let I := fun n f g => (∑ i ∈ events n, (M n (η n) (f*g) i-M n (η n) f i*M n (η n) g i))/(n:ℝ)
    let fit := fun n j => η n j+(a n*x n j+b n*y n j)
    Tendsto (fun n => U n (η n) (x n)) atTop (𝓝 0) →
    Tendsto (fun n => U n (η n) (y n)) atTop (𝓝 0) →
    Tendsto (fun n => I n (x n) (x n)) atTop (𝓝 A) →
    Tendsto (fun n => I n (x n) (y n)) atTop (𝓝 B) →
    Tendsto (fun n => I n (y n) (y n)) atTop (𝓝 C) →
    (∀ r s : ℝ, |r|+|s| = 1 → J ≤ r^2*A+2*r*s*B+s^2*C) →
    (∀ᶠ n in atTop, U n (fit n) (x n) = 0 ∧ U n (fit n) (y n) = 0) →
    Tendsto (fun n => |a n|+|b n|) atTop (𝓝 0) := by
  intro M U I fit sx sy ia ib ic floor roots
  have uniform := coxUniformCurvature ia ib ic hj floor
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let L := 6*K^3
  have hl : 0 ≤ L := by dsimp [L]; positivity
  let δ := min ε ((J/4)/(L+1))
  have hd : 0 < δ := lt_min he (by positivity)
  have localBound : L*δ ≤ J/2/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < L+1)).mp (min_le_right ε ((J/4)/(L+1)))
    change δ*(L+1) ≤ J/4 at h
    linarith
  have small := (sx.abs.max sy.abs).eventually_lt (tendsto_const_nhds (x := δ*(J/2/2)))
    (by simp; positivity)
  filter_upwards [eventually_gt_atTop 0,uniform,small,roots] with n hn curv hs root
  have near := coxPairRootNeighborhood n hn (events n) (risk n) (η n) (x n) (y n)
    (mem n) (a n) (b n) K δ (J/2) hk (hx n) (hy n) hd localBound
  apply lt_of_lt_of_le _ (min_le_left ε ((J/4)/(L+1)))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  apply near _ hs root.1 root.2
  intro r s unit
  apply (curv r s unit).trans_eq
  dsimp only [I]
  let v := fun j => r*x n j+s*y n j
  have lin i (f g : Fin n → ℝ) (p q : ℝ) :
      M n (η n) (fun j => p*f j+q*g j) i = p*M n (η n) f i+q*M n (η n) g i := by
    dsimp only [M]
    simp_rw [mul_add,mul_left_comm (Real.exp _) p,mul_left_comm (Real.exp _) q]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    ring
  change r^2*(_ / (n:ℝ))+2*r*s*(_ / (n:ℝ))+s^2*(_ / (n:ℝ)) = _
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  congr 1
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have sqv : (fun j => (v j)^2) = fun j =>
      r^2*(x n j*x n j)+1*(2*r*s*(x n j*y n j)+s^2*(y n j*y n j)) := by
    funext j; dsimp [v]; ring
  change _ = M n (η n) (fun j => (v j)^2) i-(M n (η n) v i)^2
  rw [sqv,lin,lin,show M n (η n) v i = _ from lin i _ _ r s]
  simp only [M,Pi.mul_apply]
  ring
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology Classical
namespace EconometricsGuide.ScoreCLT
/-- Strong consistency for two fitted Breslow coefficient displacements,
under subject sampling, risk moments, population identification and eventual score roots. -/
theorem sampledCoxPairConsistency {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w x y : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mx : Measurable x) (my : Measurable y)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (η : T → ℝ) (hw : ∀ z, Real.exp (η z) = w z)
    (a b : ℕ → Ω → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (bx : ∀ z, |x z| ≤ K) (byy : ∀ z, |y z| ≤ K)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let v : Fin 3 → T → ℝ := ![x,y,x+y]
    let p := fun h (k : ℕ) t => ∫ ω, if t ≤ time (X 0 ω) then w (X 0 ω)*(v h (X 0 ω))^k else 0 ∂P
    let J := fun h => ∫ ω, A.indicator (fun z => p h 2 (time z)/p h 0 (time z)-
      (p h 1 (time z)/p h 0 (time z))^2) (X 0 ω) ∂P
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let fitted := fun n ω (j : Fin n) => Real.exp (η (X j ω)+(a n ω*x (X j ω)+b n ω*y (X j ω)))
    let U := fun n ω (f : T → ℝ) => (∑ i ∈ events n ω, (f (X i ω)-
      (∑ j ∈ risk n ω i, fitted n ω j*f (X j ω))/(∑ j ∈ risk n ω i, fitted n ω j)))/(n:ℝ)
    (∀ h k, k ≤ 2 → Integrable (fun ω => w (X 0 ω)*(v h (X 0 ω))^k) P) →
    (∀ h t, t ∈ S → 2*c ≤ p h 0 t) →
    (∀ h t, t ∈ S → |p h 1 t/p h 0 t| ≤ K ∧ |p h 2 t/p h 0 t| ≤ K^2) →
    (∀ h : Fin 3, h ≠ 2 → (∫ ω, A.indicator (fun z => v h z-
      p h 1 (time z)/p h 0 (time z)) (X 0 ω) ∂P) = 0) →
    (∀ r s : ℝ, |r|+|s| = 1 → κ ≤ r^2*J 0+2*r*s*((J 2-J 0-J 1)/2)+s^2*J 1) →
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, U n ω x = 0 ∧ U n ω y = 0) →
    ∀ᵐ ω ∂P, Tendsto (fun n => |a n ω|+|b n ω|) atTop (𝓝 0) := by
  intro v p J risk events fitted U integ floor cap center curvature roots
  have mv (h : Fin 3) : Measurable (v h) := by fin_cases h <;> first | exact mx | exact my | exact mx.add my
  have diag h := observedRiskSetInformationLimit P X ind ident time w (v h) mt mw (mv h)
    S compact c K hc hk A ma horizon atom (integ h) (floor h) (cap h)
  have mixed := observedCrossInformationLLN P X ind ident time w x y mt mw mx my
    S compact c K hc hk A ma horizon atom integ floor cap
  have score (h : Fin 3) (hh : h ≠ 2) (vb : ∀ z, |v h z| ≤ K) :=
    observedRiskSetScoreLimit P X ind ident time w (v h) mt mw (mv h) S compact c K hc hk A ma
      horizon (fun z _ => vb z) atom (fun k hk => integ h k (by omega)) (floor h)
      (fun t ht => (cap h t ht).1)
  filter_upwards [roots, diag 0, diag 1, mixed, score 0 (by decide) bx, score 1 (by decide) byy]
    with ω rt d₀ d₁ dm s₀ s₁
  have m n (i : Fin n) (_ : i ∈ events n ω) : i ∈ risk n ω i := by simp [risk]
  apply coxPairRootConsistency (fun n => events n ω) (fun n => risk n ω)
    (fun _ j => η (X j ω)) (fun _ j => x (X j ω)) (fun _ j => y (X j ω)) m
    (fun n => a n ω) (fun n => b n ω) K κ (J 0) ((J 2-J 0-J 1)/2) (J 1)
    hk hκ (fun _ _ => bx _) (fun _ _ => byy _)
  · have h := center 0 (by decide)
    change Tendsto _ atTop (𝓝 (∫ ω, A.indicator (fun z => v 0 z-p 0 1 (time z)/p 0 0 (time z)) (X 0 ω) ∂P)) at s₀
    rw [h] at s₀
    simpa only [risk,events,hw,pow_one,v,Matrix.cons_val_zero,Matrix.cons_val_one] using s₀
  · have h := center 1 (by decide)
    change Tendsto _ atTop (𝓝 (∫ ω, A.indicator (fun z => v 1 z-p 1 1 (time z)/p 1 0 (time z)) (X 0 ω) ∂P)) at s₁
    rw [h] at s₁
    simpa only [risk,events,hw,pow_one,v,Matrix.cons_val_zero,Matrix.cons_val_one] using s₁
  · simpa only [hw,Pi.mul_apply,pow_two, risk,events,J,p,pow_one,v,Matrix.cons_val_zero,Matrix.cons_val_one] using d₀
  · simpa only [hw,risk,events,Pi.mul_apply] using dm
  · simpa only [hw,Pi.mul_apply,pow_two, risk,events,J,p,pow_one,v,Matrix.cons_val_zero,Matrix.cons_val_one] using d₁
  · exact curvature
  · exact rt
end EconometricsGuide.ScoreCLT
open MeasureTheory ProbabilityTheory Filter Finset Set Matrix
open scoped Topology Classical Matrix ProbabilityTheory
namespace EconometricsGuide.ScoreCLT
/-- Joint Gaussian law for both observed Breslow scores under independent
subject sampling. S is specified by the variance of the subject influence
in each direction; a directional sampling limit is derived rather than assumed. -/
theorem sampledCoxJointGaussianScore {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (μ : Measure T) [IsProbabilityMeasure μ] (law : ∀ i, P.map (X i) = μ)
    (time w : T → ℝ) (v m : Fin 2 → T → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (psd : S.PosSemidef) (mt : Measurable time) (mw : Measurable w)
    (mv : ∀ j, Measurable (v j)) (mm : ∀ j, Measurable (m j)) (K L d c τ : ℝ)
    (hk : 0 < K) (hl : 0 < L) (hd : 0 < d) (hc : 0 < c)
    (bw : ∀ x, |w x| ≤ K) (bv : ∀ j x, |v j x| ≤ L) (bm : ∀ j x, |m j x| ≤ L)
    (lower : ∀ x, d ≤ w x)
    (floor : c < ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ x ∈ A, time x ≤ τ) :
    let W := fun x y => if time x ≤ time y then w y else 0
    let q := fun x => ∫ y, W x y ∂μ
    let D := A.indicator (fun _ => (1:ℝ))
    let V := fun (t : EuclideanSpace ℝ (Fin 2)) x => t 0*v 0 x+t 1*v 1 x
    let M := fun (t : EuclideanSpace ℝ (Fin 2)) x => t 0*m 0 x+t 1*m 1 x
    let ψ := fun t y => D y*(V t y-M t y)-
      ∫ x, (D x/q x)*(W x y*(V t y-M t x)) ∂μ
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let U := fun n ω (f : Fin n → ℝ) => (∑ i ∈ events n ω,
      (f i-(∑ j ∈ risk n ω i, w (X j ω)*f j)/(∑ j ∈ risk n ω i,w (X j ω))))/Real.sqrt n
    let pair := fun n ω => WithLp.toLp 2 ![U n ω (fun j => v 0 (X j ω)), U n ω (fun j => v 1 (X j ω))]
    (∀ j x, (∫ y, W x y*v j y ∂μ) = m j x*q x) →
    (∀ j, (∫ x, D x*(v j x-m j x) ∂μ) = 0) →
    (∀ t, Var[ψ t ∘ X 0;P] = t ⬝ᵥ S *ᵥ t) →
    (∀ n, AEMeasurable (pair n) P) →
    TendstoInDistribution pair atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  intro W q D V M ψ risk events U pair mean center cov mp
  apply coxJointGaussianScore P S psd events risk (fun _ ω j => w (X j ω))
    (fun _ ω j => v 0 (X j ω)) (fun _ ω j => v 1 (X j ω)) mp
  intro t
  have clt := observedCoxDirectionalGaussian P X mx ind μ law time w v m (t 0) (t 1) mt mw mv mm
    K L d c τ hk hl hd hc bw bv bm lower floor A ma horizon mean center
  rw [← cov t]
  apply clt.congr _ (.of_forall fun _ => rfl)
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  have scale (z : ℝ) : Real.sqrt n*(z/(n:ℝ)) = z/Real.sqrt n := by
    by_cases hn : n = 0
    · simp [hn]
    · have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      field_simp [pos.ne',(Real.sqrt_pos.mpr pos).ne']
      linear_combination z * Real.sq_sqrt pos.le
  dsimp only
  rw [scale]
  congr 1
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : X (i:Fin n) ω ∈ A
  · simp only [indicator_of_mem hi,one_mul,if_pos hi]
    have row := observedCoxRiskMoment n (fun j => time (X j ω)) (fun j => w (X j ω))
      (fun j => V t (X j ω)) i 1
    simpa only [pow_one,V,risk,ite_mul,zero_mul] using congrArg (fun z => V t (X i ω)-z) row
  · simp [hi]
end EconometricsGuide.ScoreCLT
open Matrix MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology Classical Matrix
namespace EconometricsGuide.ScoreCLT
/-- Joint almost-sure convergence of the full two-covariate Breslow
information matrix evaluated on the empirical event and risk sets. -/
theorem sampledCoxInformationMatrix {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (time w x y : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mx : Measurable x) (my : Measurable y)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let v : Fin 3 → T → ℝ := ![x,y,x+y]
    let p := fun h (k : ℕ) t => ∫ ω, if t ≤ time (X 0 ω) then w (X 0 ω)*(v h (X 0 ω))^k else 0 ∂P
    let J := fun h => ∫ ω, A.indicator (fun z => p h 2 (time z)/p h 0 (time z)-
      (p h 1 (time z)/p h 0 (time z))^2) (X 0 ω) ∂P
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let M := fun n ω i (f : T → ℝ) => (∑ j ∈ risk n ω i, w (X j ω)*f (X j ω))/(∑ j ∈ risk n ω i,w (X j ω))
    let Z : Fin 2 → T → ℝ := ![x,y]
    let C := (J 2-J 0-J 1)/2
    let info : Matrix (Fin 2) (Fin 2) ℝ := !![J 0,C; C,J 1]
    let sample := fun n ω => Matrix.of fun k l => (∑ i ∈ events n ω,
      (M n ω i (Z k*Z l)-M n ω i (Z k)*M n ω i (Z l)))/(n:ℝ)
    (∀ h k, k ≤ 2 → Integrable (fun ω => w (X 0 ω)*(v h (X 0 ω))^k) P) →
    (∀ h t, t ∈ S → 2*c ≤ p h 0 t) →
    (∀ h t, t ∈ S → |p h 1 t/p h 0 t| ≤ K ∧ |p h 2 t/p h 0 t| ≤ K^2) →
    ∀ᵐ ω ∂P, Tendsto (fun n => sample n ω) atTop (𝓝 info) := by
  intro v p J risk events M Z C info sample integ floor cap
  have mv (h : Fin 3) : Measurable (v h) := by fin_cases h <;> first | exact mx | exact my | exact mx.add my
  have diag h := observedRiskSetInformationLimit P X ind ident time w (v h) mt mw (mv h)
    S compact c K hc hk A ma horizon atom (integ h) (floor h) (cap h)
  have cross := observedCrossInformationLLN P X ind ident time w x y mt mw mx my S compact c K hc hk
    A ma horizon atom integ floor cap
  filter_upwards [diag 0,diag 1,cross] with ω d₀ d₁ dc
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro l
  have sym n : sample n ω 1 0 = sample n ω 0 1 := by
    change (∑ i ∈ events n ω, (M n ω i (y*x)-M n ω i y*M n ω i x))/(n:ℝ) = _
    rw [mul_comm y x]
    simp_rw [mul_comm (M n ω _ y) (M n ω _ x)]
    rfl
  fin_cases k <;> fin_cases l
  · change Tendsto (fun n => (∑ i ∈ events n ω, (M n ω i (x*x)-M n ω i x*M n ω i x))/(n:ℝ)) atTop (𝓝 (J 0))
    simpa only [M,risk,events,J,p,v,Matrix.cons_val_zero,Pi.mul_apply,pow_one,pow_two] using d₀
  · exact dc
  · change Tendsto (fun n => sample n ω 1 0) atTop (𝓝 C)
    exact dc.congr (fun n => (sym n).symm)
  · change Tendsto (fun n => (∑ i ∈ events n ω, (M n ω i (y*y)-M n ω i y*M n ω i y))/(n:ℝ)) atTop (𝓝 (J 1))
    simpa only [M,risk,events,J,p,v,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.mul_apply,pow_one,pow_two] using d₁
end EconometricsGuide.ScoreCLT
open Matrix MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology Classical Matrix ProbabilityTheory Matrix.Norms.Elementwise
namespace EconometricsGuide.ScoreCLT
/-- Joint asymptotic law of the two fitted Breslow coefficients from subject-level
sampling, score centering, identification and risk-moment conditions. -/
theorem sampledFittedCoxPairGaussian {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → T)
    (ind : iIndepFun X P)
    (mxs : ∀ i, Measurable (X i)) (μ : Measure T) [IsProbabilityMeasure μ]
    (laws : ∀ i, P.map (X i) = μ)
    (time w x y : T → ℝ) (mt : Measurable time) (mw : Measurable w)
    (mx : Measurable x) (my : Measurable y)
    (S : Set ℝ) (compact : IsCompact S) (c K : ℝ) (hc : 0 < c) (hk : 0 ≤ K)
    (A : Set T) (ma : MeasurableSet A) (horizon : ∀ z ∈ A, time z ∈ S)
    (η : T → ℝ) (hw : ∀ z, Real.exp (η z) = w z)
    (fit : ℕ → Ω → Fin 2 → ℝ) (β : Fin 2 → ℝ) (mf : ∀ n, AEMeasurable (fit n) P)
    (κ B L d τ : ℝ) (hκ : 0 < κ) (hB : 0 < B) (hL : 0 < L) (hd : 0 < d)
    (bw : ∀ z, |w z| ≤ B) (lower : ∀ z, d ≤ w z) (bx : ∀ z, |x z| ≤ K) (byy : ∀ z, |y z| ≤ K)
    (retained : c < ∫ z, (if τ ≤ time z then (1:ℝ) else 0) ∂μ) (endTime : ∀ z ∈ A, time z ≤ τ)
    (m : Fin 2 → T → ℝ) (mm : ∀ k, Measurable (m k)) (bm : ∀ k z, |m k z| ≤ L)
    (covMat : Matrix (Fin 2) (Fin 2) ℝ) (psd : covMat.PosSemidef)
    (atom : ∀ t, ∀ᵐ ω ∂P, time (X 0 ω) ≠ t) :
    let v : Fin 3 → T → ℝ := ![x,y,x+y]
    let p := fun h (k : ℕ) t => ∫ ω, if t ≤ time (X 0 ω) then w (X 0 ω)*(v h (X 0 ω))^k else 0 ∂P
    let J := fun h => ∫ ω, A.indicator (fun z => p h 2 (time z)/p h 0 (time z)-
      (p h 1 (time z)/p h 0 (time z))^2) (X 0 ω) ∂P
    let risk := fun n ω (i : Fin n) => univ.filter (fun j : Fin n => time (X i ω) ≤ time (X j ω))
    let events := fun (n : ℕ) ω => univ.filter (fun i : Fin n => X i ω ∈ A)
    let M := fun n ω i (f : T → ℝ) => (∑ j ∈ risk n ω i, w (X j ω)*f (X j ω))/(∑ j ∈ risk n ω i,w (X j ω))
    let Z : Fin 2 → T → ℝ := ![x,y]
    let C := (J 2-J 0-J 1)/2
    let info : Matrix (Fin 2) (Fin 2) ℝ := !![J 0,C; C,J 1]
    let sample := fun n ω => Matrix.of fun k l => (∑ i ∈ events n ω,
      (M n ω i (Z k*Z l)-M n ω i (Z k)*M n ω i (Z l)))/(n:ℝ)
    let a := fun n ω => fit n ω-β
    let wt := fun n ω (t : ℝ) (j : Fin n) => Real.exp (η (X j ω)+t*(a n ω 0*x (X j ω)+a n ω 1*y (X j ω)))
    let Mt := fun n ω i t (f : T → ℝ) => (∑ j ∈ risk n ω i, wt n ω t j*f (X j ω))/(∑ j ∈ risk n ω i,wt n ω t j)
    let score := fun n ω t k => ∑ i ∈ events n ω, (Z k (X i ω)-Mt n ω i t (Z k))
    let H := fun n ω => Matrix.of fun k l => (∫ t in (0:ℝ)..1, ∑ i ∈ events n ω,
      (Mt n ω i t (Z k*Z l)-Mt n ω i t (Z k)*Mt n ω i t (Z l)))/(n:ℝ)
    let W := fun u z => if time u ≤ time z then w z else 0
    let q := fun u => ∫ z, W u z ∂μ
    let D := A.indicator (fun _ => (1:ℝ))
    let proj := fun (t : EuclideanSpace ℝ (Fin 2)) (f : Fin 2 → T → ℝ) z => t 0*f 0 z+t 1*f 1 z
    let ψ := fun t z => D z*(proj t Z z-proj t m z)-
      ∫ u, (D u/q u)*(W u z*(proj t Z z-proj t m u)) ∂μ
    (∀ h k, k ≤ 2 → Integrable (fun ω => w (X 0 ω)*(v h (X 0 ω))^k) P) →
    (∀ h t, t ∈ S → 2*c ≤ p h 0 t) →
    (∀ h t, t ∈ S → |p h 1 t/p h 0 t| ≤ K ∧ |p h 2 t/p h 0 t| ≤ K^2) →

    (∀ h : Fin 3, h ≠ 2 → (∫ ω, A.indicator (fun z => v h z-p h 1 (time z)/p h 0 (time z)) (X 0 ω) ∂P) = 0) →
    (∀ r s : ℝ, |r|+|s| = 1 → κ ≤ r^2*J 0+2*r*s*C+s^2*J 1) →
    info.det ≠ 0 → (∀ k z, |Z k z| ≤ L) →
    (∀ k u, (∫ z, W u z*Z k z ∂μ) = m k u*q u) →
    (∀ k, (∫ z, D z*(Z k z-m k z) ∂μ) = 0) →
    (∀ t, Var[ψ t ∘ X 0;P] = t ⬝ᵥ covMat *ᵥ t) →
    (∀ n, ∀ᵐ ω ∂P, score n ω 1 = 0) →
    (∀ n : ℕ, AEMeasurable (fun ω => WithLp.toLp 2 ((Real.sqrt n)⁻¹ • score n ω 0)) P) →
    (∀ n k l, AEStronglyMeasurable (fun ω => sample n ω k l) P) →
    (∀ n k l, AEStronglyMeasurable (fun ω => H n ω k l) P) →
    (∀ n, AEStronglyMeasurable (fun ω => (H n ω)⁻¹) P) →
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (fit n ω-β)) atTop
      (fun z : EuclideanSpace ℝ (Fin 2) => info⁻¹ *ᵥ z.ofLp) (fun _ => P) (multivariateGaussian 0 covMat) := by
  intro v p J risk events M Z C info sample a wt Mt score H W q D proj ψ
    integ floor cap centered curvature rank bz mean center cov root ms mo mh mi
  have ident i : IdentDistrib (X i) (X 0) P P := ⟨(mxs i).aemeasurable,(mxs 0).aemeasurable,(laws i).trans (laws 0).symm⟩
  have pw i j (h : i ≠ j) := ind.indepFun h
  have mem n ω (i : Fin n) (_ : i ∈ events n ω) : i ∈ risk n ω i := by simp [risk]
  have zero n ω i f : Mt n ω i 0 f = M n ω i f := by simp [Mt,M,wt,hw]
  have cs := sampledCoxPairConsistency P X pw ident time w x y mt mw mx my S compact c K hc hk A ma horizon
    η hw (fun n ω => a n ω 0) (fun n ω => a n ω 1) κ hκ bx byy atom integ floor cap centered curvature
  have cons : TendstoInMeasure P fit atTop (fun _ => β) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (mf n).aestronglyMeasurable)
    have path := cs (by
      filter_upwards [ae_all_iff.mpr root] with ω roots
      apply Eventually.of_forall
      intro n
      have h₀ := congrFun (roots n) 0
      have h₁ := congrFun (roots n) 1
      simp only [score,Mt,wt,one_mul] at h₀ h₁
      exact ⟨by simpa [Z,events,risk] using congrArg (fun z : ℝ => z/(n:ℝ)) h₀, by simpa [Z,events,risk] using congrArg (fun z : ℝ => z/(n:ℝ)) h₁⟩)
    filter_upwards [path] with ω h
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ h
    intro n
    fin_cases k <;> simp [Real.dist_eq,a,abs_nonneg]
  have joint := sampledCoxInformationMatrix P X pw ident time w x y mt mw mx my S compact c K hc hk
    A ma horizon atom integ floor cap
  have mz k : Measurable (Z k) := by fin_cases k <;> first | exact mx | exact my
  let raw := fun n ω k => (∑ i ∈ events n ω, (Z k (X i ω)-M n ω i (Z k)))/Real.sqrt n
  let pair := fun n ω => WithLp.toLp 2 ![raw n ω 0,raw n ω 1]
  have eqp n ω : pair n ω = WithLp.toLp 2 ((Real.sqrt n)⁻¹ • score n ω 0) := by
    ext k
    fin_cases k <;> simp [pair,raw,score,zero,div_eq_mul_inv,mul_comm]
  have gauss := sampledCoxJointGaussianScore P X mxs ind μ laws time w Z m covMat psd mt mw mz mm B L d c τ
    hB hL hd hc bw bz bm lower retained A ma endTime mean center cov
    (show ∀ n, AEMeasurable (pair n) P by intro n; exact (ms n).congr (.of_forall fun ω => (eqp n ω).symm))
  have scorelaw := gauss.continuous_comp (g := fun v => v.ofLp) (by fun_prop)
  apply consistentCoxPairLimit P (multivariateGaussian 0 covMat) (fun z => z.ofLp) events risk mem
    (fun _ ω j => η (X j ω)) (fun _ ω k j => Z k (X j ω)) fit β mf info rank K hk
    (fun n ω k j => by fin_cases k <;> first | exact bx _ | exact byy _) cons root _ _ mh mi
  · apply scorelaw.congr _ (.of_forall fun _ => rfl)
    intro n
    exact .of_forall fun ω => congrArg (fun v => v.ofLp) (eqp n ω)
  · intro k l
    have lln := tendstoInMeasure_of_tendsto_ae (fun n => mo n k l)
      (joint.mono fun ω h => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h k) l)
    convert lln using 1
    funext n ω
    simp only [sample,M,zero_mul,add_zero,hw,Pi.mul_apply,Matrix.of_apply]
end EconometricsGuide.ScoreCLT
