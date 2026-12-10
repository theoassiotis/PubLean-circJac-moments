module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Binet's formula for log-Gamma differences.
The real kernel estimates and Bohr–Mollerup proof are ported from
`SineBetaMom.SpecialYAnalytic` and `SineBetaMom.RealGammaBinet`, with the current Mathlib interfaces.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircJacMoments

noncomputable section

private def realStirlingMain (x : ℝ) : ℝ := (x - 1 / 2) * Real.log x - x

noncomputable def binetKernel (x : ℝ) : ℝ :=
  1/(2*x) - 1/x^2 + 1/(x*(Real.exp x-1))

theorem abs_binetKernel_le {x : ℝ} (hx : 0 < x) : |binetKernel x| ≤ 3 := by
  have hEx : x ≤ Real.exp x-1 := by linarith only [Real.add_one_le_exp x]
  have hp : 0 < Real.exp x-1 := hx.trans_le hEx
  by_cases h1 : x ≤ 1
  · let E := Real.exp x - (1+x+x^2/2)
    have hE' := Real.exp_bound (n := 3) (x := x) (by simpa only [abs_of_pos hx] using h1) (by decide)
    norm_num [Finset.sum_range_succ, abs_of_pos hx] at hE'
    have hE : |E| ≤ x^3 := by
      change |Real.exp x - (1+x+x^2/2)| ≤ _
      refine hE'.trans ?_
      exact mul_le_of_le_one_right (pow_nonneg hx.le _) (by norm_num)
    have hB : binetKernel x = (x^3/4+(x/2-1)*E)/(x^2*(Real.exp x-1)) := by
      unfold binetKernel
      dsimp [E]
      field_simp [hx.ne',hp.ne']
      ring
    have hc : |x/2-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hNum : |x^3/4+(x/2-1)*E| ≤ 2*x^3 := by
      calc
        _ ≤ |x^3/4| + |(x/2-1)*E| := abs_add_le ..
        _ ≤ x^3/4 + x^3 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ x^3/4), abs_mul]
          exact add_le_add le_rfl ((mul_le_mul hc hE (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        _ ≤ _ := by linarith only [pow_nonneg hx.le 3]
    rw [hB, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hx) hp)]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hx) hp)).mpr
    have hd : x^3 ≤ x^2*(Real.exp x-1) := by
      rw [show x^3 = x^2*x by ring]
      exact mul_le_mul_of_nonneg_left hEx (sq_nonneg _)
    linarith only [hNum, hd, pow_nonneg hx.le 3]
  · have hx1 : 1 ≤ x := (lt_of_not_ge h1).le
    have hx2 : 1 ≤ x^2 := by nlinarith only [hx1, sq_nonneg (x-1)]
    have hR : 1 ≤ x*(Real.exp x-1) := by
      apply le_trans hx2
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hEx hx.le
    unfold binetKernel
    calc
      _ ≤ |1/(2*x) - 1/x^2| + |1/(x*(Real.exp x-1))| := abs_add_le ..
      _ ≤ |1/(2*x)| + |1/x^2| + |1/(x*(Real.exp x-1))| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 1/(2*x)), abs_of_nonneg (by positivity : 0 ≤ 1/x^2),
          abs_of_nonneg (by positivity : 0 ≤ 1/(x*(Real.exp x-1)))]
        have he1 := (div_le_one (by positivity : 0 < 2*x)).mpr (by linarith : 1 ≤ 2*x)
        have he2 := (div_le_one (by positivity : 0 < x^2)).mpr hx2
        have he3 := (div_le_one (mul_pos hx hp)).mpr hR
        linarith only [he1,he2,he3]

private theorem binetKernel_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ binetKernel t := by
  let g (x : ℝ) := (x-2)*Real.exp x+x+2
  have hD (x : ℝ) : HasDerivAt g ((x-1)*Real.exp x+1) x := by
    have h := (((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x) |>.add_const 2
    exact h.congr_deriv (by dsimp; ring)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hD x).deriv]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      nlinarith only [h]
  have hg : 0 ≤ g t := by
    have h := hmono (self_mem_Ici (a := (0:ℝ))) ht.le ht.le
    simpa [g] using h
  have hp : 0 < Real.exp t-1 := by have := Real.add_one_le_exp t; linarith
  have he : binetKernel t = g t/(2*t^2*(Real.exp t-1)) := by
    unfold binetKernel
    dsimp [g]
    field_simp [ht.ne', hp.ne']
    ring
  rw [he]
  positivity

private noncomputable def binetCorrection (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), binetKernel t * Real.exp (-x*t)

private theorem integrableOn_binetCorrection {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => binetKernel t * Real.exp (-x*t)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).const_mul 3).mono'
    (by unfold binetKernel; fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_binetKernel_le ht) (Real.exp_pos _).le

theorem integrableOn_binetKernel_exp_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t => binetKernel t * (Real.exp (-y*t)-Real.exp (-x*t))) (Ioi 0) := by
  simp only [mul_sub]
  exact (integrableOn_binetCorrection hy).sub (integrableOn_binetCorrection hx)

private theorem convexOn_binetCorrection : ConvexOn ℝ (Ioi 0) binetCorrection := by
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : 0 < a*x+b*y := by
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · have ha' : a = 0 := le_antisymm (le_of_not_gt h) ha
      rw [ha', zero_add] at hab
      simpa [ha', hab] using hy
  simp only [smul_eq_mul, binetCorrection]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_binetCorrection hx).const_mul a)
      ((integrableOn_binetCorrection hy).const_mul b)]
  refine setIntegral_mono_on (integrableOn_binetCorrection hxy)
    (((integrableOn_binetCorrection hx).const_mul a).add
      ((integrableOn_binetCorrection hy).const_mul b)) measurableSet_Ioi fun t ht => ?_
  have h := convexOn_exp.2 (x := -x*t) (y := -y*t) trivial trivial ha hb hab
  simp only [smul_eq_mul] at h
  rw [show -(a*x+b*y)*t = a*(-x*t)+b*(-y*t) by ring]
  calc
    _ ≤ binetKernel t * (a*Real.exp (-x*t)+b*Real.exp (-y*t)) :=
      mul_le_mul_of_nonneg_left h (binetKernel_nonneg ht)
    _ = _ := by ring

private theorem binetKernel_mul_one_sub_exp {t : ℝ} (ht : 0 < t) :
    binetKernel t * (1-Real.exp (-t)) =
      ∫ u in Ioc (0 : ℝ) 1, (1/2-u)*Real.exp (-u*t) := by
  have hp : 0 < Real.exp t-1 := by have := Real.add_one_le_exp t; linarith
  let F (u : ℝ) := Real.exp (-u*t)*((u-1/2)/t+1/t^2)
  have hD (u : ℝ) : HasDerivAt F ((1/2-u)*Real.exp (-u*t)) u := by
    have h := (((hasDerivAt_id u).neg.mul_const t).exp).mul
      ((((hasDerivAt_id u).sub_const (1/2)).div_const t).add_const (1/t^2))
    exact h.congr_deriv (by dsimp; field_simp [ht.ne']; ring)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) (by
      apply Continuous.intervalIntegrable
      fun_prop)]
  unfold binetKernel
  dsimp [F]
  simp only [neg_zero, zero_mul, Real.exp_zero, neg_mul, one_mul]
  rw [Real.exp_neg]
  field_simp [ht.ne', hp.ne', (Real.exp_pos t).ne']
  ring

private theorem binetCorrection_sub_succ {x : ℝ} (hx : 0 < x) :
    binetCorrection x - binetCorrection (x+1) =
      (x+1/2)*(Real.log (x+1)-Real.log x)-1 := by
  let f (t u : ℝ) := (1/2-u)*Real.exp (-(x+u)*t)
  have hfM : Measurable (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hF : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).mul_prod
      (integrable_const (1:ℝ) (μ := ν))).mono' hfM.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hfM.norm (by fun_prop))).mpr
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    change ‖(1/2-u)*Real.exp (-(x+u)*t)‖ ≤ Real.exp (-x*t)*1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    have hu' : |1/2-u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have ht' : Real.exp (-(x+u)*t) ≤ Real.exp (-x*t) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hu.1.le (show 0 ≤ t from ht.le)])
    simpa only [one_mul] using mul_le_mul hu' ht' (Real.exp_pos _).le zero_le_one
  have hSwap : binetCorrection x - binetCorrection (x+1) =
      ∫ u in Ioc (0 : ℝ) 1, (1/2-u)/(x+u) := by
    unfold binetCorrection
    rw [← integral_sub (integrableOn_binetCorrection hx)
      (integrableOn_binetCorrection (by positivity : 0 < x+1))]
    calc
      _ = ∫ t in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, f t u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have he (u : ℝ) : f t u = Real.exp (-x*t)*((1/2-u)*Real.exp (-u*t)) := by
          unfold f
          rw [show -(x+u)*t = -x*t + -u*t by ring, Real.exp_add]
          ring
        simp_rw [he, integral_const_mul, ← binetKernel_mul_one_sub_exp ht]
        rw [show -(x+1)*t = -x*t + -t by ring, Real.exp_add]
        ring
      _ = ∫ u in Ioc (0 : ℝ) 1, ∫ t in Ioi (0 : ℝ), f t u := integral_integral_swap hF
      _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hp : 0 < x+u := add_pos hx hu.1
        unfold f
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hp) 0]
        simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, neg_inv, neg_mul, one_mul, neg_neg]
  rw [hSwap, ← intervalIntegral.integral_of_le zero_le_one]
  let F (u : ℝ) := (x+1/2)*Real.log (x+u)-u
  have hD (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt F ((1/2-u)/(x+u)) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hp : 0 < x+u := add_pos_of_pos_of_nonneg hx hu.1
    have h := ((((hasDerivAt_id u).const_add x).log hp.ne').const_mul (x+1/2)).sub (hasDerivAt_id u)
    exact h.congr_deriv (by dsimp; field_simp [hp.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD]
  · dsimp [F]
    rw [add_zero]
    ring
  · apply ContinuousOn.intervalIntegrable
    apply (continuous_const.sub continuous_id').continuousOn.div
      (continuous_const.add continuous_id').continuousOn
    rw [uIcc_of_le zero_le_one]
    exact fun u hu => (add_pos_of_pos_of_nonneg hx hu.1).ne'

private theorem convexOn_realStirlingMain : ConvexOn ℝ (Ioi 0) realStirlingMain := by
  have h₁ := Real.convexOn_mul_log.subset (Ioi_subset_Ici_self : Ioi (0:ℝ) ⊆ Ici 0) (convex_Ioi _)
  have h₂ := ConcaveOn.smul (show 0 ≤ (1:ℝ)/2 by norm_num)
    strictConcaveOn_log_Ioi.concaveOn
  have h₃ := concaveOn_id (convex_Ioi (𝕜 := ℝ) (0:ℝ))
  have h := (h₁.sub h₂).sub h₃
  convert h using 1
  funext x
  simp only [realStirlingMain, Pi.sub_apply, smul_eq_mul, id_eq]
  ring

private theorem realStirlingMain_add_binetCorrection_succ {x : ℝ} (hx : 0 < x) :
    realStirlingMain (x+1) + binetCorrection (x+1) =
      realStirlingMain x + binetCorrection x + Real.log x := by
  have h := binetCorrection_sub_succ hx
  unfold realStirlingMain
  linear_combination -h

/-- Binet's formula for a difference of real log Gamma values. The additive
normalization disappears. It follows from convexity and the Gamma recurrence. -/
private theorem log_gamma_sub_eq_realStirlingMain_binet {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (Real.Gamma y) - Real.log (Real.Gamma x) =
      realStirlingMain y - realStirlingMain x +
        ∫ t in Ioi (0 : ℝ), binetKernel t * (Real.exp (-y*t)-Real.exp (-x*t)) := by
  let F (v : ℝ) := realStirlingMain v + binetCorrection v
  let G (v : ℝ) := Real.exp (F v-F 1)
  have hLog : Real.log ∘ G = fun v => F v-F 1 := by ext v; simp [G]
  have hC : ConvexOn ℝ (Ioi 0) (Real.log ∘ G) := by
    rw [hLog]
    simp only [sub_eq_add_neg]
    exact (convexOn_realStirlingMain.add convexOn_binetCorrection).add_const (-F 1)
  have hG := Real.eq_Gamma_of_log_convex hC
    (fun {v} hv => by
      unfold G
      rw [show F (v+1) = F v + Real.log v from realStirlingMain_add_binetCorrection_succ hv,
        show F v + Real.log v - F 1 = Real.log v + (F v - F 1) by ring,
        Real.exp_add, Real.exp_log hv])
    (fun _ => Real.exp_pos _) (by simp [G])
  rw [← hG (show x ∈ Ioi 0 from hx), ← hG (show y ∈ Ioi 0 from hy)]
  simp only [G, Real.log_exp, F, binetCorrection, mul_sub]
  rw [integral_sub (integrableOn_binetCorrection hy) (integrableOn_binetCorrection hx)]
  ring

def binetStirlingMain (z : ℂ) : ℂ := (z - 1 / 2) * Complex.log z - z

def binetCorrectionComplex (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (binetKernel t : ℂ) * Complex.exp (-(z * (t : ℂ)))

theorem integrableOn_binetCorrectionComplex {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (binetKernel t : ℂ) * Complex.exp (-(z * (t : ℂ)))) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).const_mul 3).mono'
    (by unfold binetKernel; fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
  exact mul_le_mul_of_nonneg_right (abs_binetKernel_le ht) (Real.exp_pos _).le

private theorem differentiableAt_binetCorrectionComplex {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ binetCorrectionComplex z := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (w : ℂ) (t : ℝ) := (binetKernel t : ℂ) * Complex.exp (-(w * (t : ℂ)))
  let F' (w : ℂ) (t : ℝ) := (binetKernel t : ℂ) *
    (-(t : ℂ) * Complex.exp (-(w * (t : ℂ))))
  let ρ := z.re / 2
  let U := {w : ℂ | ρ < w.re}
  have hρ : 0 < ρ := half_pos hz
  have hU : U ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  have hint : Integrable (fun t : ℝ => 3 * (t * Real.exp (-(ρ * t)))) μ := by
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := ρ)
      (by norm_num) one_pos hρ
    simpa only [μ, Real.rpow_one, neg_mul] using H.const_mul 3
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    hU (Eventually.of_forall fun w => ?_) (integrableOn_binetCorrectionComplex hz) ?_ ?_ hint ?_).2.differentiableAt
  · apply Measurable.aestronglyMeasurable
    unfold F binetKernel
    fun_prop
  · apply Measurable.aestronglyMeasurable
    unfold F' binetKernel
    fun_prop
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht w hw => ?_
    have ht' : 0 < t := ht
    have hw' : ρ < w.re := hw
    have hExp : Real.exp (-(w.re * t)) ≤ Real.exp (-(ρ * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw'.le ht'.le))
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht',
      Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    gcongr
    exact abs_binetKernel_le ht
  · exact ae_of_all _ fun t w _ => by
      have h := ((((hasDerivAt_id w).mul_const (t : ℂ)).neg).cexp).const_mul (binetKernel t : ℂ)
      simpa only [id_eq, one_mul, F, F', Pi.neg_apply, mul_comm (Complex.exp _) (-(t : ℂ))] using h

private theorem binetStirlingMain_ofReal {x : ℝ} (hx : 0 < x) :
    binetStirlingMain (x : ℂ) = (realStirlingMain x : ℂ) := by
  simp only [binetStirlingMain, realStirlingMain, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_log hx.le]

private theorem binetCorrectionComplex_ofReal (x : ℝ) :
    binetCorrectionComplex (x : ℂ) = (binetCorrection x : ℂ) := by
  unfold binetCorrectionComplex binetCorrection
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, integral_complex_ofReal, neg_mul]

private theorem gamma_eq_exp_binet {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z = Complex.exp (binetStirlingMain z + binetCorrectionComplex z -
      (binetStirlingMain 1 + binetCorrectionComplex 1)) := by
  let U := {w : ℂ | 0 < w.re}
  let G (w : ℂ) := Complex.exp (binetStirlingMain w + binetCorrectionComplex w -
      (binetStirlingMain 1 + binetCorrectionComplex 1))
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro w hw
    have hw' : 0 < w.re := hw
    have hS : DifferentiableAt ℂ binetStirlingMain w := by
      unfold binetStirlingMain
      exact ((differentiableAt_id.sub_const _).mul
        (analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hw'))).differentiableAt).sub
          differentiableAt_id
    exact (((hS.add (differentiableAt_binetCorrectionComplex hw')).sub_const _).cexp).differentiableWithinAt
  have hΓ : AnalyticOnNhd ℂ Complex.Gamma U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro w hw
    exact (Complex.differentiableAt_Gamma w fun n hn => by
      have hp : 0 < w.re := hw
      have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      rw [hn, Complex.neg_re, Complex.natCast_re] at hp
      linarith).differentiableWithinAt
  have hT : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => Complex.ofReal_ne_one.mpr ht)⟩
  have hreal (x : ℝ) (hx : 0 < x) : Complex.Gamma (x : ℂ) = G (x : ℂ) := by
    have h := log_gamma_sub_eq_realStirlingMain_binet one_pos hx
    simp only [Real.Gamma_one, Real.log_one, sub_zero, mul_sub] at h
    rw [integral_sub (integrableOn_binetCorrection hx) (integrableOn_binetCorrection one_pos)] at h
    change Real.log (Real.Gamma x) = realStirlingMain x - realStirlingMain 1 +
      (binetCorrection x - binetCorrection 1) at h
    unfold G
    rw [← Complex.ofReal_one, Complex.Gamma_ofReal, binetStirlingMain_ofReal hx,
      binetStirlingMain_ofReal one_pos, binetCorrectionComplex_ofReal, binetCorrectionComplex_ofReal,
      ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_exp]
    congr 1
    rw [← Real.exp_log (Real.Gamma_pos_of_pos hx)]
    congr 1
    linarith
  refine hΓ.eqOn_of_preconnected_of_frequently_eq hG (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 1) (by change 0 < (1 : ℂ).re; simp) (hT.frequently ?_) hz
  exact ((eventually_gt_nhds zero_lt_one).mono hreal |>.filter_mono nhdsWithin_le_nhds).frequently

/-- Binet's formula for differences of log Gamma moduli on the right half-plane. -/
theorem log_norm_gamma_sub_eq_binet {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Real.log ‖Complex.Gamma y‖ - Real.log ‖Complex.Gamma x‖ =
      (binetStirlingMain y - binetStirlingMain x +
        ∫ t in Ioi (0 : ℝ), (binetKernel t : ℂ) *
          (Complex.exp (-(y * (t : ℂ))) - Complex.exp (-(x * (t : ℂ))))).re := by
  rw [gamma_eq_exp_binet hy, gamma_eq_exp_binet hx, Complex.norm_exp, Complex.norm_exp,
    Real.log_exp, Real.log_exp]
  simp only [mul_sub, integral_sub (integrableOn_binetCorrectionComplex hy)
    (integrableOn_binetCorrectionComplex hx)]
  change _ = (binetStirlingMain y - binetStirlingMain x +
    (binetCorrectionComplex y - binetCorrectionComplex x)).re
  simp only [Complex.sub_re, Complex.add_re]
  ring

end

end CircJacMoments
