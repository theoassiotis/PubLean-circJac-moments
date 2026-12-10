module

public import CircJacMoments.AnalyticIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The Gamma Laplace integral on the full open right half-plane. -/

@[expose] public section

open Complex MeasureTheory Set
open scoped Topology

namespace CircJacMoments

private theorem integrableOn_gammaLaplace_realRate {a : ℂ} (ha : 0 < a.re) {b : ℝ}
    (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * exp (-(b * (x : ℂ)))) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => x ^ (a.re - 1) * Real.exp (-(b * x))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a.re - 1) (b := b)
        (by linarith : -1 < a.re - 1) one_pos hb)
  refine h.mono' ?_ ?_
  · refine (measurable_ofReal.pow_const _).aestronglyMeasurable.mul ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_exp]
    simp [mul_re]

/-- Euler's Gamma integral with complex rate of positive real part. -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_complexRate {a z : ℂ} (ha : 0 < a.re)
    (hz : 0 < z.re) :
    ∫ (x : ℝ) in Ioi 0, (x : ℂ) ^ (a - 1) * exp (-(z * x)) = z ^ (-a) * Gamma a := by
  let F (w : ℂ) := ∫ (x : ℝ) in Ioi 0, (x : ℂ) ^ (a - 1) * exp (-(w * x))
  let G (w : ℂ) := w ^ (-a) * Gamma a
  have hF (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ F w := by
    let b : ℝ := w.re / 2
    have hb : 0 < b := half_pos hw
    let f (x : ℝ) := (x : ℂ) ^ (a - 1) * exp (-(b * (x : ℂ)))
    let L (x : ℝ) := -(max x 0)
    have hL : Measurable L := by fun_prop
    have hf := integrableOn_gammaLaplace_realRate ha hb
    have hshift : 0 < (w - (b : ℂ)).re := by
      simp only [sub_re, ofReal_re, b]
      linarith
    have hd := differentiableAt_integral_mul_exp_of_nonpos (f := f) (L := L)
      hf hL (fun x => neg_nonpos.mpr (le_max_right x 0)) hshift
    have hc := hd.comp w (differentiableAt_id.sub_const (b : ℂ))
    convert hc using 1
    ext v
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := hx
    simp only [f, L, id_eq, max_eq_left hx'.le, ofReal_neg, mul_assoc, ← exp_add]
    congr 2
    ring
  have hG (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ G w :=
    (differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (Or.inl hw))).mul_const _
  refine eqOn_halfPlane_of_eqOn_real 0 hF hG ?_ hz
  intro r hr
  dsimp only [F, G]
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr, one_div,
    inv_cpow_ofReal_nonneg hr.le, cpow_neg]

end CircJacMoments
