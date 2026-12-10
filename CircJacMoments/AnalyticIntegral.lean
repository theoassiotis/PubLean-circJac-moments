module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! Holomorphic integration of a bounded exponential tilt on a half-plane. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircJacMoments

private theorem norm_exp_mul_nonpos {z : ℂ} (hz : 0 ≤ z.re) {a : ℝ} (ha : a ≤ 0) :
    ‖Complex.exp (z * (a : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hz ha

private theorem abs_mul_exp_nonpos_le {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ≤ 0) :
    |a| * Real.exp (ρ * a) ≤ ρ⁻¹ := by
  have h := Real.add_one_le_exp (ρ * -a)
  have hexp : ρ * -a ≤ Real.exp (ρ * -a) := by linarith
  have hp := Real.exp_pos (ρ * -a)
  rw [abs_of_nonpos ha, show ρ * a = -(ρ * -a) by ring, Real.exp_neg, ← div_eq_mul_inv,
    ← one_div]
  apply (div_le_div_iff₀ hp hρ).mpr
  simpa only [mul_comm (-a) ρ, one_mul] using hexp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} {L : Ω → ℝ}

theorem integrable_mul_exp_of_nonpos (hf : Integrable f μ) (hL : Measurable L)
    (hLnonpos : ∀ a, L a ≤ 0) {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun a => f a * Complex.exp (z * (L a : ℂ))) μ := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop)) ?_
  refine ae_of_all _ fun a => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_mul_nonpos hz (hLnonpos a))

theorem continuousOn_integral_mul_exp_of_nonpos (hf : Integrable f μ) (hL : Measurable L)
    (hLnonpos : ∀ a, L a ≤ 0) :
    ContinuousOn (fun z : ℂ => ∫ a, f a * Complex.exp (z * (L a : ℂ)) ∂μ) {z | 0 ≤ z.re} := by
  intro z hz
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun a => ‖f a‖)
  · exact Eventually.of_forall fun w => hf.aestronglyMeasurable.mul (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact ae_of_all _ fun a => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_mul_nonpos hw (hLnonpos a))
  · exact hf.norm
  · exact ae_of_all _ fun a => (show Continuous (fun w : ℂ => f a * Complex.exp (w * (L a : ℂ))) by
      fun_prop).continuousWithinAt

theorem differentiableAt_integral_mul_exp_of_nonpos (hf : Integrable f μ) (hL : Measurable L)
    (hLnonpos : ∀ a, L a ≤ 0) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => ∫ a, f a * Complex.exp (w * (L a : ℂ)) ∂μ) z := by
  let ρ := z.re / 2
  let U := {w : ℂ | ρ < w.re}
  let F (w : ℂ) (a : Ω) := f a * Complex.exp (w * (L a : ℂ))
  let F' (w : ℂ) (a : Ω) := f a * (L a : ℂ) * Complex.exp (w * (L a : ℂ))
  have hρ : 0 < ρ := half_pos hz
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun a => ‖f a‖ * ρ⁻¹) hU ?_ (integrable_mul_exp_of_nonpos hf hL hLnonpos hz.le)
    ?_ ?_ (hf.norm.mul_const _) ?_).2.differentiableAt
  · exact Eventually.of_forall fun w => hf.aestronglyMeasurable.mul (by fun_prop)
  · exact (hf.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)
  · exact ae_of_all _ fun a w hw => by
      have hw' : ρ < w.re := hw
      have hExp : Real.exp (w.re * L a) ≤ Real.exp (ρ * L a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hw'.le (hLnonpos a))
      simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc
        _ = ‖f a‖ * (|L a| * Real.exp (w.re * L a)) := mul_assoc _ _ _
        _ ≤ ‖f a‖ * (|L a| * Real.exp (ρ * L a)) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (abs_mul_exp_nonpos_le hρ (hLnonpos a)) (norm_nonneg _)
  · exact ae_of_all _ fun a w _ => by
      have hd := ((hasDerivAt_id w).mul_const (L a : ℂ)).cexp.const_mul (f a)
      apply hd.congr_deriv
      simp [F']
      ring

theorem eqOn_halfPlane_of_eqOn_real (a : ℝ) {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, a < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, a < z.re → DifferentiableAt ℂ g z)
    (hreal : ∀ t : ℝ, a < t → f (t : ℂ) = g (t : ℂ)) : EqOn f g {z : ℂ | a < z.re} := by
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf' : AnalyticOnNhd ℂ f {z : ℂ | a < z.re} := DifferentiableOn.analyticOnNhd
    (fun z hz => (hf z hz).differentiableWithinAt) hopen
  have hg' : AnalyticOnNhd ℂ g {z : ℂ | a < z.re} := DifferentiableOn.analyticOnNhd
    (fun z hz => (hg z hz).differentiableWithinAt) hopen
  let t : ℝ := a + 1
  have ht : a < t := lt_add_of_pos_right _ zero_lt_one
  have hT : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt, ?_⟩
    apply eventually_nhdsWithin_iff.mpr
    exact Eventually.of_forall fun x hs => (show (x : ℂ) ≠ (t : ℂ) from
      fun he => hs (Set.mem_singleton_iff.mpr (Complex.ofReal_injective he)))
  refine hf'.eqOn_of_preconnected_of_frequently_eq hg' (convex_halfSpace_re_gt a).isPreconnected
    (z₀ := (t : ℂ)) (by simpa using ht) (hT.frequently ?_)
  exact ((eventually_gt_nhds ht).mono hreal |>.filter_mono nhdsWithin_le_nhds).frequently

end CircJacMoments
