module

public import CircJacMoments.MorrisIncrement
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A remainder estimate for the compensated Euler kernel. -/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace CircJacMoments

private theorem log_one_add_sub_isBigO :
    (fun y : ℝ => Real.log (1 + y) - y) =O[𝓝 0] (fun y => y ^ 2) := by
  rw [isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [eventually_norm_sub_lt (0 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))] with y hy
  simp only [sub_zero, Real.norm_eq_abs] at hy
  have hn : |-y| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hn 1
  simp only [Finset.sum_range_one, zero_add, pow_one, abs_neg, sub_eq_add_neg] at h
  simp only [Real.norm_eq_abs, abs_pow]
  calc
    _ ≤ |y| ^ 2 / (1 - |y|) := by simpa [sub_eq_add_neg, add_comm] using h
    _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg |y|]

/-- After cancellation, the Euler kernel has the uniform expansion
`(s² + 2s Re δ)/u² + O(u⁻³)` at positive infinity. -/
theorem morrisLogKernel_sub_isBigO (δ : ℂ) (s : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    (fun u : ℝ => morrisLogKernel δ s u - (s ^ 2 + 2 * s * δ.re) / u ^ 2) =O[atTop]
      (fun u => (u ^ 3)⁻¹) := by
  let d := s ^ 2 + 2 * s * δ.re
  let e := 2 * s * (δ.re ^ 2 - δ.im ^ 2) + 2 * δ.re * s ^ 2
  let f : ℝ → ℝ := fun y => (d + e * y) /
    ((1 + (2 * δ.re + 2 * s) * y) * ((1 + δ.re * y) ^ 2 + (δ.im * y) ^ 2))
  let x : ℝ → ℝ := fun y => y ^ 2 * f y
  have hf : DifferentiableAt ℝ f 0 := by
    unfold f
    apply DifferentiableAt.div <;> first | fun_prop | norm_num
  have hf0 : f 0 = d := by simp [f]
  have hx0 : x 0 = 0 := by simp [x]
  have hxt : Tendsto x (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt x 0 :=
      (show ContinuousAt (fun y : ℝ => y ^ 2) 0 from continuousAt_id.pow 2).mul hf.continuousAt
    simpa only [hx0] using hc.tendsto
  have hsub : (fun y => f y - d) =O[𝓝 (0 : ℝ)] (fun y : ℝ => y) := by
    simpa only [hf0, sub_zero] using hf.isBigO_sub
  have hpow : (fun y : ℝ => y ^ 2) =O[𝓝 0] fun y => y ^ 2 := isBigO_refl _ _
  have hrat : (fun y => x y - d * y ^ 2) =O[𝓝 (0 : ℝ)] fun y => y ^ 3 := by
    refine (hpow.mul hsub).congr (fun y => ?_) (fun y => by simp [pow_succ])
    simp only [x, mul_sub]
    ring
  have hfBound : f =O[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨‖d‖ + 1, ?_⟩
    have ht := hf.continuousAt.tendsto.norm
    rw [hf0] at ht
    simpa only [norm_one, mul_one] using
      (ht.eventually_lt_const (by linarith : ‖d‖ < ‖d‖ + 1)).mono fun _ h => h.le
  have hx : x =O[𝓝 (0 : ℝ)] (fun y => y ^ 2) := by
    simpa only [x, mul_one] using hpow.mul hfBound
  have hfour : (fun y : ℝ => y ^ 4) =O[𝓝 0] (fun y => y ^ 3) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_norm_sub_lt (0 : ℝ) zero_lt_one] with y hy
    simp only [sub_zero] at hy
    rw [one_mul, norm_pow, norm_pow, show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hy.le
  have hlog := ((log_one_add_sub_isBigO.comp_tendsto hxt).trans
    (by simpa only [← pow_mul] using hx.pow 2 : (fun y => x y ^ 2) =O[𝓝 (0 : ℝ)]
      (fun y => y ^ 4))).trans hfour
  have hnear : (fun y => Real.log (1 + x y) - d * y ^ 2) =O[𝓝 (0 : ℝ)] fun y => y ^ 3 := by
    refine (hlog.add hrat).congr_left fun y => ?_
    simp only [Function.comp_apply]
    ring
  have htop := hnear.comp_tendsto (tendsto_inv_atTop_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0))
  refine htop.congr' ?_ (Filter.Eventually.of_forall fun u => inv_pow u 3)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hun : u ≠ 0 := by linarith
  have hsquare : 0 < (u + δ.re) ^ 2 + δ.im ^ 2 := by
    exact add_pos_of_pos_of_nonneg (pow_pos (by linarith) _) (sq_nonneg _)
  have hlinear : 0 < u + 2 * δ.re + 2 * s := by linarith
  have hq : (1 + (2 * δ.re + 2 * s) * u⁻¹) * ((1 + δ.re * u⁻¹) ^ 2 + (δ.im * u⁻¹) ^ 2) =
      ((u + 2 * δ.re + 2 * s) * ((u + δ.re) ^ 2 + δ.im ^ 2)) / u ^ 3 := by
    field_simp [hun]
    ring
  have hex : x u⁻¹ = (d * u + e) / ((u + 2 * δ.re + 2 * s) * ((u + δ.re) ^ 2 + δ.im ^ 2)) := by
    dsimp only [x, f]
    rw [hq]
    field_simp [hun, hlinear.ne', hsquare.ne']
  simp only [Function.comp_apply]
  rw [hex, inv_pow, ← div_eq_mul_inv, morrisLogKernel_eq_log_one_add δ s u hu hδ hτ]
  congr 2
  dsimp [d, e]
  ring

end CircJacMoments
