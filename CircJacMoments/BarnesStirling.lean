module

public import CircJacMoments.Targets
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.PSeries
import OrbitalBeta.Foundations.CharacteristicProducts

/-! The complex-shift Stirling main term in Dal Borgo–Hovhannisyan–Rouault,
Theorem 5.1. This adapts the checked real-shift proof in
`SineBetaMom.GammaShiftMainTerm`. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology BigOperators

namespace CircJacMoments

private theorem summable_inverse_square_shift :
    Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
  have h : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem summable_logGammaOneAdd_terms (u : ℂ) :
    Summable (fun j : ℕ => u / ((j : ℂ) + 1) - Complex.log (1 + u / ((j : ℂ) + 1))) := by
  apply OrbitalBeta.Foundations.summable_centered_complexLog
  convert summable_inverse_square_shift.mul_left (‖u‖ ^ 2) using 1
  funext j
  have hk : 0 ≤ (j : ℝ) + 1 := by positivity
  rw [norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_of_nonneg hk, div_pow, div_eq_mul_one_div]

theorem summable_logBarnesGOneAdd_terms (u : ℂ) :
    Summable (fun j : ℕ => ((j : ℂ) + 1) * Complex.log (1 + u / ((j : ℂ) + 1)) -
      u + u ^ 2 / (2 * ((j : ℂ) + 1))) := by
  apply (summable_inverse_square_shift.mul_left (2 * ‖u‖ ^ 3)).of_norm_bounded_eventually_nat
  filter_upwards
    [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2 * ‖u‖))]
    with j hj
  let k : ℝ := (j : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hcast : (k : ℂ) = (j : ℂ) + 1 := by simp [k]
  let v : ℂ := u / (k : ℂ)
  have hvNorm : ‖v‖ = ‖u‖ / k := by
    simp only [v, norm_div, Complex.norm_of_nonneg hk.le]
  have hv : ‖v‖ < 1 / 2 := by
    rw [hvNorm, div_lt_iff₀ hk]
    dsimp [k]
    linarith
  have hv' : ‖v‖ < 1 := by linarith
  have hTaylor : Complex.logTaylor 3 v = v - v ^ 2 / 2 := by
    norm_num [Complex.logTaylor, Finset.sum_range_succ, sub_eq_add_neg, neg_div]
  have hRem := Complex.norm_log_sub_logTaylor_le 2 hv'
  rw [hTaylor] at hRem
  have hInv : (1 - ‖v‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖v‖) two_pos]
    linarith
  have hErr : ‖Complex.log (1 + v) - (v - v ^ 2 / 2)‖ ≤ 2 * ‖v‖ ^ 3 := by
    norm_num at hRem
    refine hRem.trans ((div_le_self (by positivity) (by norm_num)).trans ?_)
    simpa only [mul_comm (‖v‖ ^ 3) 2] using
      mul_le_mul_of_nonneg_left hInv (show 0 ≤ ‖v‖ ^ 3 by positivity)
  have hterm : (k : ℂ) * Complex.log (1 + v) - u + u ^ 2 / (2 * (k : ℂ)) =
      (k : ℂ) * (Complex.log (1 + v) - (v - v ^ 2 / 2)) := by
    dsimp [v]
    field_simp
    ring
  change ‖((j : ℂ) + 1) * Complex.log (1 + u / ((j : ℂ) + 1)) -
    u + u ^ 2 / (2 * ((j : ℂ) + 1))‖ ≤ 2 * ‖u‖ ^ 3 * (1 / k ^ 2)
  rw [← hcast, ← show v = u / (k : ℂ) from rfl, hterm, norm_mul, Complex.norm_of_nonneg hk.le]
  calc
    _ ≤ k * (2 * ‖v‖ ^ 3) := mul_le_mul_of_nonneg_left hErr hk.le
    _ = _ := by rw [hvNorm]; field_simp

private theorem cast_harmonic (n : ℕ) :
    (harmonic n : ℂ) = ∑ j ∈ Finset.range n, 1 / ((j : ℂ) + 1) := by
  simp [harmonic, one_div]

private theorem tendsto_log_factorial_centered :
    Tendsto (fun n : ℕ =>
      Real.log (Nat.factorial n) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + n) atTop
      (𝓝 (Real.log (2 * Real.pi) / 2)) := by
  have h := (Real.continuousAt_log (Real.sqrt_pos_of_pos Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  rw [Real.log_sqrt Real.pi_pos.le] at h
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
  have h' := h.const_add (Real.log 2 / 2)
  convert h'.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    change Real.log 2 / 2 + Real.log (Stirling.stirlingSeq n) = _
    rw [Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero hnr.ne',
      Real.log_div hnr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- The principal-branch Stirling main term, omitting the universal constant. -/
def stirlingMain (z : ℂ) : ℂ :=
  (z - 1 / 2) * Complex.log z - z

/-- The coefficient of the linear shift in the Gamma product asymptotic. -/
def gammaShiftLinearTerm (β : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 - 1 / β) * Real.log (n : ℝ) + (n : ℝ) * Real.log (β / 2 * (n : ℝ)) - n

/-- The Stirling part of the compensated log-Gamma product. -/
def gammaShiftStirling (β : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ Finset.range n, (stirlingMain ((β : ℂ) / 2 * ((j : ℂ) + 1) + z) -
    stirlingMain ((β : ℂ) / 2 * ((j : ℂ) + 1)))) -
    z * (gammaShiftLinearTerm β n : ℂ) - z ^ 2 / (β : ℂ) * (Real.log (n : ℝ) : ℂ)

/-- The principal-branch Stirling contribution to the complex Gamma shift
asymptotic throughout the half-plane of admissible shifts. -/
theorem tendsto_gammaShiftStirling {β : ℝ} {z : ℂ} (hβ : 0 < β) (hz : -β / 2 < z.re) :
    Tendsto (gammaShiftStirling β z) atTop
      (𝓝 ((β : ℂ) / 2 * logBarnesGOneAdd (2 * z / (β : ℂ)) -
        (z - 1 / 2) * logGammaOneAdd (2 * z / (β : ℂ)) + z ^ 2 / (β : ℂ) + z / 2)) := by
  let a : ℂ := (β : ℂ) / 2
  let u : ℂ := z / a
  let b : ℂ := z - 1 / 2
  let c : ℂ := b * u - a * u ^ 2 / 2
  let L (j : ℕ) := Complex.log (1 + u / ((j : ℂ) + 1))
  let B (j : ℕ) := ((j : ℂ) + 1) * L j - u + u ^ 2 / (2 * ((j : ℂ) + 1))
  let T (j : ℕ) := u / ((j : ℂ) + 1) - L j
  let F (n : ℕ) : ℂ := ((Real.log (n.factorial : ℝ) -
    ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + n : ℝ) : ℂ)
  let H (n : ℕ) : ℂ := (((harmonic n : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have ha : 0 < β / 2 := by positivity
  have ha' : ((β / 2 : ℝ) : ℂ) = a := by simp [a]
  have hac : a ≠ 0 := ha' ▸ Complex.ofReal_ne_zero.mpr ha.ne'
  have hu : -1 < u.re := by
    dsimp [u]
    rw [← ha', Complex.div_ofReal_re, lt_div_iff₀ ha]
    linarith
  have hzu : a * u = z := by dsimp [u]; field_simp
  have hScale : u = 2 * z / (β : ℂ) := by dsimp [u, a]; field_simp
  have hc : c = z ^ 2 / (β : ℂ) - z / (β : ℂ) := by
    dsimp [c, b, u, a]
    field_simp
    ring
  have hB : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, B j) atTop (𝓝 (∑' j, B j)) :=
    (summable_logBarnesGOneAdd_terms u).hasSum.tendsto_sum_nat
  have hT : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j) atTop (𝓝 (∑' j, T j)) :=
    (summable_logGammaOneAdd_terms u).hasSum.tendsto_sum_nat
  have hF : Tendsto F atTop (𝓝 (((Real.log (2 * Real.pi) / 2 : ℝ)) : ℂ)) :=
    tendsto_ofReal_iff.mpr tendsto_log_factorial_centered
  have hH : Tendsto H atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    tendsto_ofReal_iff.mpr Real.tendsto_harmonic_sub_log
  have hLimit := ((hF.const_mul z).add (hB.const_mul a)).sub (hT.const_mul b) |>.add (hH.const_mul c)
  have hValue : z * (((Real.log (2 * Real.pi) / 2 : ℝ)) : ℂ) + a * (∑' j, B j) -
      b * (∑' j, T j) + c * (Real.eulerMascheroniConstant : ℂ) =
        (β : ℂ) / 2 * logBarnesGOneAdd (2 * z / (β : ℂ)) -
        (z - 1 / 2) * logGammaOneAdd (2 * z / (β : ℂ)) + z ^ 2 / (β : ℂ) + z / 2 := by
    rw [← hScale]
    change _ = a * logBarnesGOneAdd u - b * logGammaOneAdd u + z ^ 2 / (β : ℂ) + z / 2
    have hSquare : z ^ 2 / (β : ℂ) = a * u ^ 2 / 2 := by
      rw [← hzu]
      dsimp only [a]
      field_simp
    rw [hSquare, ← hzu]
    unfold logBarnesGOneAdd logGammaOneAdd
    change a * u * (((Real.log (2 * Real.pi) / 2 : ℝ)) : ℂ) + a * (∑' j, B j) -
      b * (∑' j, T j) + c * (Real.eulerMascheroniConstant : ℂ) =
      a * (u * (Real.log (2 * Real.pi) : ℂ) / 2 -
        (u + (1 + (Real.eulerMascheroniConstant : ℂ)) * u ^ 2) / 2 + (∑' j, B j)) -
      b * (-(Real.eulerMascheroniConstant : ℂ) * u + (∑' j, T j)) +
      a * u ^ 2 / 2 + a * u / 2
    simp only [c, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [hValue] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm (j : ℕ) :
      stirlingMain (a * ((j : ℂ) + 1) + z) - stirlingMain (a * ((j : ℂ) + 1)) =
        z * ((Real.log (β / 2) : ℂ) + (Real.log ((j : ℝ) + 1) : ℂ)) +
          a * B j - b * T j + c / ((j : ℂ) + 1) := by
    let k : ℝ := (j : ℝ) + 1
    have hk : 0 < k := by dsimp [k]; positivity
    have hkc : (k : ℂ) = (j : ℂ) + 1 := by simp [k]
    have hkn : ((j : ℂ) + 1) ≠ 0 := hkc ▸ Complex.ofReal_ne_zero.mpr hk.ne'
    have hbase : a * ((j : ℂ) + 1) = ((β / 2 * k : ℝ) : ℂ) := by
      rw [← ha', ← hkc, Complex.ofReal_mul]
    have hqRe : 0 < (1 + u / ((j : ℂ) + 1)).re := by
      rw [← hkc, Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
        show 1 + u.re / k = (k + u.re) / k by field_simp]
      apply div_pos _ hk
      dsimp [k]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hqn : 1 + u / ((j : ℂ) + 1) ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hqRe
      exact (lt_irrefl _ hqRe)
    have hmul : a * ((j : ℂ) + 1) + z = a * ((j : ℂ) + 1) * (1 + u / ((j : ℂ) + 1)) := by
      rw [← hzu]
      field_simp
    have hlogBase : Complex.log (a * ((j : ℂ) + 1)) =
        (Real.log (β / 2) : ℂ) + (Real.log k : ℂ) := by
      rw [hbase, ← Complex.ofReal_log (mul_pos ha hk).le, Real.log_mul ha.ne' hk.ne',
        Complex.ofReal_add]
    have hlog : Complex.log (a * ((j : ℂ) + 1) + z) = Complex.log (a * ((j : ℂ) + 1)) + L j := by
      rw [hmul, hbase, Complex.log_ofReal_mul (mul_pos ha hk) hqn,
        ← Complex.ofReal_log (mul_pos ha hk).le]
    unfold stirlingMain
    rw [hlog, hlogBase]
    dsimp only [B, T, c, b, L, k]
    rw [← hzu]
    field_simp
    ring
  have hsum :
      (∑ j ∈ Finset.range n, (stirlingMain (a * ((j : ℂ) + 1) + z) -
        stirlingMain (a * ((j : ℂ) + 1)))) =
        z * ((n : ℂ) * (Real.log (β / 2) : ℂ) + (Real.log (n.factorial : ℝ) : ℂ)) +
        a * (∑ j ∈ Finset.range n, B j) - b * (∑ j ∈ Finset.range n, T j) +
        c * (harmonic n : ℂ) := by
    rw [cast_harmonic]
    simp only [hterm, div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Complex.ofReal_sum,
      Real.sum_log_add_one_eq_log_factorial, one_mul]
  change z * F n + a * (∑ j ∈ Finset.range n, B j) - b * (∑ j ∈ Finset.range n, T j) +
    c * H n = gammaShiftStirling β z n
  unfold gammaShiftStirling
  change _ =
    (∑ j ∈ Finset.range n, (stirlingMain (a * ((j : ℂ) + 1) + z) -
      stirlingMain (a * ((j : ℂ) + 1)))) - _ - _
  rw [hsum]
  dsimp only [F, H, gammaShiftLinearTerm]
  rw [Real.log_mul ha.ne' hn'.ne']
  push_cast
  rw [hc]
  ring

end CircJacMoments

end
