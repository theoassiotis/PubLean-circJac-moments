module

public import CircJacMoments.NormalizationLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Euler's product for the balanced complex gamma increment of Proposition 2.3. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CircJacMoments

noncomputable section

private theorem log_norm_gammaSeq (z : ℂ) (hz : 0 < z.re) {n : ℕ} (hn : 0 < n) :
    Real.log ‖Complex.GammaSeq z n‖ = z.re * Real.log (n : ℝ) + Real.log (n.factorial : ℝ) -
      ∑ i ∈ Finset.range (n + 1), Real.log ‖z + (i : ℂ)‖ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi (i : ℕ) : ‖z + (i : ℂ)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at he
    have hi0 : 0 ≤ (i : ℝ) := by positivity
    linarith
  have hp := Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.range (n + 1)) => hi i)
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold Complex.GammaSeq
  rw [norm_div, norm_mul, Complex.norm_prod, ← Complex.ofReal_natCast n,
    Complex.norm_cpow_eq_rpow_re_of_pos hn', Complex.norm_natCast,
    Real.log_div (mul_ne_zero (Real.rpow_pos_of_pos hn' z.re).ne' hfact) hp,
    Real.log_mul (Real.rpow_pos_of_pos hn' z.re).ne' hfact,
    Real.log_rpow hn', Real.log_prod (fun i _ => hi i)]

private theorem tendsto_log_norm_gammaSeq (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n => Real.log ‖Complex.GammaSeq z n‖) atTop
      (𝓝 (Real.log ‖Complex.Gamma z‖)) := by
  have hne := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)
  exact (Real.continuousAt_log hne).tendsto.comp (Complex.GammaSeq_tendsto_Gamma z).norm

/-- The real logarithmic kernel obtained by cancelling the balanced powers
in Euler's product, at `u = 1 + j β / 2 + i`. -/
def morrisLogKernel (δ : ℂ) (s u : ℝ) : ℝ :=
  Real.log (u + 2 * δ.re) - Real.log (u + 2 * δ.re + 2 * s) +
    2 * (Real.log ‖(u : ℂ) + δ + s‖ - Real.log ‖(u : ℂ) + δ‖)

theorem tendsto_sum_morrisLogKernel {β : ℝ} (hβ : 0 < β) (δ : ℂ) (s : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re) (j : ℕ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, morrisLogKernel δ s (1 + (j : ℝ) * β / 2 + i))
      atTop (𝓝 (morrisLogIncrement β δ s j)) := by
  let t : ℝ := 1 + (j : ℝ) * β / 2
  let a : ℝ := t + 2 * δ.re + 2 * s
  let b : ℝ := t + 2 * δ.re
  let z : ℂ := (t : ℂ) + δ
  let w : ℂ := z + s
  have ht : 1 ≤ t := by
    dsimp [t]
    have : 0 ≤ (j : ℝ) * β / 2 := by positivity
    linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hz' : z.re = t + δ.re := by simp [z]
  have hw' : w.re = t + δ.re + s := by simp [w, hz']
  have hz : 0 < z.re := by rw [hz']; linarith
  have hw : 0 < w.re := by rw [hw']; linarith
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hlim := (((tendsto_log_norm_gammaSeq (a : ℂ) ha').sub
    (tendsto_log_norm_gammaSeq (b : ℂ) hb')).add
    ((tendsto_log_norm_gammaSeq z hz).const_mul 2)).sub
    ((tendsto_log_norm_gammaSeq w hw).const_mul 2)
  have hGammaA : ‖Complex.Gamma (a : ℂ)‖ = Real.Gamma a := by
    rw [Complex.Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
  have hGammaB : ‖Complex.Gamma (b : ℂ)‖ = Real.Gamma b := by
    rw [Complex.Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hb).le]
  rw [hGammaA, hGammaB] at hlim
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change Real.log ‖Complex.GammaSeq (a : ℂ) n‖ - Real.log ‖Complex.GammaSeq (b : ℂ) n‖ +
      2 * Real.log ‖Complex.GammaSeq z n‖ - 2 * Real.log ‖Complex.GammaSeq w n‖ =
    ∑ i ∈ Finset.range (n + 1), morrisLogKernel δ s (t + i)
  rw [log_norm_gammaSeq _ ha' hn, log_norm_gammaSeq _ hb' hn,
    log_norm_gammaSeq _ hz hn, log_norm_gammaSeq _ hw hn, hz', hw']
  simp only [Complex.ofReal_re]
  have hterm (i : ℕ) : morrisLogKernel δ s (t + i) =
      Real.log ‖(b : ℂ) + (i : ℂ)‖ - Real.log ‖(a : ℂ) + (i : ℂ)‖ +
        2 * (Real.log ‖w + (i : ℂ)‖ - Real.log ‖z + (i : ℂ)‖) := by
    have haNorm : ‖(a : ℂ) + (i : ℂ)‖ = a + i := by
      rw [← Complex.ofReal_natCast i, ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
    have hbNorm : ‖(b : ℂ) + (i : ℂ)‖ = b + i := by
      rw [← Complex.ofReal_natCast i, ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
    rw [haNorm, hbNorm]
    simp only [morrisLogKernel, Complex.ofReal_add, Complex.ofReal_natCast, a, b, z, w]
    congr 2 <;> ring_nf
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  dsimp [a, b]
  ring

/-- In the Euler kernel the potentially larger terms cancel exactly. The
coefficient of `u` in the numerator is `s² + 2s Re δ`, which determines the
logarithmic growth in Proposition 2.3. -/
theorem morrisLogKernel_eq_log_one_add (δ : ℂ) (s u : ℝ) (hu : 1 ≤ u)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    morrisLogKernel δ s u = Real.log (1 +
      ((s ^ 2 + 2 * s * δ.re) * u + 2 * s * (δ.re ^ 2 - δ.im ^ 2) + 2 * δ.re * s ^ 2) /
        ((u + 2 * δ.re + 2 * s) * ((u + δ.re) ^ 2 + δ.im ^ 2))) := by
  have ha : 0 < u + 2 * δ.re := by linarith
  have hb : 0 < u + 2 * δ.re + 2 * s := by linarith
  have hz : 0 < ‖(u : ℂ) + δ‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
    linarith
  have hw : 0 < ‖(u : ℂ) + δ + s‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
    linarith
  have hzsq : ‖(u : ℂ) + δ‖ ^ 2 = (u + δ.re) ^ 2 + δ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, pow_two]
  have hwsq : ‖(u : ℂ) + δ + s‖ ^ 2 = (u + δ.re + s) ^ 2 + δ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, pow_two]
  calc
    _ = Real.log ((u + 2 * δ.re) * ‖(u : ℂ) + δ + s‖ ^ 2 /
          ((u + 2 * δ.re + 2 * s) * ‖(u : ℂ) + δ‖ ^ 2)) := by
      rw [morrisLogKernel, Real.log_div (mul_pos ha (pow_pos hw 2)).ne'
        (mul_pos hb (pow_pos hz 2)).ne', Real.log_mul ha.ne' (pow_pos hw 2).ne',
        Real.log_mul hb.ne' (pow_pos hz 2).ne', Real.log_pow, Real.log_pow]
      push_cast
      ring
    _ = _ := by
      rw [hzsq, hwsq]
      have hden : (u + 2 * δ.re + 2 * s) * ((u + δ.re) ^ 2 + δ.im ^ 2) ≠ 0 := by
        rw [← hzsq]
        exact (mul_pos hb (pow_pos hz 2)).ne'
      congr 1
      rw [← div_self hden, ← add_div]
      congr 1
      ring

end

end CircJacMoments
