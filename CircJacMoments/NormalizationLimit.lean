module

public import CircJacMoments.Proposition22
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The compensated Morris product in Proposition 2.3 and its combination
with the finite Cayley identity in the convergence proof of Theorem 1.1. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace CircJacMoments

noncomputable section

private def morrisFactor (β : ℝ) (δ : ℂ) (j : ℕ) : ℝ :=
  let t := 1 + (j : ℝ) * β / 2
  Real.Gamma (t + 2 * δ.re) * Real.Gamma (t + β / 2) /
    (Real.Gamma (1 + β / 2) * ‖Complex.Gamma ((t : ℂ) + δ)‖ ^ (2 : ℕ))

private theorem morrisFactor_pos {β : ℝ} (hβ : 0 < β) {δ : ℂ}
    (hδ : -(1 / 2 : ℝ) < δ.re) (j : ℕ) : 0 < morrisFactor β δ j := by
  have hj : 0 ≤ (j : ℝ) * β / 2 := by positivity
  apply div_pos
  · apply mul_pos <;> apply Real.Gamma_pos_of_pos <;> linarith
  · apply mul_pos (Real.Gamma_pos_of_pos (by linarith))
    apply pow_pos
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    change 0 < ((((1 + (j : ℝ) * β / 2 : ℝ) : ℂ) + δ).re)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith

theorem circularJacobiGammaMass_pos (N : ℕ) {β : ℝ} (hβ : 0 < β) {δ : ℂ}
    (hδ : -(1 / 2 : ℝ) < δ.re) : 0 < circularJacobiGammaMass N β δ := by
  change 0 < (2 * Real.pi) ^ N * ∏ j ∈ Finset.range N, morrisFactor β δ j
  exact mul_pos (pow_pos (by positivity) _) (Finset.prod_pos fun j _ => morrisFactor_pos hβ hδ j)

private theorem log_morrisFactor {β : ℝ} (hβ : 0 < β) {δ : ℂ}
    (hδ : -(1 / 2 : ℝ) < δ.re) (j : ℕ) :
    let t := 1 + (j : ℝ) * β / 2
    Real.log (morrisFactor β δ j) =
      Real.log (Real.Gamma (t + 2 * δ.re)) + Real.log (Real.Gamma (t + β / 2)) -
        (Real.log (Real.Gamma (1 + β / 2)) + 2 * Real.log ‖Complex.Gamma ((t : ℂ) + δ)‖) := by
  dsimp only [morrisFactor]
  have hj : 0 ≤ (j : ℝ) * β / 2 := by positivity
  have ha := (Real.Gamma_pos_of_pos (show 0 < 1 + (j : ℝ) * β / 2 + 2 * δ.re by linarith)).ne'
  have hb := (Real.Gamma_pos_of_pos (show 0 < 1 + (j : ℝ) * β / 2 + β / 2 by linarith)).ne'
  have hc := (Real.Gamma_pos_of_pos (show 0 < 1 + β / 2 by linarith)).ne'
  have hd : ‖Complex.Gamma (((1 + (j : ℝ) * β / 2 : ℝ) : ℂ) + δ)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  rw [Real.log_div (mul_ne_zero ha hb) (mul_ne_zero hc (pow_ne_zero _ hd)),
    Real.log_mul ha hb, Real.log_mul hc (pow_ne_zero _ hd), Real.log_pow]
  norm_num

/-- Taking real logarithms of the Morris mass ratio gives the increment in
Proposition 2.3, with both gamma factors independent of the tilt cancelled. -/
theorem log_morrisMassRatio (N : ℕ) {β : ℝ} (hβ : 0 < β) (δ : ℂ) (s : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    Real.log (circularJacobiGammaMass N β (δ + s) / circularJacobiGammaMass N β δ) =
      ∑ j ∈ Finset.range N, morrisLogIncrement β δ s j := by
  have hτ' : -(1 / 2 : ℝ) < (δ + (s : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  rw [Real.log_div (circularJacobiGammaMass_pos N hβ hτ').ne'
    (circularJacobiGammaMass_pos N hβ hδ).ne']
  change Real.log ((2 * Real.pi) ^ N * ∏ j ∈ Finset.range N, morrisFactor β (δ + s) j) -
      Real.log ((2 * Real.pi) ^ N * ∏ j ∈ Finset.range N, morrisFactor β δ j) = _
  have hk : (2 * Real.pi) ^ N ≠ 0 := by positivity
  rw [Real.log_mul hk (Finset.prod_ne_zero_iff.mpr fun j _ => (morrisFactor_pos hβ hτ' j).ne'),
    Real.log_mul hk (Finset.prod_ne_zero_iff.mpr fun j _ => (morrisFactor_pos hβ hδ j).ne'),
    Real.log_prod (fun j _ => (morrisFactor_pos hβ hτ' j).ne'),
    Real.log_prod (fun j _ => (morrisFactor_pos hβ hδ j).ne'),
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [log_morrisFactor hβ hτ', log_morrisFactor hβ hδ]
  simp only [morrisLogIncrement, Complex.add_re, Complex.ofReal_re, ← add_assoc]
  have he : 1 + (j : ℝ) * β / 2 + 2 * (δ.re + s) =
      1 + (j : ℝ) * β / 2 + 2 * δ.re + 2 * s := by ring
  rw [he]
  ring

/-- The logarithmic compensation in Proposition 2.3. It isolates the
summability estimate from the passage from finite products to their limit. -/
theorem tendsto_morrisMassRatio_normalized {β : ℝ} (hβ : 0 < β) (δ : ℂ) (s : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re)
    (hsum : Summable fun j : ℕ =>
      morrisLogIncrement β δ s j - normalizationExponent β δ s / ((j : ℝ) + 1)) :
    Tendsto (fun N => (circularJacobiGammaMass N β (δ + s) / circularJacobiGammaMass N β δ) /
        (N : ℝ) ^ normalizationExponent β δ s) atTop (𝓝 (normalizationConstant β δ s)) := by
  let c := normalizationExponent β δ s
  let a : ℕ → ℝ := fun j => morrisLogIncrement β δ s j - c / ((j : ℝ) + 1)
  have hlog := (Real.tendsto_eulerMascheroniSeq'.const_mul c).add hsum.hasSum.tendsto_sum_nat
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp hlog
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hτ' : -(1 / 2 : ℝ) < (δ + (s : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hnum := circularJacobiGammaMass_pos N hβ hτ'
  have hden := circularJacobiGammaMass_pos N hβ hδ
  have hharm : (harmonic N : ℝ) = ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  have he : c * Real.eulerMascheroniSeq' N + (∑ j ∈ Finset.range N, a j) =
      Real.log ((circularJacobiGammaMass N β (δ + s) / circularJacobiGammaMass N β δ) /
        (N : ℝ) ^ c) := by
    rw [Real.log_div (div_pos hnum hden).ne' (Real.rpow_pos_of_pos hN' c).ne',
      log_morrisMassRatio N hβ δ s hδ hτ, Real.log_rpow hN']
    simp only [Real.eulerMascheroniSeq', hN.ne', ↓reduceIte, hharm,
      a, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, div_eq_mul_inv]
    ring
  change Real.exp (c * Real.eulerMascheroniSeq' N + (∑ j ∈ Finset.range N, a j)) = _
  rw [he, Real.exp_log (div_pos (div_pos hnum hden) (Real.rpow_pos_of_pos hN' c))]

theorem circularJacobiZeroMoment_of_normalization (hmass : CircularJacobiNormalization) :
    CircularJacobiZeroMoment := by
  intro N β δ s hβ hδ hτ
  have hsδ : -(1 / 2 : ℝ) < ((s : ℂ) + δ).re := by simpa using hτ
  rw [jointMoment_zero_eq_mass_ratio N hβ.le δ s hsδ,
    (hmass N β δ hβ hδ).2.2, (hmass N β ((s : ℂ) + δ) hβ hsδ).2.2,
    ENNReal.toReal_ofReal (circularJacobiGammaMass_pos N hβ hsδ).le,
    ENNReal.toReal_ofReal (circularJacobiGammaMass_pos N hβ hδ).le,
    add_comm (s : ℂ) δ]

/-- The two analytic inputs needed for Proposition 2.3 are the exact Morris
mass and the summability of its compensated gamma increments. -/
theorem proposition2_3_of_normalization_and_summability (hmass : CircularJacobiNormalization)
    (hsummary : ∀ (β : ℝ) (δ : ℂ) (s : ℝ), 0 < β → -(1 / 3 : ℝ) < δ.re →
      -(1 / 3 : ℝ) < s → -(1 / 2 : ℝ) < s + δ.re → Summable (fun j : ℕ =>
        morrisLogIncrement β δ s j - normalizationExponent β δ s / ((j : ℝ) + 1))) :
    Proposition2_3 := by
  intro β δ s hβ hδ hs hτ
  have hδ' : -(1 / 2 : ℝ) < δ.re := by linarith
  have hsum := hsummary β δ s hβ hδ hs hτ
  refine ⟨hsum, (tendsto_morrisMassRatio_normalized hβ δ s hδ' hτ hsum).congr fun N => ?_⟩
  rw [circularJacobiZeroMoment_of_normalization hmass N β δ s hβ hδ' hτ]

/-- The scaling that combines Proposition 2.2 with the two convergences
from Proposition 2.3 and Proposition 3.8. -/
theorem normalizedJointMoment_eq_product {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (δ : ℂ) (s h : ℝ) (hδ : -(1 / 2 : ℝ) < δ.re)
    (hτ : -(1 / 2 : ℝ) < s + δ.re) (hh : -(1 / 2 : ℝ) < h)
    (hhτ : h < s + δ.re + 1 / 2) :
    normalizedJointMoment N β δ s h =
      (jointMoment N β δ s 0 / (N : ℝ) ^ normalizationExponent β δ s) * (2 : ℝ) ^ (-2 * h) *
      ∫ x, absPower (2 * h) (trace x / (N : ℝ)) ∂huaPickrellLaw N β ((s : ℂ) + δ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold normalizedJointMoment
  rw [(proposition2_2 N β δ s h hN hβ hδ hτ hh hhτ).2.2, Real.rpow_add hn, huaPickrellMoment]
  have he : (fun x : Tuple N => absPower (2 * h) (trace x / (N : ℝ))) =
      (fun x => absPower (2 * h) (trace x) / (N : ℝ) ^ (2 * h)) := by
    funext x
    simp [absPower, abs_div, abs_of_pos hn, Real.div_rpow]
  rw [he, integral_div]
  ring

/-- The final product limit in (5), given the normalisation and trace moment
limits in Propositions 2.3 and 3.8. -/
theorem tendsto_normalizedJointMoment_of_limits {β : ℝ} (hβ : 0 < β) (δ : ℂ) (s h : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re)
    (hh : -(1 / 2 : ℝ) < h) (hhτ : h < s + δ.re + 1 / 2) (μ : ProbabilityMeasure ℝ)
    (hnorm : Tendsto (fun N : ℕ => jointMoment N β δ s 0 / (N : ℝ) ^ normalizationExponent β δ s)
      atTop (𝓝 (normalizationConstant β δ s)))
    (htrace : Tendsto
      (fun N : ℕ => ∫ x, absPower (2 * h) (trace x / (N : ℝ)) ∂huaPickrellLaw N β ((s : ℂ) + δ))
      atTop (𝓝 (∫ x, absPower (2 * h) x ∂(μ : Measure ℝ)))) :
    Tendsto (fun N => normalizedJointMoment N β δ s h)
      atTop (𝓝 (circularLimit β δ s h μ)) := by
  refine ((hnorm.mul_const ((2 : ℝ) ^ (-2 * h))).mul htrace).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (normalizedJointMoment_eq_product hn hβ δ s h hδ hτ hh hhτ).symm

end

end CircJacMoments
