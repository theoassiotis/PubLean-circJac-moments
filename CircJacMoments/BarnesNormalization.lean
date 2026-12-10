module

public import CircJacMoments.BarnesStirling
public import CircJacMoments.BarnesBinetCorrection
public import CircJacMoments.MorrisTail

/-! The Barnes–Binet constant in (6) from the six Gamma shifts. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircJacMoments

noncomputable section

private def gammaShiftBase (β : ℝ) (j : ℕ) : ℂ :=
  (β : ℂ) / 2 * ((j : ℂ) + 1)

private def gammaShiftNorm (β : ℝ) (z : ℂ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n,
    (Real.log ‖Complex.Gamma (gammaShiftBase β j + z)‖ - Real.log ‖Complex.Gamma (gammaShiftBase β j)‖)) -
    z.re * gammaShiftLinearTerm β n - (z ^ (2 : ℕ)).re / β * Real.log (n : ℝ)

private theorem gammaShiftBase_re (β : ℝ) (j : ℕ) :
    (gammaShiftBase β j).re = β / 2 * ((j : ℝ) + 1) := by
  have h : gammaShiftBase β j = ((β / 2 * ((j : ℝ) + 1) : ℝ) : ℂ) := by
    simp [gammaShiftBase]
  rw [h, Complex.ofReal_re]

private theorem gammaShiftNorm_eq_stirling_add_binet {β : ℝ} {z : ℂ}
    (hβ : 0 < β) (hz : -β / 2 < z.re) (n : ℕ) :
    gammaShiftNorm β z n = (gammaShiftStirling β z n +
      ∑ j ∈ Finset.range n, (binetCorrectionComplex (gammaShiftBase β j + z) -
        binetCorrectionComplex (gammaShiftBase β j))).re := by
  have hpos (j : ℕ) : 0 < (gammaShiftBase β j).re := by rw [gammaShiftBase_re]; positivity
  have hshift (j : ℕ) : 0 < (gammaShiftBase β j + z).re := by
    rw [Complex.add_re, gammaShiftBase_re]
    linarith [mul_nonneg (show 0 ≤ β / 2 by positivity) (Nat.cast_nonneg (α := ℝ) j)]
  have hterm (j : ℕ) : Real.log ‖Complex.Gamma (gammaShiftBase β j + z)‖ -
        Real.log ‖Complex.Gamma (gammaShiftBase β j)‖ =
      (stirlingMain (gammaShiftBase β j + z) - stirlingMain (gammaShiftBase β j) +
        (binetCorrectionComplex (gammaShiftBase β j + z) -
          binetCorrectionComplex (gammaShiftBase β j))).re := by
    rw [log_norm_gamma_sub_eq_binet (hpos j) (hshift j)]
    simp only [mul_sub, integral_sub (integrableOn_binetCorrectionComplex (hshift j))
      (integrableOn_binetCorrectionComplex (hpos j))]
    rfl
  unfold gammaShiftNorm
  simp_rw [hterm, ← Complex.re_sum, Finset.sum_add_distrib]
  simp only [gammaShiftStirling, gammaShiftBase, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofReal_re]
  ring

private theorem tendsto_gammaShiftNorm {β : ℝ} {z : ℂ} (hβ : 0 < β) (hz : -β / 2 < z.re) :
    Tendsto (gammaShiftNorm β z) atTop (𝓝 (upsilon β z).re) := by
  have h := (tendsto_gammaShiftStirling hβ hz).add (tendsto_sum_binetCorrectionComplex hβ hz)
  have h' := Complex.continuous_re.continuousAt.tendsto.comp h
  convert h' using 1
  · funext n
    exact gammaShiftNorm_eq_stirling_add_binet hβ hz n
  · congr 2
    unfold upsilon
    simp_rw [binetShiftIntegrand_eq]
    ring

private def firstShift (β : ℝ) (δ : ℂ) : ℂ := 1 + δ - (β : ℂ) / 2

private def conjugateShift (β : ℝ) (δ : ℂ) : ℂ := 1 + (starRingEnd ℂ) δ - (β : ℂ) / 2

private def sumShift (β : ℝ) (δ : ℂ) : ℂ := 1 + δ + (starRingEnd ℂ) δ - (β : ℂ) / 2

private def morrisShiftCombination {E : Type*} [AddGroup E] (β : ℝ) (δ : ℂ) (s : ℝ)
    (f : ℂ → E) : E :=
  f (firstShift β δ) + f (conjugateShift β δ) - f (sumShift β δ) -
    f (firstShift β δ + s) - f (conjugateShift β δ + s) + f (sumShift β δ + 2 * s)

private theorem morrisShiftCombination_linear (β : ℝ) (δ : ℂ) (s : ℝ) :
    morrisShiftCombination β δ s Complex.re = 0 := by
  unfold morrisShiftCombination
  change _ = (0 : ℂ).re
  simp only [← Complex.add_re, ← Complex.sub_re]
  congr 1
  ring

private theorem morrisShiftCombination_square (β : ℝ) (δ : ℂ) (s : ℝ) :
    morrisShiftCombination β δ s (fun z => (z ^ (2 : ℕ)).re) =
      2 * s ^ (2 : ℕ) + 4 * s * δ.re := by
  have hidentity : morrisShiftCombination β δ s (fun z => z ^ (2 : ℕ)) =
      ((2 * s ^ (2 : ℕ) + 4 * s * δ.re : ℝ) : ℂ) := by
    unfold morrisShiftCombination firstShift conjugateShift sumShift
    have hδ : δ + (starRingEnd ℂ) δ = ((2 * δ.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
        ring
      · simp
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hδ
    push_cast
    linear_combination (2 * (s : ℂ)) * hδ
  have h := congrArg Complex.re hidentity
  simpa only [morrisShiftCombination, Complex.add_re, Complex.sub_re, Complex.ofReal_re] using h

private theorem morrisShiftCombination_logGamma (j : ℕ) {β : ℝ} (hβ : 0 < β)
    (δ : ℂ) (s : ℝ) (hδ : -(1 / 2 : ℝ) < δ.re)
    (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    morrisShiftCombination β δ s (fun z => Real.log ‖Complex.Gamma (gammaShiftBase β j + z)‖) =
      morrisLogIncrement β δ s j := by
  let t : ℝ := 1 + (j : ℝ) * β / 2
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hA : gammaShiftBase β j + firstShift β δ = (t : ℂ) + δ := by
    unfold gammaShiftBase firstShift t
    push_cast
    ring
  have hc : (starRingEnd ℂ) ((t : ℂ) + δ) + (s : ℂ) =
      (starRingEnd ℂ) ((t : ℂ) + δ + (s : ℂ)) := by
    simp
  have hB : gammaShiftBase β j + conjugateShift β δ = (starRingEnd ℂ) ((t : ℂ) + δ) := by
    simp only [gammaShiftBase, conjugateShift, t, map_add, Complex.conj_ofReal]
    push_cast
    ring
  have hC : gammaShiftBase β j + sumShift β δ = ((t + 2 * δ.re : ℝ) : ℂ) := by
    rw [show sumShift β δ = firstShift β δ + (starRingEnd ℂ) δ by
      unfold sumShift firstShift; ring, ← add_assoc, hA]
    apply Complex.ext
    · simp; ring
    · simp
  have htδ : 0 < t + 2 * δ.re := by linarith
  have htτ : 0 < t + 2 * δ.re + 2 * s := by linarith
  unfold morrisShiftCombination
  simp only [← add_assoc, hA, hB, hC, hc, Complex.Gamma_conj, Complex.norm_conj,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
    Complex.Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos htδ).le,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos htτ).le]
  change Real.log ‖Complex.Gamma ((t : ℂ) + δ)‖ + Real.log ‖Complex.Gamma ((t : ℂ) + δ)‖ -
    Real.log (Real.Gamma (t + 2 * δ.re)) - Real.log ‖Complex.Gamma ((t : ℂ) + δ + s)‖ -
    Real.log ‖Complex.Gamma ((t : ℂ) + δ + s)‖ + Real.log (Real.Gamma (t + 2 * δ.re + 2 * s)) = _
  unfold morrisLogIncrement
  change _ = Real.log (Real.Gamma (t + 2 * δ.re + 2 * s)) - Real.log (Real.Gamma (t + 2 * δ.re)) +
    2 * Real.log ‖Complex.Gamma ((t : ℂ) + δ)‖ - 2 * Real.log ‖Complex.Gamma ((t : ℂ) + δ + s)‖
  ring

private theorem morrisShiftCombination_gammaShiftNorm (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (δ : ℂ) (s : ℝ) (hδ : -(1 / 2 : ℝ) < δ.re)
    (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    morrisShiftCombination β δ s (fun z => gammaShiftNorm β z n) =
      (∑ j ∈ Finset.range n, morrisLogIncrement β δ s j) -
        normalizationExponent β δ s * Real.log (n : ℝ) := by
  have hsum : morrisShiftCombination β δ s (fun z => ∑ j ∈ Finset.range n,
        (Real.log ‖Complex.Gamma (gammaShiftBase β j + z)‖ - Real.log ‖Complex.Gamma (gammaShiftBase β j)‖)) =
      ∑ j ∈ Finset.range n, morrisLogIncrement β δ s j := by
    unfold morrisShiftCombination
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← morrisShiftCombination_logGamma j hβ δ s hδ hτ]
    unfold morrisShiftCombination
    ring
  have hlinear := morrisShiftCombination_linear β δ s
  have hsq := morrisShiftCombination_square β δ s
  unfold morrisShiftCombination at hsum hlinear hsq ⊢
  unfold gammaShiftNorm normalizationExponent
  linear_combination hsum - gammaShiftLinearTerm β n * hlinear - (Real.log (n : ℝ) / β) * hsq

private theorem tendsto_compensated_morrisLogSum {β : ℝ} (hβ : 0 < β) (δ : ℂ) (s : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, morrisLogIncrement β δ s j) -
        normalizationExponent β δ s * Real.log (n : ℝ)) atTop
      (𝓝 (normalizationExponent β δ s * Real.eulerMascheroniConstant +
        ∑' j : ℕ, (morrisLogIncrement β δ s j - normalizationExponent β δ s / ((j : ℝ) + 1)))) := by
  let c := normalizationExponent β δ s
  have hsum := summable_morrisLogIncrement_sub_harmonic hβ δ s hδ hτ
  have hlim := (Real.tendsto_eulerMascheroniSeq'.const_mul c).add hsum.hasSum.tendsto_sum_nat
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hharm : (harmonic n : ℝ) = ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ := by simp [harmonic]
  simp only [Real.eulerMascheroniSeq', hn.ne', ↓reduceIte, hharm, c, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, div_eq_mul_inv]
  ring

private theorem barnesNormalization_of_gammaShiftNorm
    (hshift : ∀ (β : ℝ) (z : ℂ), 0 < β → -β / 2 < z.re →
      Tendsto (gammaShiftNorm β z) atTop (𝓝 (upsilon β z).re)) : BarnesNormalization := by
  intro β δ s hβ hδ hs hτ
  let a := firstShift β δ
  let b := conjugateShift β δ
  let c := sumShift β δ
  have ha : -β / 2 < a.re := by
    dsimp [a, firstShift]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
    linarith
  have hb : -β / 2 < b.re := by
    dsimp [b, conjugateShift]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
    linarith
  have hc : -β / 2 < c.re := by
    dsimp [c, sumShift]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
    linarith
  have has : -β / 2 < (a + (s : ℂ)).re := by
    dsimp [a, firstShift]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
    linarith
  have hbs : -β / 2 < (b + (s : ℂ)).re := by
    dsimp [b, conjugateShift]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
    linarith
  have hcs : -β / 2 < (c + 2 * (s : ℂ)).re := by
    dsimp [c, sumShift]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
    linarith
  have hlim : Tendsto (fun n => morrisShiftCombination β δ s (fun z => gammaShiftNorm β z n))
      atTop (𝓝 (morrisShiftCombination β δ s (fun z => (upsilon β z).re))) :=
    (((((hshift β a hβ ha).add (hshift β b hβ hb)).sub (hshift β c hβ hc)).sub
      (hshift β (a + s) hβ has)).sub (hshift β (b + s) hβ hbs)).add (hshift β (c + 2 * s) hβ hcs)
  have hδ' : -(1 / 2 : ℝ) < δ.re := by linarith
  simp_rw [morrisShiftCombination_gammaShiftNorm _ hβ δ s hδ' hτ] at hlim
  have he := tendsto_nhds_unique (tendsto_compensated_morrisLogSum hβ δ s hδ' hτ) hlim
  simpa only [normalizationConstant, morrisShiftCombination, Complex.add_re, Complex.sub_re,
    firstShift, conjugateShift, sumShift] using congrArg Real.exp he

/-- The corrected six-shift Barnes–Binet expression for the constant in (6). -/
theorem barnesNormalization : BarnesNormalization :=
  barnesNormalization_of_gammaShiftNorm fun _ _ hβ hz => tendsto_gammaShiftNorm hβ hz

end

end CircJacMoments
