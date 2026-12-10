module

public import CircJacMoments.HuaPickrellChamber
public import CircJacMoments.Targets
public import OV.HuaPickrellConsistency
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Hua–Pickrell normaliser (9) from the universal Hua integral.
The native recurrence is for an ordered chamber. Each labelled mass is the
corresponding chamber mass times its rank factorial. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

/-- Evaluation of the universal scalar in the Hua interlacing integral. -/
def HuaIntegralEvaluation : Prop :=
  ∀ (N : ℕ) (p b θ : ℝ), 0 < θ → 0 < 2 * p - 1 - N * θ → 1 / 2 < p →
    OV.Orbital.huaIntegralConstant N p b θ = ENNReal.ofReal
      (Real.pi * (2 : ℝ) ^ (2 - 2 * p) * Real.Gamma θ ^ N *
        Real.Gamma (2 * p - 1 - N * θ) / ‖Complex.Gamma ((p : ℂ) + (b : ℂ) * Complex.I)‖ ^ (2 : ℕ))

private def gammaFactor (β : ℝ) (τ : ℂ) (N : ℕ) : ℝ :=
  let t := 1 + (N : ℝ) * β / 2
  Real.Gamma (t + 2 * τ.re) * Real.Gamma (t + β / 2) /
    (Real.Gamma (1 + β / 2) * ‖Complex.Gamma ((t : ℂ) + τ)‖ ^ (2 : ℕ))

private def huaPickrellMassStep (β : ℝ) (τ : ℂ) (N : ℕ) : ℝ :=
  Real.pi * (2 : ℝ) ^ (-β * N - 2 * τ.re) * gammaFactor β τ N

private theorem huaPickrellMassStep_nonneg (N : ℕ) {β : ℝ} (hβ : 0 < β) {τ : ℂ}
    (hτ : -(1 / 2 : ℝ) < τ.re) : 0 ≤ huaPickrellMassStep β τ N := by
  have hN : 0 ≤ (N : ℝ) * β / 2 := by positivity
  have h₁ : 0 < Real.Gamma (1 + (N : ℝ) * β / 2 + 2 * τ.re) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h₂ : 0 < Real.Gamma (1 + (N : ℝ) * β / 2 + β / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h₃ : 0 < Real.Gamma (1 + β / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold huaPickrellMassStep gammaFactor
  dsimp only
  positivity

private theorem huaPickrellGammaMass_eq_product (N : ℕ) (β : ℝ) (τ : ℂ) :
    huaPickrellGammaMass N β τ = Real.pi ^ N *
      (2 : ℝ) ^ (-β * N * ((N : ℝ) - 1) / 2 - 2 * N * τ.re) *
      ∏ j ∈ Finset.range N, gammaFactor β τ j := by
  unfold huaPickrellGammaMass circularJacobiGammaMass
  change ((2 * Real.pi) ^ N * (∏ j ∈ Finset.range N, gammaFactor β τ j)) /
      (2 : ℝ) ^ ((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ.re) = _
  rw [mul_pow, ← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
  rw [show -β * (N : ℝ) * ((N : ℝ) - 1) / 2 - 2 * N * τ.re =
      (N : ℝ) + (-((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ.re)) by ring,
    Real.rpow_add two_pos]
  ring

private theorem huaPickrellGammaMass_succ (N : ℕ) (β : ℝ) (τ : ℂ) :
    huaPickrellGammaMass (N + 1) β τ =
      huaPickrellMassStep β τ N * huaPickrellGammaMass N β τ := by
  rw [huaPickrellGammaMass_eq_product (N + 1), huaPickrellGammaMass_eq_product N,
    Finset.prod_range_succ, pow_succ]
  have he : -β * (↑(N + 1) : ℝ) * ((↑(N + 1) : ℝ) - 1) / 2 -
      2 * (↑(N + 1) : ℝ) * τ.re =
      (-β * N - 2 * τ.re) + (-β * N * ((N : ℝ) - 1) / 2 - 2 * N * τ.re) := by
    push_cast
    ring
  rw [he, Real.rpow_add two_pos]
  unfold huaPickrellMassStep
  ring

private theorem hpAdjacentConstant_eq_ofReal_step (hHua : HuaIntegralEvaluation)
    (N : ℕ) {β : ℝ} (hβ : 0 < β) {τ : ℂ} (hτ : -(1 / 2 : ℝ) < τ.re) :
    OV.Ensembles.hpAdjacentConstant β τ N =
      ENNReal.ofReal (huaPickrellMassStep β τ N / ((N : ℝ) + 1)) := by
  let θ := β / 2
  let p := τ.re + (N : ℝ) * θ + 1
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hNθ : 0 < ((N : ℝ) + 1) * θ := by positivity
  have hN : 0 ≤ (N : ℝ) * θ := by positivity
  have hp : 1 / 2 < p := by dsimp [p]; linarith
  have hA : 0 < 2 * p - 1 - (N : ℝ) * θ := by dsimp [p]; linarith
  have hshift : τ.re + OV.Ensembles.hpShift β (N + 1) = p := by
    unfold OV.Ensembles.hpShift p θ
    push_cast
    ring
  have hΓ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ
  have hΓN : 0 < Real.Gamma (((N : ℝ) + 1) * θ) := Real.Gamma_pos_of_pos hNθ
  unfold OV.Ensembles.hpAdjacentConstant
  change ENNReal.ofReal (Real.Gamma (((N : ℝ) + 1) * θ) / Real.Gamma θ ^ (N + 1)) *
      OV.Orbital.huaIntegralConstant N (τ.re + OV.Ensembles.hpShift β (N + 1)) τ.im θ = _
  rw [hshift, hHua N p τ.im θ hθ hA hp, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold huaPickrellMassStep gammaFactor
  dsimp only
  have harg : 2 * p - 1 - (N : ℝ) * θ = 1 + (N : ℝ) * β / 2 + 2 * τ.re := by
    dsimp [p, θ]
    ring
  have hexp : 2 - 2 * p = -β * (N : ℝ) - 2 * τ.re := by
    dsimp [p, θ]
    ring
  have hcomplex : (p : ℂ) + (τ.im : ℂ) * Complex.I = ((1 + (N : ℝ) * β / 2 : ℝ) : ℂ) + τ := by
    apply Complex.ext
    · simp [p, θ, Complex.mul_re]
      ring
    · simp [Complex.mul_im]
  have hcastΓ : 1 + (N : ℝ) * β / 2 + β / 2 = ((N : ℝ) + 1) * θ + 1 := by
    dsimp [θ]
    ring
  have hcastΓ₁ : 1 + β / 2 = θ + 1 := by dsimp [θ]; ring
  have hZ : ‖Complex.Gamma (((1 + (N : ℝ) * β / 2 : ℝ) : ℂ) + τ)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [show 0 ≤ (N : ℝ) * β / 2 by positivity]
  rw [harg, hexp, hcomplex, hcastΓ, hcastΓ₁, Real.Gamma_add_one hNθ.ne',
    Real.Gamma_add_one hθ.ne', pow_succ]
  field_simp [hΓ.ne', hθ.ne', hZ, show (N : ℝ) + 1 ≠ 0 by positivity]

private theorem rawHuaPickrellMass_eq_factorial_mul_native (N : ℕ) {β : ℝ} (hβ : 0 < β) (τ : ℂ) :
    rawHuaPickrellLaw N β τ univ =
      (N.factorial : ℝ≥0∞) * OV.Ensembles.hpUnnormalized β τ N univ := by
  have h := congrArg (fun μ : Measure (Tuple N) => μ univ) (map_nativeHuaPickrellChamber N β τ)
  rw [Measure.map_apply OV.Tuple.measurable_x MeasurableSet.univ, preimage_univ] at h
  rw [h]
  simp only [rawHuaPickrellLaw, weightedLaw, Measure.restrict_univ,
    withDensity_apply _ MeasurableSet.univ]
  apply lintegral_symmetric_eq_factorial_mul_descendingChamber
  · intro σ x
    rw [huaPickrellWeight_comp_perm β τ σ x]
  · intro x hx
    rw [huaPickrellWeight_eq_zero_of_not_injective hβ τ x hx, ENNReal.ofReal_zero]

private theorem nativeHuaPickrellMass_succ (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (s : OV.Ensembles.HPParameter) :
    OV.Ensembles.hpUnnormalized β s.value (N + 1) univ =
      OV.Ensembles.hpAdjacentConstant β s.value N * OV.Ensembles.hpUnnormalized β s.value N univ := by
  have hm := OV.Ensembles.hpUnnormalized_mass β hβ.le s N
  rw [OV.Ensembles.hpAdjacentConstant_eq_mass_ratio β hβ s N,
    ENNReal.div_mul_cancel hm.positive.ne' hm.finite.ne]

/-- The full complex-parameter normalising product follows from the exact
scalar evaluation in the Hua interlacing integral. -/
theorem huaPickrellNormalization_of_huaIntegral (hHua : HuaIntegralEvaluation) :
    HuaPickrellNormalization := by
  intro N β τ hβ hτ
  let s : OV.Ensembles.HPParameter := ⟨τ, hτ⟩
  change rawHuaPickrellLaw N β τ univ = ENNReal.ofReal (huaPickrellGammaMass N β τ)
  induction N with
  | zero =>
    rw [rawHuaPickrellMass_eq_factorial_mul_native 0 hβ τ, OV.Ensembles.hpUnnormalized_zero,
      OV.Ensembles.chamberVolume_zero_univ, huaPickrellGammaMass_eq_product]
    simp
  | succ N ih =>
    have hNative := nativeHuaPickrellMass_succ N hβ s
    change OV.Ensembles.hpUnnormalized β τ (N + 1) univ =
      OV.Ensembles.hpAdjacentConstant β τ N * OV.Ensembles.hpUnnormalized β τ N univ at hNative
    have hCancel : ((↑(N + 1) : ℝ≥0∞) *
        ENNReal.ofReal (huaPickrellMassStep β τ N / ((N : ℝ) + 1))) =
      ENNReal.ofReal (huaPickrellMassStep β τ N) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_succ]
      congr 1
      field_simp
    calc
      _ = ((N + 1).factorial : ℝ≥0∞) * OV.Ensembles.hpUnnormalized β τ (N + 1) univ :=
        rawHuaPickrellMass_eq_factorial_mul_native (N + 1) hβ τ
      _ = ENNReal.ofReal (huaPickrellMassStep β τ N) *
          ((N.factorial : ℝ≥0∞) * OV.Ensembles.hpUnnormalized β τ N univ) := by
        rw [hNative, hpAdjacentConstant_eq_ofReal_step hHua N hβ hτ, Nat.factorial_succ, Nat.cast_mul,
          ← hCancel]
        ac_rfl
      _ = _ := by
        rw [← rawHuaPickrellMass_eq_factorial_mul_native N hβ τ, ih,
          ← ENNReal.ofReal_mul (huaPickrellMassStep_nonneg N hβ hτ), ← huaPickrellGammaMass_succ]

end

end CircJacMoments
