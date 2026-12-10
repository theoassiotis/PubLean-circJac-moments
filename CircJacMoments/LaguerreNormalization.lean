module

public import CircJacMoments.LaguerreReciprocalDensity
public import CircJacMoments.Targets
public import OV.InverseLaguerreConsistency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The labelled Gamma mass in (35), using the native adjacent inverse-Laguerre
integral and the reciprocal Jacobian. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace CircJacMoments

noncomputable section

private theorem nativeInverseLaguerreMass_succ (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) :
    OV.Ensembles.ilUnnormalized β ν.value (N + 1) univ =
      ENNReal.ofReal (OV.Ensembles.ilAdjacentConstant β ν.value N) *
        OV.Ensembles.ilUnnormalized β ν.value N univ := by
  have he := congrArg (fun μ : Measure (OV.Tuple N) => μ univ)
    (OV.Ensembles.inverseLaguerre_raw_comp β hβ ν N)
  simpa only [Measure.comp_apply_univ, Measure.smul_apply, smul_eq_mul] using he

private def laguerreMassStep (β ν : ℝ) (N : ℕ) : ℝ :=
  Real.Gamma (ν + 1 + β / 2 * N) * Real.Gamma (1 + β / 2 * ((N : ℝ) + 1)) /
    Real.Gamma (1 + β / 2)

private theorem laguerreGammaMass_succ (N : ℕ) (β ν : ℝ) :
    laguerreGammaMass (N + 1) β ν = laguerreMassStep β ν N * laguerreGammaMass N β ν := by
  rw [laguerreGammaMass, Finset.prod_range_succ, mul_comm]
  rfl

private theorem laguerreReciprocalDensityFactor_succ (N : ℕ) (β ν : ℝ) :
    laguerreReciprocalDensityFactor (N + 1) β ν =
      (2 : ℝ) ^ (ν + (N : ℝ) * β + 1) * laguerreReciprocalDensityFactor N β ν := by
  unfold laguerreReciprocalDensityFactor
  rw [← Real.rpow_add two_pos]
  congr 1
  push_cast
  ring

private theorem laguerreMassStep_eq_adjacent (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) :
    (2 : ℝ) ^ (ν.value + (N : ℝ) * β + 1) * ((N : ℝ) + 1) *
      OV.Ensembles.ilAdjacentConstant β ν.value N = laguerreMassStep β ν.value N := by
  let θ := β / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hNθ : 0 < ((N : ℝ) + 1) * θ := by positivity
  have hΓ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ
  have hTwo : (0 : ℝ) < (2 : ℝ) ^ (ν.value + (N : ℝ) * β + 1) :=
    Real.rpow_pos_of_pos two_pos _
  unfold laguerreMassStep OV.Ensembles.ilAdjacentConstant
  change _ = Real.Gamma (ν.value + 1 + θ * N) *
    Real.Gamma (1 + θ * ((N : ℝ) + 1)) / Real.Gamma (1 + θ)
  rw [show 1 + θ * ((N : ℝ) + 1) = ((N : ℝ) + 1) * θ + 1 by ring,
    show ν.value + 1 + θ * N = ν.value + (N : ℝ) * θ + 1 by ring,
    add_comm 1 θ, Real.Gamma_add_one hNθ.ne', Real.Gamma_add_one hθ.ne']
  change (2 : ℝ) ^ (ν.value + (N : ℝ) * β + 1) * ((N : ℝ) + 1) *
    (Real.Gamma (((N : ℝ) + 1) * θ) * Real.Gamma (ν.value + (N : ℝ) * θ + 1) /
      (Real.Gamma θ * (2 : ℝ) ^ (ν.value + (N : ℝ) * β + 1))) = _
  field_simp [hΓ.ne', hθ.ne', hTwo.ne']

/-- The inverse-Laguerre chamber mass with its factorial and reciprocal scale
restored is the Gamma product of the labelled Laguerre law. -/
theorem laguerreGammaMass_eq_scaled_native (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) :
    ENNReal.ofReal (laguerreReciprocalDensityFactor N β ν.value) *
        (N.factorial : ℝ≥0∞) * OV.Ensembles.ilUnnormalized β ν.value N univ =
      ENNReal.ofReal (laguerreGammaMass N β ν.value) := by
  induction N with
  | zero =>
    rw [OV.Ensembles.ilUnnormalized_zero, OV.Ensembles.chamberVolume_zero_univ]
    simp [laguerreReciprocalDensityFactor, laguerreGammaMass]
  | succ N ih =>
    have hC : ENNReal.ofReal ((2 : ℝ) ^ (ν.value + (N : ℝ) * β + 1)) *
          (↑(N + 1) : ℝ≥0∞) * ENNReal.ofReal (OV.Ensembles.ilAdjacentConstant β ν.value N) =
        ENNReal.ofReal (laguerreMassStep β ν.value N) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Nat.cast_succ, laguerreMassStep_eq_adjacent N hβ]
    have hpos : 0 ≤ laguerreMassStep β ν.value N := by
      rw [← laguerreMassStep_eq_adjacent N hβ]
      have := OV.Ensembles.ilAdjacentConstant_pos β hβ ν N
      positivity
    rw [laguerreGammaMass_succ, ENNReal.ofReal_mul hpos, ← ih,
      nativeInverseLaguerreMass_succ N hβ ν, Nat.factorial_succ, Nat.cast_mul,
      laguerreReciprocalDensityFactor_succ, ENNReal.ofReal_mul (by positivity), ← hC]
    ac_rfl

/-- The normalising constant in (35) on the full finite-law domain. -/
theorem laguerreNormalization : LaguerreNormalization := by
  intro N β ν hβ hν
  let η : OV.Ensembles.ILParameter := ⟨ν, hν⟩
  have he := congrArg (fun μ : Measure (Tuple N) => μ univ) (map_rawLaguerreLaw_reciprocal N β ν)
  rw [Measure.map_apply (measurable_laguerreReciprocal N) MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, smul_eq_mul, inverseLaguerreLabelledMass_eq_factorial_mul_native N hβ ν,
    ← mul_assoc] at he
  exact he.trans (laguerreGammaMass_eq_scaled_native N hβ η)

end
end CircJacMoments
