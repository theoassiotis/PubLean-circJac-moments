module

import CircJacMoments

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace CircJacMoments.StatementAudit

noncomputable section

/-- The zero-degree case of (33) also holds between the finite-law threshold
and the more restrictive threshold in the packaged Proposition 2.3. -/
example (β s : ℝ) (hβ : 0 < β) (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (fun N : ℕ => normalizedJointMoment N β 0 s 0) atTop
      (𝓝 (normalizationConstant β 0 s)) := by
  have hδ : -(1 / 2 : ℝ) < (0 : ℂ).re := by norm_num
  have hτ : -(1 / 2 : ℝ) < s + (0 : ℂ).re := by simpa using hs
  have hsum := summable_morrisLogIncrement_sub_harmonic hβ 0 s hδ hτ
  have hlim := tendsto_morrisMassRatio_normalized hβ 0 s hδ hτ hsum
  simpa only [normalizedJointMoment, mul_zero, add_zero,
    circularJacobiZeroMoment_of_normalization circularJacobiNormalization _ _ _ _ hβ hδ hτ] using hlim

example (N : ℕ) (β ν : ℝ) (hβ : 0 < β) (hν : -1 < ν) :
    IsProbabilityMeasure (laguerreLaw N β ν) := by
  constructor
  apply normalize_univ
  · rw [laguerreNormalization N β ν hβ hν]
    exact ENNReal.ofReal_ne_zero_iff.mpr (laguerreGammaMass_pos N hβ hν)
  · rw [laguerreNormalization N β ν hβ hν]
    exact ENNReal.ofReal_ne_top

example (N : ℕ) (β ν : ℝ) (hβ : 0 < β) (hν : -1 < ν) :
    (N.factorial : ℝ≥0∞) *
      weightedLaw (descendingChamber N ∩ positiveBox N) (laguerreWeight β ν) univ =
        ENNReal.ofReal (laguerreGammaMass N β ν) := by
  let w : Tuple N → ℝ≥0∞ :=
    (positiveBox N).indicator fun x => ENNReal.ofReal (laguerreWeight β ν x)
  have hperm (σ : Equiv.Perm (Fin N)) (x : Tuple N) : w (x ∘ σ) = w x := by
    have hs : x ∘ σ ∈ positiveBox N ↔ x ∈ positiveBox N := by
      constructor
      · intro h i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
      · intro h i
        exact h (σ i)
    by_cases hx : x ∈ positiveBox N
    · simp only [w, indicator_of_mem hx, indicator_of_mem (hs.mpr hx)]
      have hv := (sq_eq_sq_iff_abs_eq_abs _ _).mp
        (CauchyMoments.eigenvalueVandermonde_sq_comp_perm x σ)
      unfold laguerreWeight
      simp only [vandermondePower_eq_cauchyVandermonde, hv]
      congr 2
      exact Equiv.prod_comp σ (fun i => x i ^ ν * Real.exp (-x i))
    · simp [w, hx, mt hs.mp hx]
  have hzero (x : Tuple N) (hx : ¬Function.Injective x) : w x = 0 := by
    by_cases hpos : x ∈ positiveBox N
    · simp [w, hpos, laguerreWeight, vandermondePower_eq_cauchyVandermonde,
        CauchyMoments.eigenvalueVandermonde_eq_zero_of_not_injective x hx, Real.zero_rpow hβ.ne']
    · simp [w, hpos]
  have hl : (∫⁻ x, w x) = weightedLaw (positiveBox N) (laguerreWeight β ν) univ := by
    simp only [w, lintegral_indicator (measurableSet_positiveBox N), weightedLaw,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hc : (∫⁻ x in descendingChamber N, w x) =
      weightedLaw (descendingChamber N ∩ positiveBox N) (laguerreWeight β ν) univ := by
    simp only [w, lintegral_indicator (measurableSet_positiveBox N),
      Measure.restrict_restrict (measurableSet_positiveBox N), inter_comm (positiveBox N),
      weightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := lintegral_symmetric_eq_factorial_mul_descendingChamber w hperm hzero
  rw [hl, hc, laguerreNormalization N β ν hβ hν] at h
  exact h.symm

example (β ν : ℝ) (hβ : 0 < β) (hν : -1 < ν) :
    ∃! μ : ProbabilityMeasure ℝ, IsLaguerreLimit β ν μ := by
  let η : OV.Ensembles.ILParameter := ⟨ν, hν⟩
  refine ⟨laguerreTraceLimitLaw β hβ η, laguerreTraceLimitLaw_isLaguerreLimit β hβ η, ?_⟩
  intro μ hμ
  exact isTraceLimitLaw_unique hμ (laguerreTraceLimitLaw_isLaguerreLimit β hβ η)

/-- Proposition 5.5 in the native inverse-row convention, with the corrected
Jack factors and the factor contributed by `x ↦ 2/x`. -/
example (N : ℕ) (hN : 0 < N) (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) (r : ℕ) (hr : (r : ℝ) - 1 < ν.value) :
    (∫ a : OV.InterlacingArray, (a.row N).sum ^ r
      ∂(OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw β hβ ν :
        Measure OV.InterlacingArray)) = (2 : ℝ) ^ r * laguerreFiniteJackFormula N β ν.value r := by
  have hp : Measurable (fun x : ℝ => x ^ r) := measurable_id.pow_const r
  have ha : Measurable (fun a : OV.InterlacingArray => (a.row N).sum / 2) :=
    (measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row N)).div_const _
  have h := congrArg (fun μ : Measure ℝ => ∫ x : ℝ, x ^ r ∂μ)
    (laguerreReciprocalTraceTransport N β hβ ν)
  rw [integral_map (measurable_reciprocalTrace N).aemeasurable hp.aestronglyMeasurable,
    integral_map ha.aemeasurable hp.aestronglyMeasurable,
    laguerreFiniteJackMoments N β ν.value r hN hβ hr] at h
  simp only [div_pow, integral_div] at h
  exact ((div_eq_iff (by positivity : (2 : ℝ) ^ r ≠ 0)).mp h.symm).trans (mul_comm _ _)

end

end CircJacMoments.StatementAudit
