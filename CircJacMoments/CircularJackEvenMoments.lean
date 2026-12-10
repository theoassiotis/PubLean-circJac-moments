module

public import CircJacMoments.CircularJackMomentBridge
public import CircJacMoments.CircularJackRectangularTranslation
public import CircJacMoments.ForresterRectangularCoefficient
public import CircJacMoments.ForresterMomentCentering

/-! The direct circular proof of the integer seed in Section 4.
Squarefree coefficients of the normalized rectangle give the shifted
trace powers, and binomial centering gives the finite scaled moments. -/

@[expose] public section

open CBetaE Finset MeasureTheory MvPolynomial
open scoped BigOperators

namespace CircJacMoments

noncomputable section

private theorem scaled_coeff_translate_one_rectangular {β : ℝ} (hβ : 0 < β)
    (N s : ℕ) (A : Finset (Fin (2 * s))) :
    (2 / (N : ℝ)) ^ A.card *
        (eval₂Hom C (fun i => 1 + X i)
          (normalizedJackPolynomial (β / 2)⁻¹ (inv_pos.mpr (by positivity : 0 < β / 2))
            (rectangularSignature N s))).coeff (jackSquarefreeExponent A) =
      (A.card.factorial : ℝ) * forresterScaledJackCoefficient N β s A.card := by
  have h := scaled_coeff_translate_normalizedJackPolynomial_rectangular hβ N s A
  rw [← mul_div_assoc] at h
  rw [mul_comm (A.card.factorial : ℝ)]
  exact (div_eq_iff (by positivity : (A.card.factorial : ℝ) ≠ 0)).mp h

/-- The finite shifted-trace moments at every positive beta and integer tilt,
with exactly the scaling of Forrester's finite Jack coefficients. -/
theorem scaled_shiftedTraceMoment_eq_forresterCoefficient {N : ℕ}
    {β : ℝ} (hβ : 0 < β) {s k : ℕ} (hk : k ≤ 2 * s) :
    ((2 : ℂ) / (N : ℂ)) ^ k *
      (∫ x : Tuple N, forresterShiftedTrace x ^ k
        ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
      (k.factorial : ℂ) * (forresterScaledJackCoefficient N β s k : ℂ) := by
  let A : Finset (Fin (2 * s)) := Finset.univ.map (Fin.castLEEmb hk)
  have hA : A.card = k := by simp [A]
  have hθ : 0 < β / 2 := by positivity
  have h := integral_huaPickrell_affineTrace_pow_eq_normalizedJackCoeff N s hθ A
  rw [show 2 * (β / 2) = β by ring] at h
  have hm :
      (∫ x : Tuple N, forresterShiftedTrace x ^ A.card
        ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
        (((eval₂Hom C (fun i => 1 + X i)
          (normalizedJackPolynomial (β / 2)⁻¹ (inv_pos.mpr hθ)
            (rectangularSignature N s))).coeff (jackSquarefreeExponent A) : ℝ) : ℂ) := by
    simpa only [forresterShiftedTrace, Complex.ofReal_natCast] using h
  have hf :
      ((2 : ℂ) / (N : ℂ)) ^ A.card *
        (∫ x : Tuple N, forresterShiftedTrace x ^ A.card
          ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
        (A.card.factorial : ℂ) * (forresterScaledJackCoefficient N β s A.card : ℂ) := by
    rw [hm]
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using
      congrArg Complex.ofReal (scaled_coeff_translate_one_rectangular hβ N s A)
  simpa only [hA] using hf

/-- The finite even moments at every positive beta and integer tilt. -/
theorem forresterFiniteEvenMoments : ForresterFiniteEvenMoments := by
  intro N β s h hN hβ hh
  apply evenTraceMoment_of_shiftedTraceMoments hN hβ.le hh
  intro k hk
  exact scaled_shiftedTraceMoment_eq_forresterCoefficient hβ (hk.trans (Nat.mul_le_mul_left 2 hh))

/-- The integer slice of Theorem 2.4, obtained from the finite circular average. -/
theorem forresterIntegerLimit : ForresterIntegerLimit :=
  forresterIntegerLimit_of_finiteEvenMoments forresterFiniteEvenMoments

/-- The integer even-moment seed used in the rationality step of Section 4. -/
theorem forresterEvenMomentAgreement : ForresterEvenMomentAgreement :=
  forresterIntegerSeed forresterIntegerLimit

/-- The convergence, Barnes normalization and explicit even moments in
Theorem 1.1, with the Section 4 integer seed discharged. -/
theorem theorem1_1 : Theorem1_1 :=
  theorem1_1_of_forrester forresterIntegerLimit

/-- Corollary 1.2 with the even-moment input discharged. -/
theorem corollary1_2 : Corollary1_2 :=
  corollary1_2_of_evenMoments theorem1_1.2.2


end

end CircJacMoments
