module

public import CircJacMoments.JackLaguerreOperators
public import CircJacMoments.LaguerreJackIntegrationByParts
import CircJacMoments.EnsembleMeasures
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Ordinary Laguerre averages of the normalized monic Jack polynomials.
The generator lowers one box. Its coefficients cancel the adjacent
Pochhammer ratios, leaving the checked sum of the removal weights. -/

@[expose] public section

open CBetaE Finset MeasureTheory MvPolynomial
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

def laguerreJackGamma {n : ℕ} (θ ν : ℝ) (top : Signature n) : ℝ :=
  ∏ i : Fin n,
    Real.Gamma (ν + 1 + θ * ((n - 1 - i.val : ℕ) : ℝ) + top.val i) /
      Real.Gamma (ν + 1 + θ * ((n - 1 - i.val : ℕ) : ℝ))

private theorem laguerreJackGamma_zero (n : ℕ) {θ ν : ℝ} (hθ : 0 < θ) (hν : -1 < ν) :
    laguerreJackGamma θ ν (constantSignature n 0) = 1 := by
  unfold laguerreJackGamma
  apply Finset.prod_eq_one
  intro i _
  have ha : 0 < ν + 1 + θ * ((n - 1 - i.val : ℕ) : ℝ) := by
    have hν' : 0 < ν + 1 := by linarith
    positivity
  simp [constantSignature, (Real.Gamma_pos_of_pos ha).ne']

private theorem laguerreJackGamma_lower_mul {n : ℕ} {θ ν : ℝ} (hθ : 0 < θ) (hν : -1 < ν)
    (top : Signature n) (i : top.LowerIndex) :
    (ν + signatureSpectralNode θ top i.val) *
      laguerreJackGamma θ ν (top.lower i.val i.property) = laguerreJackGamma θ ν top := by
  let a (j : Fin n) : ℝ := ν + 1 + θ * ((n - 1 - j.val : ℕ) : ℝ)
  let f (b : Signature n) (j : Fin n) := Real.Gamma (a j + b.val j) / Real.Gamma (a j)
  let low := top.lower i.val i.property
  have hi : 1 ≤ top.val i.val := Nat.one_le_of_lt i.property.1
  have hn (j : Fin n) (hj : j ≠ i.val) : f low j = f top j := by
    simp [f, low, hj]
  have he : f top i.val = (ν + signatureSpectralNode θ top i.val) * f low i.val := by
    unfold f
    have hh : a i.val + (top.val i.val : ℝ) = a i.val + (low.val i.val : ℝ) + 1 := by
      simp only [low, Signature.lower_val, ite_true]
      rw [Nat.cast_sub hi, Nat.cast_one]
      ring
    rw [hh, Real.Gamma_add_one]
    · simp only [a, low, Signature.lower_val, ite_true, signatureSpectralNode]
      rw [Nat.cast_sub hi, Nat.cast_one]
      ring
    · have hp : 0 < ν + 1 := by linarith
      exact (show 0 < a i.val + (low.val i.val : ℝ) by dsimp only [a]; positivity).ne'
  change (ν + signatureSpectralNode θ top i.val) * (∏ j, f low j) = ∏ j, f top j
  rw [← prod_erase_mul univ (f low) (mem_univ i.val), ← prod_erase_mul univ (f top) (mem_univ i.val)]
  rw [prod_congr rfl (fun j hj => hn j (mem_erase.mp hj).1), he]
  ring

private theorem jackEuler_sum_normalized {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) :
    (∑ i, jackEuler i (normalizedJackPolynomial θ hθ top)) =
      C (rowSum top.val : ℝ) * normalizedJackPolynomial θ hθ top := by
  unfold normalizedJackPolynomial
  simp_rw [jackEuler_C_mul, ← mul_sum, sum_jackEuler_source hθ top]
  ring

private theorem laguerreJackGenerator_eq {n : ℕ} (θ ν : ℝ) (p : symmetricSubalgebra (Fin n) ℝ) :
    laguerreJackGenerator θ ν p = jackD1 θ p + C (ν + 1) * jackE0 p.val -
      ∑ i, jackEuler i p.val := by
  simp only [laguerreJackGenerator, jackD1, jackE0, sum_sub_distrib, sum_add_distrib, mul_sum]
  ring

/-- The action of the Laguerre generator on the normalized Jack basis. -/
theorem laguerreJackGenerator_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (ν : ℝ) (top : Signature n) :
    laguerreJackGenerator θ ν (symmetricNormalizedJackPolynomial θ hθ top) =
      (∑ k : top.LowerIndex, C (jackSpectralLoweringWeight θ top k.val *
        (ν + signatureSpectralNode θ top k.val)) *
          normalizedJackPolynomial θ hθ (top.lower k.val k.property)) -
      C (rowSum top.val : ℝ) * normalizedJackPolynomial θ hθ top := by
  rw [laguerreJackGenerator_eq, jackD1_normalizedJackPolynomial]
  change _ + C (ν + 1) * jackE0 (normalizedJackPolynomial θ hθ top) -
    (∑ i, jackEuler i (normalizedJackPolynomial θ hθ top)) = _
  rw [jackEuler_sum_normalized, jackE0_normalizedJackPolynomial, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [map_add, map_sub, map_mul, map_one, mul_add, mul_sub, add_mul, sub_mul]
  ring

/-- The exact ordinary Laguerre Jack average for all `θ>0` and `ν>−1`. -/
theorem integral_eval_normalizedJackPolynomial_laguerreLaw {n : ℕ} {θ ν : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν) (top : Signature n) :
    (∫ x, eval x (normalizedJackPolynomial θ hθ top) ∂laguerreLaw n (2 * θ) ν) =
       laguerreJackGamma θ ν top := by
  suffices ∀ d (a : Signature n), rowSum a.val = d →
      (∫ x, eval x (normalizedJackPolynomial θ hθ a) ∂laguerreLaw n (2 * θ) ν) =
        laguerreJackGamma θ ν a from this _ top rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha
    let μ := laguerreLaw n (2 * θ) ν
    by_cases h0 : d = 0
    · have hsum := ha.trans h0
      have he : a = constantSignature n 0 := by
        apply Subtype.ext
        funext i
        have hh : a.val i ≤ rowSum a.val := single_le_sum (fun j _ => Nat.zero_le (a.val j)) (mem_univ i)
        exact Nat.eq_zero_of_le_zero (hh.trans_eq hsum)
      subst a
      rw [laguerreJackGamma_zero n hθ hν]
      have hβ : 0 < 2 * θ := by positivity
      let : IsProbabilityMeasure (laguerreLaw n (2 * θ) ν) := ⟨by
        apply normalize_univ
        · rw [laguerreNormalization n (2 * θ) ν hβ hν]
          exact ENNReal.ofReal_ne_zero_iff.mpr (laguerreGammaMass_pos n hβ hν)
        · rw [laguerreNormalization n (2 * θ) ν hβ hν]
          exact ENNReal.ofReal_ne_top⟩
      simp [normalizedJackPolynomial, jackPolynomial_constantSignature]
    let P (k : a.LowerIndex) := normalizedJackPolynomial θ hθ (a.lower k.val k.property)
    let b (k : a.LowerIndex) := jackSpectralLoweringWeight θ a k.val
    let c (k : a.LowerIndex) := b k * (ν + signatureSpectralNode θ a k.val)
    let Q := normalizedJackPolynomial θ hθ a
    have hz := integral_eval_laguerreJackGenerator_eq_zero hθ hν
      (symmetricNormalizedJackPolynomial θ hθ a)
    rw [laguerreJackGenerator_normalizedJackPolynomial] at hz
    simp only [map_sub, map_mul, map_sum, eval_C] at hz
    have hint (k : a.LowerIndex) :
        Integrable (fun x => c k * eval x (P k)) μ :=
      (integrable_eval_laguerreLaw hθ hν (P k)).const_mul _
    change (∫ x, (∑ k : a.LowerIndex, c k * eval x (P k)) -
      (rowSum a.val : ℝ) * eval x Q ∂μ) = 0 at hz
    rw [integral_sub (integrable_finsetSum _ (fun k _ => hint k))
      ((integrable_eval_laguerreLaw hθ hν Q).const_mul _),
      integral_finsetSum _ (fun k _ => hint k), integral_const_mul] at hz
    simp_rw [integral_const_mul] at hz
    have hi (k : a.LowerIndex) : (∫ x, eval x (P k) ∂μ) =
        laguerreJackGamma θ ν (a.lower k.val k.property) := by
      apply ih (rowSum (a.lower k.val k.property).val) _ _ rfl
      have hr := a.rowSum_lower_add_one k.val k.property
      omega
    simp_rw [hi] at hz
    have hf (k : a.LowerIndex) : c k * laguerreJackGamma θ ν (a.lower k.val k.property) =
        b k * laguerreJackGamma θ ν a := by
      dsimp only [c]
      rw [mul_assoc, laguerreJackGamma_lower_mul hθ hν a k]
    simp_rw [hf, ← sum_mul, show (∑ k : a.LowerIndex, b k) = (rowSum a.val : ℝ) from
      sum_jackSpectralLoweringWeight hθ a] at hz
    have hd : (rowSum a.val : ℝ) ≠ 0 := by rw [ha]; exact_mod_cast h0
    apply mul_left_cancel₀ hd
    exact (sub_eq_zero.mp hz).symm

end

end CircJacMoments
