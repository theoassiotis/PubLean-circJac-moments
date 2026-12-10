module

public import CircJacMoments.JackTranslation
public import CircJacMoments.JackPrincipalRaising
public import CircJacMoments.JackLoweringPadding
import CBetaE.EulerPairSums
import CBetaE.PieriRationalKernel

/-! Normalized one-box differentiation and evaluation at the all-ones point. -/

@[expose] public section

open CBetaE Finset MvPolynomial
open scoped BigOperators Classical

namespace CircJacMoments

noncomputable section

def normalizedJackPolynomial {n : ℕ} (θ : ℝ) (hθ : 0 < θ) (top : Signature n) :
    JackPolynomial n :=
  C (jackPrincipalSignature θ top)⁻¹ * jackPolynomial θ hθ top

theorem jackE0_C_mul {n : ℕ} (c : ℝ) (p : JackPolynomial n) :
    jackE0 (C c * p) = C c * jackE0 p := by
  simp only [jackE0, pderiv_C_mul, mul_sum]

private theorem complement_signatureSpectralNode {n q : ℕ} (θ : ℝ) (top : Signature n)
    (hq : ∀ i, top.val i ≤ q) (i : Fin n) :
    signatureSpectralNode θ (top.complement q) i.rev =
      (q : ℝ) + θ * ((n - 1 : ℕ) : ℝ) - signatureSpectralNode θ top i := by
  have hri : i.rev.val = n - 1 - i.val := by rw [Fin.val_rev]; omega
  have hrev : n - 1 - i.rev.val = i.val := by rw [hri]; omega
  have hs : (n - 1 - i.val) + i.val = n - 1 := by omega
  have hsR : ((n - 1 - i.val : ℕ) : ℝ) + (i.val : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hs
  have hval : (top.complement q).val i.rev = q - top.val i := by
    change q - top.val i.rev.rev = _
    rw [Fin.rev_rev]
  simp only [signatureSpectralNode, hval, hrev, Nat.cast_sub (hq i)]
  rw [← hsR]
  ring

private theorem complement_spectralRaiseWeight {n q : ℕ} (θ : ℝ) (top : Signature n)
    (hq : ∀ i, top.val i ≤ q) (i : Fin n) :
    signatureSpectralNode θ top i * spectralRaiseWeight θ (top.complement q) i.rev =
      jackSpectralLoweringWeight θ top i := by
  unfold jackSpectralLoweringWeight spectralRaiseWeight
  congr 1
  rw [CBetaE.prod_univ_erase_eq_ite, CBetaE.prod_univ_erase_eq_ite]
  rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin n => if j ≠ i.rev then
    (signatureSpectralNode θ (top.complement q) i.rev - signatureSpectralNode θ
      (top.complement q) j + θ) /
    (signatureSpectralNode θ (top.complement q) i.rev -
      signatureSpectralNode θ (top.complement q) j) else 1)]
  apply prod_congr rfl
  intro j _
  simp only [Fin.revPerm_apply, ne_eq, Fin.rev_inj, complement_signatureSpectralNode θ top hq]
  split_ifs
  · rfl
  · have hd :
      (q : ℝ) + θ * ((n - 1 : ℕ) : ℝ) - signatureSpectralNode θ top i -
        ((q : ℝ) + θ * ((n - 1 : ℕ) : ℝ) - signatureSpectralNode θ top j) =
        -(signatureSpectralNode θ top i - signatureSpectralNode θ top j) := by ring
    rw [hd, show - (signatureSpectralNode θ top i - signatureSpectralNode θ top j) + θ =
      - (signatureSpectralNode θ top i - signatureSpectralNode θ top j - θ) by ring, neg_div_neg_eq]

/-- Exact derivative in the all-ones direction of each normalized monic Jack. -/
theorem jackE0_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (top : Signature n) :
    jackE0 (normalizedJackPolynomial θ hθ top) =
      ∑ k : top.LowerIndex, C (jackSpectralLoweringWeight θ top k.val) *
        normalizedJackPolynomial θ hθ (top.lower k.val k.property) := by
  let q := rowSum top.val
  have hq (i : Fin n) : top.val i ≤ q := single_le_sum (fun j _ => Nat.zero_le (top.val j)) (mem_univ i)
  unfold normalizedJackPolynomial
  rw [jackE0_C_mul, jackE0_jackPolynomial_of_complement hθ top hq, mul_sum]
  apply sum_congr rfl
  intro k _
  let a := top.lower k.val k.property
  have ha (i : Fin n) : a.val i ≤ q := (Nat.sub_le _ _).trans (hq i)
  have hpr := oneBoxHookProduct_mul_jackPrincipalSignature_raise hθ (top.complement q)
    k.val.rev ((complement_canRaise_iff top hq k.val).mpr k.property.2)
  rw [← complement_lower_eq_raise top hq k.val k.property,
    jackPrincipalSignature_complement hθ top hq,
    jackPrincipalSignature_complement hθ a ha] at hpr
  simp only [← mul_assoc, ← map_mul]
  congr 2
  have hw := complement_spectralRaiseWeight θ top hq k.val
  rw [← hw]
  have hp := (jackPrincipalSignature_pos hθ top).ne'
  have hpa := (jackPrincipalSignature_pos hθ a).ne'
  change (jackPrincipalSignature θ top)⁻¹ *
      signatureSpectralNode θ top k.val * oneBoxHookProduct θ (top.complement q) k.val.rev =
    (signatureSpectralNode θ top k.val * spectralRaiseWeight θ (top.complement q) k.val.rev) *
      (jackPrincipalSignature θ a)⁻¹
  field_simp [hp, hpa]
  linear_combination signatureSpectralNode θ top k.val * hpr

private theorem eval_ones_jackE0 {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (top : Signature n) :
    eval (fun _ => 1) (jackE0 (jackPolynomial θ hθ top)) =
      (rowSum top.val : ℝ) * eval (fun _ => 1) (jackPolynomial θ hθ top) := by
  have h := congrArg (eval (fun _ => 1)) (sum_jackEuler_source hθ top)
  simpa only [jackE0, jackEuler, map_sum, map_mul, eval_X, one_mul, eval_C] using h

/-- The normalization by the explicit hook product is the evaluation at ones. -/
theorem eval_ones_normalizedJackPolynomial {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (top : Signature n) :
    eval (fun _ => 1) (normalizedJackPolynomial θ hθ top) = 1 := by
  suffices ∀ d (top : Signature n), rowSum top.val = d →
      eval (fun _ => 1) (normalizedJackPolynomial θ hθ top) = 1 from this _ top rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha
    by_cases h0 : d = 0
    · have hsum := ha.trans h0
      have he : a = constantSignature n 0 := by
        apply Subtype.ext
        funext i
        have hh : a.val i ≤ rowSum a.val := single_le_sum (fun j _ => Nat.zero_le (a.val j)) (mem_univ i)
        exact Nat.eq_zero_of_le_zero (hh.trans_eq hsum)
      subst a
      simp [normalizedJackPolynomial, jackPolynomial_constantSignature]
    have hpos : (rowSum a.val : ℝ) ≠ 0 := by rw [ha]; exact_mod_cast h0
    apply mul_left_cancel₀ hpos
    have h := congrArg (eval (fun _ => 1)) (jackE0_normalizedJackPolynomial hθ a)
    rw [normalizedJackPolynomial, jackE0_C_mul, map_mul, eval_C, eval_ones_jackE0 hθ a] at h
    simp only [map_sum, map_mul, eval_C] at h
    have he (k : a.LowerIndex) :
        eval (fun _ => 1) (normalizedJackPolynomial θ hθ (a.lower k.val k.property)) = 1 := by
      apply ih (rowSum (a.lower k.val k.property).val) _ _ rfl
      have hr := a.rowSum_lower_add_one k.val k.property
      omega
    simp only [he, mul_one, sum_jackSpectralLoweringWeight hθ a] at h
    simp only [normalizedJackPolynomial, map_mul, eval_C, mul_one]
    linarith only [h, mul_left_comm (rowSum a.val : ℝ) (jackPrincipalSignature θ a)⁻¹
      (eval (fun _ => 1) (jackPolynomial θ hθ a))]

theorem eval_ones_jackPolynomial_eq_principal {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) :
    eval (fun _ => 1) (jackPolynomial θ hθ top) = jackPrincipalSignature θ top := by
  have h := eval_ones_normalizedJackPolynomial hθ top
  simp only [normalizedJackPolynomial, map_mul, eval_C, inv_mul_eq_div] at h
  simpa only [one_mul] using (div_eq_iff (jackPrincipalSignature_pos hθ top).ne').mp h

end

end CircJacMoments
