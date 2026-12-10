module

public import CBetaE.PieriInterpolationIdentity
public import CBetaE.PieriSpectralNodes
public import CircJacMoments.JackBoxRemoval
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

/-! The weighted residue identity for a one-box lowering step. The
interpolation uses the same nodes as `CBetaE.sum_shifted_node_products`,
with one additional polynomial coefficient. -/

@[expose] public section

open Polynomial Finset
open scoped BigOperators

namespace CircJacMoments

private theorem coeff_taylor_sub_pred_pred (P : ℝ[X]) {n : ℕ} (hP : P.natDegree = n)
    (hn : 2 ≤ n) (θ : ℝ) :
    (taylor (-θ) P - P).coeff (n - 2) =
      (-θ) * ((n : ℝ) - 1) * P.coeff (n - 1) + θ ^ 2 * (n.choose 2 : ℝ) * P.coeff n := by
  let H := hasseDeriv (n - 2) P
  have hd : H.natDegree < 3 := by
    have hh := natDegree_hasseDeriv_le P (n - 2)
    rw [hP] at hh
    change (hasseDeriv (n - 2) P).natDegree < 3
    omega
  have hEq : H.eval (-θ) = H.coeff 0 + H.coeff 1 * (-θ) + H.coeff 2 * (-θ) ^ 2 := by
    conv_lhs => rw [H.as_sum_range_C_mul_X_pow' hd]
    simp [Finset.sum_range_succ, add_assoc]
  have h0 : H.coeff 0 = P.coeff (n - 2) := by simp [H, hasseDeriv_coeff]
  have h1 : H.coeff 1 = ((n : ℝ) - 1) * P.coeff (n - 1) := by
    have hChoose : (n - 1).choose (n - 2) = n - 1 := by
      rw [show n - 2 = n - 1 - 1 by omega, Nat.choose_symm (by omega : 1 ≤ n - 1),
        Nat.choose_one_right]
    dsimp [H]
    rw [hasseDeriv_coeff, show 1 + (n - 2) = n - 1 by omega, hChoose,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h2 : H.coeff 2 = (n.choose 2 : ℝ) * P.coeff n := by
    dsimp [H]
    rw [hasseDeriv_coeff, show 2 + (n - 2) = n by omega, Nat.choose_symm hn]
  rw [coeff_sub, taylor_coeff]
  change H.eval (-θ) - P.coeff (n - 2) = _
  rw [hEq, h0, h1, h2]
  ring

/-- The first moment of the uniform negative-shift interpolation weights. -/
theorem sum_weighted_uniform_lowering_products {I : Type*} [DecidableEq I]
    (s : Finset I) (x : I → ℝ) (hx : Set.InjOn x s) {θ : ℝ} (hθ : 0 < θ) :
    (∑ i ∈ s, x i * ∏ j ∈ s.erase i, (x i - x j - θ) / (x i - x j)) =
      (∑ i ∈ s, x i) - θ * (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 := by
  by_cases hn : 2 ≤ s.card
  · let n := s.card
    have hn0 : 0 < n := by omega
    let P : ℝ[X] := ∏ i ∈ s, (X - C (x i))
    let Q : ℝ[X] := ∏ i ∈ s, (X - C (x i + θ))
    let R := Q - P
    let A : ℝ := (n : ℝ) * θ
    let S := X * R + C A * P
    have hP : P.Monic := monic_prod_X_sub_C x s
    have hQ : Q.Monic := monic_prod_X_sub_C (fun i => x i + θ) s
    have hNP : P.natDegree = n := natDegree_finsetProd_X_sub_C_eq_card s x
    have hdP : P.degree = n := by rw [degree_eq_natDegree hP.ne_zero, hNP]
    have hdQ : Q.degree = n := by
      rw [degree_eq_natDegree hQ.ne_zero]
      exact_mod_cast (natDegree_finsetProd_X_sub_C_eq_card s (fun i => x i + θ))
    have hRdeg : R.degree < n := by
      rw [← hdQ]
      exact degree_sub_lt_left (hdQ.trans hdP.symm) hQ.ne_zero (hQ.leadingCoeff.trans hP.leadingCoeff.symm)
    have hP0 : P.coeff n = 1 := hNP ▸ hP.coeff_natDegree
    have hP1 : P.coeff (n - 1) = -(∑ i ∈ s, x i) := prod_X_sub_C_coeff_card_pred s x hn0
    have hR1 : R.coeff (n - 1) = -A := by
      unfold R
      rw [coeff_sub, hP1]
      change (∏ i ∈ s, (X - C (x i + θ)) : ℝ[X]).coeff (s.card - 1) - _ = _
      rw [prod_X_sub_C_coeff_card_pred s (fun i => x i + θ) hn0, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      unfold A n
      ring
    have hSdeg : S.degree < n := by
      apply (degree_lt_iff_coeff_zero S n).2
      intro k hk
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [S, coeff_add, coeff_X_mul, coeff_C_mul]
      by_cases hl : l + 1 = n
      · rw [show l.succ = n from hl, hP0, show l = n - 1 by omega, hR1]
        ring
      · have hRzero := (degree_lt_iff_coeff_zero R n).1 hRdeg l (by omega)
        have hPzero : P.coeff (l + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hNP]; omega)
        rw [hRzero, hPzero, mul_zero, add_zero]
    have hTranslate : Q = taylor (-θ) P := by
      unfold Q P
      rw [taylor_apply, Polynomial.prod_comp]
      simp only [sub_comp, X_comp, C_comp]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_add, map_neg]
      ring
    have hScoeff : S.coeff (n - 1) = -θ * (∑ i ∈ s, x i) + θ ^ 2 * (n.choose 2 : ℝ) := by
      unfold S
      rw [coeff_add, coeff_C_mul, hP1, show n - 1 = n - 2 + 1 by omega, coeff_X_mul]
      unfold R
      rw [hTranslate, coeff_taylor_sub_pred_pred P hNP hn θ, hP0, hP1]
      unfold A
      ring
    have heval (i : I) (hi : i ∈ s) :
        S.eval (x i) = (-θ) * x i * ∏ j ∈ s.erase i, (x i - x j - θ) := by
      have hp : P.eval (x i) = 0 := by
        simp only [P, eval_prod, eval_sub, eval_X, eval_C]
        apply Finset.prod_eq_zero hi
        exact sub_self _
      simp only [S, R, eval_add, eval_mul, eval_X, eval_C, eval_sub, hp, sub_zero, mul_zero, add_zero,
        Q, eval_prod]
      have he (j : I) : x i - (x j + θ) = x i - x j - θ := by ring
      simp_rw [he]
      rw [← Finset.mul_prod_erase s (fun j => x i - x j - θ) hi]
      simp only [sub_self, zero_sub]
      ring
    have hWeighted : S.coeff (n - 1) = (-θ) *
        (∑ i ∈ s, x i * ∏ j ∈ s.erase i, (x i - x j - θ) / (x i - x j)) := by
      rw [Lagrange.coeff_eq_sum hx hSdeg, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [heval i hi, Finset.prod_div_distrib]
      ring
    apply mul_left_cancel₀ (neg_ne_zero.mpr hθ.ne')
    rw [← hWeighted, hScoeff, Nat.cast_choose_two]
    unfold n
    ring
  · have hs : s.card = 0 ∨ s.card = 1 := by omega
    rcases hs with h | h
    · rw [Finset.card_eq_zero.mp h]
      simp
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simp

/-- The weighted negative-shift sum on the Jack spectral nodes is the size of the signature. -/
theorem sum_signatureSpectralNode_weighted_lowering {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : CBetaE.Signature n) :
    (∑ i : Fin n, CBetaE.signatureSpectralNode θ top i *
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (CBetaE.signatureSpectralNode θ top i - CBetaE.signatureSpectralNode θ top j - θ) /
          (CBetaE.signatureSpectralNode θ top i - CBetaE.signatureSpectralNode θ top j)) =
      (CBetaE.rowSum top.val : ℝ) := by
  have hRev (i : Fin n) : n - 1 - i.val = (Fin.revPerm i).val := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hSum : (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    simp_rw [hRev]
    rw [Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i.val : ℝ)),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) n, ← Nat.cast_sum, Finset.sum_range_id,
      ← Nat.choose_two_right, Nat.cast_choose_two]
  rw [sum_weighted_uniform_lowering_products Finset.univ _
    (CBetaE.signatureSpectralNode_strictAnti hθ top).injective.injOn hθ]
  simp only [CBetaE.signatureSpectralNode, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.card_univ, Fintype.card_fin, hSum, CBetaE.rowSum, Nat.cast_sum]
  ring

/-- A row that cannot lose a box has zero weighted negative-shift product. -/
theorem signatureSpectralNode_weighted_lowering_eq_zero {n : ℕ} (θ : ℝ)
    (top : CBetaE.Signature n) (i : Fin n)
    (hi : ¬ top.CanLower i) :
    CBetaE.signatureSpectralNode θ top i *
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (CBetaE.signatureSpectralNode θ top i - CBetaE.signatureSpectralNode θ top j - θ) /
          (CBetaE.signatureSpectralNode θ top i - CBetaE.signatureSpectralNode θ top j)) = 0 := by
  by_cases hNext : i.val + 1 < n
  · let j : Fin n := ⟨i.val + 1, hNext⟩
    have hij : i < j := show i.val < i.val + 1 by omega
    have hEq : top.val i = top.val j := by
      apply le_antisymm _ (top.property hij.le)
      by_contra! hlt
      apply hi
      refine ⟨(Nat.zero_le (top.val j)).trans_lt hlt, ?_⟩
      intro k hik
      have hjk : j ≤ k := show i.val + 1 ≤ k.val from hik
      exact (top.property hjk).trans_lt hlt
    have hShift : n - 1 - i.val = (n - 1 - j.val) + 1 := by
      change n - 1 - i.val = (n - 1 - (i.val + 1)) + 1
      omega
    have hZero : CBetaE.signatureSpectralNode θ top i -
        CBetaE.signatureSpectralNode θ top j - θ = 0 := by
      simp only [CBetaE.signatureSpectralNode, hEq, hShift, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩) (by rw [hZero, zero_div]),
      mul_zero]
  · have hRank : n - 1 - i.val = 0 := by have := i.isLt; omega
    have hRow : top.val i = 0 := by
      by_contra hRow
      apply hi
      refine ⟨Nat.pos_of_ne_zero hRow, ?_⟩
      intro j hij
      have := j.isLt
      have : i.val < j.val := hij
      omega
    simp [CBetaE.signatureSpectralNode, hRank, hRow]

/-- The normalization restricted to legal one-box removals. -/
theorem sum_lowerIndex_signatureSpectralNode_weighted_lowering {n : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (top : CBetaE.Signature n) :
    (∑ i : top.LowerIndex, CBetaE.signatureSpectralNode θ top i.val *
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i.val,
        (CBetaE.signatureSpectralNode θ top i.val - CBetaE.signatureSpectralNode θ top j - θ) /
          (CBetaE.signatureSpectralNode θ top i.val - CBetaE.signatureSpectralNode θ top j)) =
      (CBetaE.rowSum top.val : ℝ) := by
  classical
  let f (i : Fin n) := CBetaE.signatureSpectralNode θ top i *
    ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (CBetaE.signatureSpectralNode θ top i - CBetaE.signatureSpectralNode θ top j - θ) /
        (CBetaE.signatureSpectralNode θ top i - CBetaE.signatureSpectralNode θ top j)
  change (∑ i : top.LowerIndex, f i.val) = _
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter top.CanLower, f i := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
      · exact fun a _ b _ h => Subtype.ext h
      · intro i hi
        exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    _ = ∑ i : Fin n, f i := Finset.sum_filter_of_ne fun i _ hi => by
      by_contra hNot
      exact hi (signatureSpectralNode_weighted_lowering_eq_zero θ top i hNot)
    _ = _ := sum_signatureSpectralNode_weighted_lowering hθ top

end CircJacMoments
