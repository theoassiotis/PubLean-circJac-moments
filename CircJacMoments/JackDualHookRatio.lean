module

public import CircJacMoments.JackBoxRemoval
public import CircJacMoments.JackDualHookProduct
public import CircJacMoments.JackLoweringWeights

/-! The dual Jack hook ratio under deletion of a box. In spectral
coordinates the column factors of the Pieri coefficient cancel the
corresponding Gamma factors, leaving one rational node product. -/

@[expose] public section

open Finset
open scoped Classical BigOperators

namespace CircJacMoments

noncomputable section

open CBetaE

def dualGap (θ d : ℝ) : ℝ := Real.Gamma (d + 1 - θ) / Real.Gamma (d + 1)

private theorem dualGap_shift (θ d : ℝ) (h₁ : 0 < d + 1 - θ) (h₂ : 0 < d + 1) :
    dualGap θ (d + 1) / dualGap θ d = (d + 1 - θ) / (d + 1) := by
  unfold dualGap
  rw [show d + 1 + 1 - θ = (d + 1 - θ) + 1 by ring, Real.Gamma_add_one h₁.ne',
    Real.Gamma_add_one h₂.ne']
  field_simp [h₂.ne', (Real.Gamma_pos_of_pos h₁).ne', (Real.Gamma_pos_of_pos h₂).ne']

private theorem dualGap_ne_zero {θ d : ℝ} (hθ : 0 < θ) (hd : θ ≤ d) : dualGap θ d ≠ 0 := by
  unfold dualGap
  exact div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'

/-- Dual hook product in the spectral coordinates of a padded signature. -/
def spectralDualHook {N : ℕ} (θ : ℝ) (top : Signature N) : ℝ :=
  let x := signatureSpectralNode θ top
  (∏ i, Real.Gamma (x i + 1)) *
    ∏ i, ∏ j, if i < j then dualGap θ (x i - x j) else 1

theorem spectralDualHook_pos {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (top : Signature N) :
    0 < spectralDualHook θ top := by
  unfold spectralDualHook
  apply mul_pos
  · exact prod_pos fun i _ => Real.Gamma_pos_of_pos (by unfold signatureSpectralNode; positivity)
  · apply prod_pos
    intro i _
    apply prod_pos
    intro j _
    split_ifs with h
    · have hg := signatureSpectralNode_gap hθ top h
      unfold dualGap
      exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
    · exact zero_lt_one

private theorem spectralNode_lower {N : ℕ} (θ : ℝ) (top : Signature N) (k : Fin N)
    (hk : top.CanLower k) (i : Fin N) :
    signatureSpectralNode θ (top.lower k hk) i =
      signatureSpectralNode θ top i - if i = k then 1 else 0 := by
  unfold signatureSpectralNode
  rw [Signature.lower_val]
  split_ifs with hi
  · subst i
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk.1.ne'), Nat.cast_one]
    ring
  · simp

private theorem spectralNode_removable_gap {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature N) {k : Fin N} (hk : top.CanLower k) {j : Fin N} (hkj : k < j) :
    1 + θ ≤ signatureSpectralNode θ top k - signatureSpectralNode θ top j := by
  have hp : (top.val j : ℝ) + 1 ≤ (top.val k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (hk.2 j hkj)
  have hij : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hkj
  rw [signatureSpectralNode_sub]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (j.val : ℝ) - k.val by linarith) hθ.le]

/-- The normalized one-box Pieri coefficient for removal, written in
the spectral nodes of the larger signature. -/
theorem spectralDualHook_ratio_mul_oneBoxHook {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature N) (k : Fin N) (hk : top.CanLower k) :
    spectralDualHook θ top / spectralDualHook θ (top.lower k hk) *
        oneBoxHookProduct θ (top.lower k hk) k =
      signatureSpectralNode θ top k *
        ∏ j ∈ univ.erase k,
          (signatureSpectralNode θ top k - signatureSpectralNode θ top j - θ) /
            (signatureSpectralNode θ top k - signatureSpectralNode θ top j) := by
  let x := signatureSpectralNode θ top
  let y := signatureSpectralNode θ (top.lower k hk)
  let A (z : Fin N → ℝ) := ∏ i, Real.Gamma (z i + 1)
  let B (z : Fin N → ℝ) (i j : Fin N) := if i < j then dualGap θ (z i - z j) else 1
  let U (j : Fin N) := if k < j then (x k - x j - θ) / (x k - x j) else 1
  let L (i : Fin N) := if i < k then (x i - x k + 1) / (x i - x k + 1 - θ) else 1
  let H (i : Fin N) := if i < k then
    ((y i - y k - θ) * (y i - y k + θ - 1)) / ((y i - y k) * (y i - y k - 1)) else 1
  let W (j : Fin N) := (x k - x j - θ) / (x k - x j)
  have hGapX {i j : Fin N} (h : i < j) : θ ≤ x i - x j :=
    signatureSpectralNode_gap hθ top h
  have hy (i : Fin N) : y i = x i - if i = k then 1 else 0 := spectralNode_lower θ top k hk i
  have hyk : y k = x k - 1 := by simp [hy]
  have hApart : A x / A y = x k := by
    unfold A
    rw [← prod_div_distrib, prod_eq_single k]
    · have hxk : 0 < x k := by
        unfold x signatureSpectralNode
        exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hk.1) (by positivity)
      rw [hyk, sub_add_cancel, Real.Gamma_add_one hxk.ne',
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hxk).ne']
    · intro j _ hj
      rw [hy, ite_eq_right hj, sub_zero, div_self]
      exact (Real.Gamma_pos_of_pos (by unfold x signatureSpectralNode; positivity)).ne'
    · simp
  have hEntry (i j : Fin N) :
      B x i j / B y i j = (if i = k then U j else 1) * (if j = k then L i else 1) := by
    by_cases hij : i < j
    · simp only [B, ite_eq_left hij]
      by_cases hi : i = k
      · subst i
        have hrem := spectralNode_removable_gap hθ top hk hij
        change 1 + θ ≤ x k - x j at hrem
        rw [hy j, ite_eq_right hij.ne', sub_zero, hyk,
          show x k - 1 - x j = x k - x j - 1 by ring]
        have hs := dualGap_shift θ (x k - x j - 1) (by linarith) (by linarith)
        rw [sub_add_cancel] at hs
        simpa only [U, ite_eq_left hij, ite_eq_left rfl, ite_eq_right hij.ne', mul_one, ite_true] using hs
      · by_cases hj : j = k
        · subst j
          rw [hy i, ite_eq_right hi, sub_zero, hyk, show x i - (x k - 1) = x i - x k + 1 by ring]
          have hgap := hGapX hij
          have hs := dualGap_shift θ (x i - x k) (by linarith) (by linarith)
          have ht := congrArg Inv.inv hs
          simpa only [L, ite_eq_left hij, ite_eq_right hi, ite_eq_left rfl, one_mul, inv_div, ite_true] using ht
        · rw [hy i, hy j, ite_eq_right hi, ite_eq_right hj, sub_zero, sub_zero, div_self]
          · simp [hi, hj]
          · exact dualGap_ne_zero hθ (hGapX hij)
    · simp only [B, ite_eq_right hij, div_one]
      by_cases hi : i = k
      · subst i
        by_cases hj : j = k
        · subst j
          simp [U, L]
        · simp [U, hj, hij]
      · by_cases hj : j = k
        · subst j
          simp [L, hi, hij]
        · simp [hi, hj]
  have hBpart : ((∏ i, ∏ j, B x i j) / (∏ i, ∏ j, B y i j)) = (∏ j, U j) * ∏ i, L i := by
    simp_rw [← prod_div_distrib, hEntry]
    simp only [prod_mul_distrib]
    have hU : (∏ i : Fin N, ∏ j : Fin N, if i = k then U j else 1) = ∏ j, U j := by
      rw [prod_eq_single_of_mem k (mem_univ _)]
      · simp
      · intro i _ hi
        simp [hi]
    have hL : (∏ i : Fin N, ∏ j : Fin N, if j = k then L i else 1) = ∏ i, L i := by
      apply prod_congr rfl
      intro i _
      rw [prod_eq_single_of_mem k (mem_univ _)]
      · simp
      · intro j _ hj
        simp [hj]
    rw [hU, hL]
  change (A x * ∏ i, ∏ j, B x i j) / (A y * ∏ i, ∏ j, B y i j) * (∏ i, H i) =
    x k * ∏ j ∈ univ.erase k, W j
  rw [mul_div_mul_comm, hApart, hBpart, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  rw [← filter_ne', prod_filter]
  apply prod_congr rfl
  intro i _
  rcases lt_trichotomy i k with hi | rfl | hi
  · have hgap := hGapX hi
    simp only [U, L, H, W, ite_eq_right (not_lt_of_ge hi.le), ite_eq_left hi,
      hy i, hyk, ite_eq_right hi.ne, ite_eq_left hi.ne, sub_zero, one_mul]
    have hden₁ : x i - x k + 1 - θ ≠ 0 := by linarith
    have hden₂ : x i - (x k - 1) ≠ 0 := by linarith
    have hden₃ : x i - (x k - 1) - 1 ≠ 0 := by linarith
    have hden₄ : x k - x i ≠ 0 := by linarith
    field_simp [hden₁, hden₂, hden₃, hden₄]
    ring
  · simp [U, L, H]
  · simp [U, L, H, W, hi, hi.ne', not_lt_of_ge hi.le]

theorem spectralDualHook_jackDiagramSignature (κ : YoungDiagram) {N : ℕ}
    (hκ : κ.colLen 0 ≤ N) {θ : ℝ} (hθ : 0 < θ) :
    spectralDualHook θ (jackDiagramSignature N κ) =
      ∏ b ∈ κ.cells, ((arm κ b : ℝ) + 1 + θ * (leg κ b : ℝ)) := by
  rw [jackDualHookProduct_eq_spectralGamma κ hκ hθ, spectralDualHook]
  have hnode (i : Fin N) :
      signatureSpectralNode θ (jackDiagramSignature N κ) i =
        jackSpectralCoordinate N θ κ i.val := by
    unfold signatureSpectralNode jackSpectralCoordinate
    change (κ.rowLen i.val : ℝ) + θ * ((N - 1 - i.val : ℕ) : ℝ) =
      (κ.rowLen i.val : ℝ) + ((N : ℝ) - 1 - i.val) * θ
    have hn := i.isLt
    have hi : N - 1 - i.val + (i.val + 1) = N := by omega
    have he := congrArg (fun d : ℕ => (d : ℝ)) hi
    push_cast at he
    rw [show ((N - 1 - i.val : ℕ) : ℝ) = (N : ℝ) - 1 - i.val by linarith]
    ring
  simp_rw [hnode, Fin.lt_def]
  let z := jackSpectralCoordinate N θ κ
  let G (i : ℕ) : ℝ := ∏ j : Fin N, if i < j.val then dualGap θ (z i - z j.val) else 1
  change ((∏ i : Fin N, Real.Gamma (z i.val + 1)) * ∏ i : Fin N, G i.val) = _
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => Real.Gamma (z i + 1)) N,
    Fin.prod_univ_eq_prod_range G N]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  unfold G
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => if i < j then dualGap θ (z i - z j) else 1) N,
    ← prod_filter]
  have he : (range N).filter (fun j => i < j) = Ico (i + 1) N := by
    ext j
    simp [and_comm]
  rw [he]
  rfl

theorem jackCScale_eq_factorial_div_spectralDualHook {N r : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (p : Nat.Partition r) (hp : p ∈ jackPartitions N r) :
    jackCScale θ p = (r.factorial : ℝ) /
      spectralDualHook θ (jackDiagramSignature N (YoungDiagram.ofPartition p)) := by
  let κ := YoungDiagram.ofPartition p
  have hκ : κ.colLen 0 ≤ N := (mem_filter.mp hp).2
  rw [spectralDualHook_jackDiagramSignature κ hκ hθ]
  have he : (∏ b ∈ κ.cells, ((1 / θ) * ((arm κ b : ℝ) + 1) + leg κ b)) =
      (1 / θ) ^ r * ∏ b ∈ κ.cells, ((arm κ b : ℝ) + 1 + θ * (leg κ b : ℝ)) := by
    rw [← YoungDiagram.card_ofPartition p]
    change _ = (1 / θ) ^ κ.cells.card * _
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    field_simp
  unfold jackCScale
  change (r.factorial : ℝ) * (1 / θ) ^ r / (∏ b ∈ κ.cells,
    ((1 / θ) * ((arm κ b : ℝ) + 1) + leg κ b)) = _
  rw [he, mul_comm ((1 / θ) ^ r), mul_div_mul_right _ _ (pow_ne_zero _ (one_div_ne_zero hθ.ne'))]

/-- One-box deletion gives exactly the recurrence for reciprocal dual hooks. -/
theorem sum_spectralDualHook_inverse_mul_oneBoxHook {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature N) :
    (∑ k : top.LowerIndex,
      (spectralDualHook θ (top.lower k.val k.property))⁻¹ *
        oneBoxHookProduct θ (top.lower k.val k.property) k.val) =
      (rowSum top.val : ℝ) / spectralDualHook θ top := by
  have hΓ := (spectralDualHook_pos hθ top).ne'
  apply mul_left_cancel₀ hΓ
  rw [mul_div_cancel₀ _ hΓ, Finset.mul_sum]
  convert sum_lowerIndex_signatureSpectralNode_weighted_lowering hθ top using 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← spectralDualHook_ratio_mul_oneBoxHook hθ top k.val k.property]
  ring

end
end CircJacMoments
