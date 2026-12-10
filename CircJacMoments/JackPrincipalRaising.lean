module

public import CircJacMoments.JackPartitionSignatures
public import CircJacMoments.JackPrincipalComplementProduct
public import CircJacMoments.JackRectangularComplement
import CBetaE.PieriInterlacingNodeBounds
import CBetaE.PieriRationalKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp

/-! The candidate monic Jack principal hook product, its complementary
symmetry, and the normalized single-box Pieri coefficient. -/

@[expose] public section

open CBetaE Finset
open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- The principal hook product for the indicated padded signature. -/
def jackPrincipalSignature {n : ℕ} (θ : ℝ) (top : Signature n) : ℝ :=
  jackMonicPrincipalProduct n θ (jackSignatureDiagram top)

theorem jackPrincipalSignature_pos {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (top : Signature n) :
    0 < jackPrincipalSignature θ top := by
  unfold jackPrincipalSignature jackMonicPrincipalProduct
  apply Finset.prod_pos
  intro b hb
  have hrow : b.1 < n := by
    have hcell : (b.1, 0) ∈ jackSignatureDiagram top :=
      (jackSignatureDiagram top).up_left_mem le_rfl (Nat.zero_le b.2) hb
    exact (YoungDiagram.mem_iff_lt_colLen.mp hcell).trans_le
      (jackSignatureDiagram_colLen_zero_le top)
  have hgap : 0 < (n : ℝ) - b.1 := sub_pos.mpr (by exact_mod_cast hrow)
  have hcol : 0 ≤ 1/θ * (b.2 : ℝ) := by positivity
  exact div_pos (by linarith) (by positivity)

@[simp] theorem jackPrincipalSignature_zero (n : ℕ) (θ : ℝ) :
    jackPrincipalSignature θ (constantSignature n 0) = 1 := by
  have hbot : jackSignatureDiagram (constantSignature n 0) = ⊥ := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    rw [YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < n
    · have hi' := jackSignatureDiagram_rowLen (constantSignature n 0) ⟨i, hi⟩
      change (jackSignatureDiagram (constantSignature n 0)).rowLen i = 0 at hi'
      simp [hi']
    · simp [jackSignatureDiagram_rowLen_eq_zero _ (by omega : n ≤ i)]
  simp [jackPrincipalSignature, hbot]

theorem jackPrincipalSignature_complement {n q : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (hq : ∀ i, top.val i ≤ q) :
    jackPrincipalSignature θ (top.complement q) = jackPrincipalSignature θ top := by
  let κ := jackSignatureDiagram top
  have hκq : κ.rowLen 0 ≤ q := by
    by_cases hn : 0 < n
    · rw [show κ.rowLen 0 = top.val ⟨0, hn⟩ from jackSignatureDiagram_rowLen top ⟨0, hn⟩]
      exact hq ⟨0, hn⟩
    · rw [jackSignatureDiagram_rowLen_eq_zero top (by omega : n ≤ 0)]
      exact Nat.zero_le q
  have hcomp : jackDiagramSignature n (rectangleComplementDiagram n q κ) = top.complement q := by
    apply Subtype.ext
    funext i
    change (rectangleComplementDiagram n q κ).rowLen i.val = q - top.val i.rev
    rw [rectangleComplementDiagram_rowLen, rectangleComplementRows, Fin.revPerm_apply]
    rw [jackSignatureDiagram_rowLen]
  unfold jackPrincipalSignature
  rw [← hcomp, jackSignatureDiagram_jackDiagramSignature _
    (rectangleComplementDiagram_colLen_zero_le n q κ)]
  exact jackMonicPrincipalProduct_complement κ (jackSignatureDiagram_colLen_zero_le top) hκq hθ

/-- A pair contribution to the principal product. The empty shape has
the spectral gap `emptyGap`. -/
def jackPrincipalPairGamma (θ gap emptyGap : ℝ) : ℝ :=
  (Real.Gamma (gap + θ) / Real.Gamma gap) /
    (Real.Gamma (emptyGap + θ) / Real.Gamma emptyGap)

theorem jackPrincipalSignature_eq_pairGamma {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) :
    jackPrincipalSignature θ top =
      ∏ j : Fin n, ∏ k : Fin n, if j < k then
        jackPrincipalPairGamma θ
          (signatureSpectralNode θ top j - signatureSpectralNode θ top k)
          (θ * ((k.val : ℝ) - j.val)) else 1 := by
  let κ := jackSignatureDiagram top
  let f (j k : ℕ) : ℝ := jackPrincipalPairGamma θ
    ((κ.rowLen j : ℝ) - κ.rowLen k + θ * ((k : ℝ) - j)) (θ * ((k : ℝ) - j))
  have hprod : jackPrincipalSignature θ top = ∏ j ∈ range n, ∏ k ∈ Ico (j + 1) n, f j k := by
    unfold jackPrincipalSignature jackMonicPrincipalProduct
    rw [jackPrincipalHookProduct_eq_pairGamma κ
      (jackSignatureDiagram_colLen_zero_le top) hθ]
    refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
    dsimp [f, jackPrincipalPairGamma]
    rw [show (κ.rowLen j : ℝ) - κ.rowLen k + θ * ((k : ℝ) - j) + θ =
      (κ.rowLen j : ℝ) - κ.rowLen k + ((k : ℝ) - j + 1) * θ by ring,
      show θ * ((k : ℝ) - j) + θ = ((k : ℝ) - j + 1) * θ by ring]
    simp only [mul_comm θ]
  rw [hprod]
  simp_rw [signatureSpectralNode_sub]
  have hf (j k : Fin n) : f j.val k.val = jackPrincipalPairGamma θ
      ((top.val j : ℝ) - top.val k + θ * ((k.val : ℝ) - j.val))
      (θ * ((k.val : ℝ) - j.val)) := by simp [f, κ]
  simp_rw [← hf]
  let g (j : ℕ) := ∏ k ∈ range n, if j < k then f j k else 1
  have hg (j : Fin n) : (∏ k : Fin n, if j < k then f j.val k.val else 1) = g j.val :=
    Fin.prod_univ_eq_prod_range (fun k => if j.val < k then f j.val k else 1) n
  simp_rw [hg]
  rw [Fin.prod_univ_eq_prod_range g]
  refine prod_congr rfl fun j _ => ?_
  unfold g
  rw [← prod_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

private theorem jackPrincipalPairGamma_succ {θ d c : ℝ} (hθ : 0 < θ) (hd : 0 < d) :
    jackPrincipalPairGamma θ (d + 1) c =
      jackPrincipalPairGamma θ d c * ((d + θ) / d) := by
  unfold jackPrincipalPairGamma
  rw [show d + 1 + θ = d + θ + 1 by ring,
    Real.Gamma_add_one (add_pos hd hθ).ne', Real.Gamma_add_one hd.ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem jackPrincipalPairGamma_pred {θ d c : ℝ} (hθ : 0 < θ) (hd : 1 < d) :
    jackPrincipalPairGamma θ (d - 1) c =
      jackPrincipalPairGamma θ d c * ((d - 1) / (d - 1 + θ)) := by
  have hpos : 0 < d - 1 := sub_pos.mpr hd
  have he := jackPrincipalPairGamma_succ (c := c) hθ hpos
  rw [sub_add_cancel] at he
  rw [he, mul_assoc]
  field_simp [hpos.ne', (add_pos hpos hθ).ne']

private theorem prod_ite_pair_row {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∏ j : Fin n, ∏ k : Fin n, if j = i ∧ i < k then f k else 1) =
      ∏ k : Fin n, if i < k then f k else 1 := by
  rw [Finset.prod_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem prod_ite_pair_column {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∏ j : Fin n, ∏ k : Fin n, if k = i ∧ j < i then f j else 1) =
      ∏ j : Fin n, if j < i then f j else 1 := by
  rw [Finset.prod_comm, Finset.prod_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem jackPrincipalSignature_raise_pair_ratio {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (i : Fin n) (hi : top.CanRaise i) :
    jackPrincipalSignature θ (top.raise i hi) = jackPrincipalSignature θ top *
      (∏ j : Fin n, if i < j then
        (signatureSpectralNode θ top i - signatureSpectralNode θ top j + θ) /
          (signatureSpectralNode θ top i - signatureSpectralNode θ top j) else 1) *
      (∏ j : Fin n, if j < i then
        (signatureSpectralNode θ top j - signatureSpectralNode θ top i - 1) /
          (signatureSpectralNode θ top j - signatureSpectralNode θ top i - 1 + θ) else 1) := by
  let x := signatureSpectralNode θ top
  let f (j : Fin n) := (x i - x j + θ) / (x i - x j)
  let g (j : Fin n) := (x j - x i - 1) / (x j - x i - 1 + θ)
  have hpair (j k : Fin n) :
      (if j < k then
        jackPrincipalPairGamma θ
          (signatureSpectralNode θ (top.raise i hi) j -
            signatureSpectralNode θ (top.raise i hi) k)
          (θ * ((k.val : ℝ) - j.val)) else 1) =
      (if j < k then jackPrincipalPairGamma θ
        (x j - x k) (θ * ((k.val : ℝ) - j.val)) else 1) *
        (if j = i ∧ i < k then f k else 1) *
        (if k = i ∧ j < i then g j else 1) := by
    simp only [signatureSpectralNode_raise]
    by_cases hjk : j < k
    · by_cases hj : j = i
      · subst j
        have hk : k ≠ i := hjk.ne'
        simp only [hjk, hk, true_and, false_and, ite_true, ite_false,
          add_zero, mul_one]
        change jackPrincipalPairGamma θ (x i + 1 - x k) _ =
          jackPrincipalPairGamma θ (x i - x k) _ * f k
        rw [show x i + 1 - x k = x i - x k + 1 by ring]
        exact jackPrincipalPairGamma_succ hθ (sub_pos.mpr (signatureSpectralNode_strictAnti hθ top hjk))
      · by_cases hk : k = i
        · subst k
          simp only [hjk, hj, true_and, false_and, ite_true, ite_false,
            add_zero, mul_one]
          change jackPrincipalPairGamma θ (x j - (x i + 1)) _ =
            jackPrincipalPairGamma θ (x j - x i) _ * g j
          rw [show x j - (x i + 1) = x j - x i - 1 by ring]
          have hd := signatureSpectralNode_addable_gap hθ top i hi j hjk
          change 1 + θ ≤ x j - x i at hd
          exact jackPrincipalPairGamma_pred hθ (by linarith)
        · simp [hjk, hj, hk, x]
    · have hr : ¬(j = i ∧ i < k) := fun h => hjk (h.1 ▸ h.2)
      have hc : ¬(k = i ∧ j < i) := fun h => hjk (h.1 ▸ h.2)
      simp [hjk, hr, hc]
  rw [jackPrincipalSignature_eq_pairGamma hθ (top.raise i hi),
    jackPrincipalSignature_eq_pairGamma hθ top]
  simp_rw [hpair, Finset.prod_mul_distrib]
  rw [prod_ite_pair_row, prod_ite_pair_column]

/-- The one-box Pieri coefficient becomes the spectral raising product
after rescaling by the two candidate principal values. -/
theorem oneBoxHookProduct_mul_jackPrincipalSignature_raise_div {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (i : Fin n) (hi : top.CanRaise i) :
    oneBoxHookProduct θ top i * (jackPrincipalSignature θ (top.raise i hi) /
      jackPrincipalSignature θ top) = spectralRaiseWeight θ top i := by
  classical
  let x := signatureSpectralNode θ top
  let A := jackPrincipalSignature θ top
  let f (j : Fin n) := (x i - x j + θ) / (x i - x j)
  let g (j : Fin n) := (x j - x i - 1) / (x j - x i - 1 + θ)
  let h (j : Fin n) := ((x j - x i - θ) * (x j - x i + θ - 1)) /
    ((x j - x i) * (x j - x i - 1))
  have hh (j : Fin n) (hj : j < i) : h j * g j = f j := by
    have hd := signatureSpectralNode_addable_gap hθ top i hi j hj
    change 1 + θ ≤ x j - x i at hd
    have hn₀ : x j - x i ≠ 0 := by linarith
    have hn₁ : x j - x i - 1 ≠ 0 := by linarith
    have hnd : x j - x i - 1 + θ ≠ 0 := by linarith
    have hni : x i - x j ≠ 0 := by linarith
    dsimp only [h, g, f]
    field_simp [hn₀, hn₁, hnd, hni]
    ring
  have hp : A ≠ 0 := (jackPrincipalSignature_pos hθ top).ne'
  have hA := jackPrincipalSignature_raise_pair_ratio hθ top i hi
  change jackPrincipalSignature θ (top.raise i hi) = A *
    (∏ j : Fin n, if i < j then f j else 1) *
    (∏ j : Fin n, if j < i then g j else 1) at hA
  rw [hA]
  change (∏ j : Fin n, if j < i then h j else 1) *
      (A * (∏ j : Fin n, if i < j then f j else 1) *
      (∏ j : Fin n, if j < i then g j else 1) / A) =
      ∏ j ∈ (univ : Finset (Fin n)).erase i, f j
  rw [show A * (∏ j : Fin n, if i < j then f j else 1) *
      (∏ j : Fin n, if j < i then g j else 1) / A =
      (∏ j : Fin n, if i < j then f j else 1) *
      (∏ j : Fin n, if j < i then g j else 1) by field_simp]
  rw [mul_left_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    CBetaE.prod_univ_erase_eq_ite]
  apply prod_congr rfl
  intro j _
  rcases lt_trichotomy j i with hj | rfl | hj
  · simp [hj, hj.not_gt, hj.ne, hh j hj]
  · simp
  · simp [hj, hj.not_gt, hj.ne']

/-- The coefficient identity in a denominator-free form. -/
theorem oneBoxHookProduct_mul_jackPrincipalSignature_raise {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (top : Signature n) (i : Fin n) (hi : top.CanRaise i) :
    oneBoxHookProduct θ top i * jackPrincipalSignature θ (top.raise i hi) =
      spectralRaiseWeight θ top i * jackPrincipalSignature θ top := by
  have h := oneBoxHookProduct_mul_jackPrincipalSignature_raise_div hθ top i hi
  rw [← mul_div_assoc] at h
  exact (div_eq_iff (jackPrincipalSignature_pos hθ top).ne').mp h

end
end CircJacMoments
