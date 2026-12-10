module

public import CircJacMoments.JackPrincipalHookProduct
public import CircJacMoments.JackSelbergComplementRatio
import Mathlib.Data.Fin.Rev

/-! The principal-specialization box product is invariant under rectangular
complementation. In the pair-Gamma expression, reversing both indices
preserves their gap and the difference between the corresponding rows. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- The box product for the monic Jack specialization at the all-ones tuple,
with Jack parameter `1 / θ`. -/
def jackMonicPrincipalProduct (N : ℕ) (θ : ℝ) (κ : YoungDiagram) : ℝ :=
  ∏ b ∈ κ.cells, (((N : ℝ) + (1 / θ) * (b.2 : ℝ) - b.1) /
    ((1 / θ) * (arm κ b : ℝ) + leg κ b + 1))

@[simp] theorem jackMonicPrincipalProduct_bot (N : ℕ) (θ : ℝ) :
    jackMonicPrincipalProduct N θ (⊥ : YoungDiagram) = 1 := by
  simp [jackMonicPrincipalProduct, YoungDiagram.cells_bot]

private def normalizedPairGamma (θ rowGap indexGap : ℝ) : ℝ :=
  (Real.Gamma (rowGap + (indexGap + 1) * θ) /
    Real.Gamma (rowGap + indexGap * θ)) /
  (Real.Gamma ((indexGap + 1) * θ) / Real.Gamma (indexGap * θ))

private theorem prod_upper_eq_prod_fin {N : ℕ} (f : ℕ → ℕ → ℝ) :
    (∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N, f i j) =
      ∏ i : Fin N, ∏ j : Fin N, if i < j then f i.val j.val else 1 := by
  let g (i : ℕ) : ℝ := ∏ j ∈ range N, if i < j then f i j else 1
  have hg (i : Fin N) : (∏ j : Fin N, if i < j then f i.val j.val else 1) = g i.val :=
    Fin.prod_univ_eq_prod_range (fun j => if i.val < j then f i.val j else 1) N
  simp_rw [hg]
  rw [Fin.prod_univ_eq_prod_range g N]
  refine prod_congr rfl fun i _ => ?_
  unfold g
  rw [← prod_filter]
  congr 1
  ext j
  simp only [mem_Ico, mem_filter, mem_range]
  omega

private theorem prod_fin_pair_rev {N : ℕ} (f : Fin N → Fin N → ℝ) :
    (∏ i : Fin N, ∏ j : Fin N, f i j) =
      ∏ i : Fin N, ∏ j : Fin N, f j.rev i.rev := by
  rw [Finset.prod_comm]
  calc
    _ = ∏ i : Fin N, ∏ j : Fin N, f j.rev i := by
      refine prod_congr rfl fun i _ => ?_
      exact (Equiv.prod_comp Fin.revPerm (fun j => f j i)).symm
    _ = _ := (Equiv.prod_comp Fin.revPerm (fun i => ∏ j : Fin N, f j.rev i)).symm

theorem jackMonicPrincipalProduct_complement (κ : YoungDiagram) {N q : ℕ}
    (hκN : κ.colLen 0 ≤ N) (hκq : κ.rowLen 0 ≤ q) {θ : ℝ} (hθ : 0 < θ) :
    jackMonicPrincipalProduct N θ (rectangleComplementDiagram N q κ) =
      jackMonicPrincipalProduct N θ κ := by
  let κbar := rectangleComplementDiagram N q κ
  have hκbar : κbar.colLen 0 ≤ N := rectangleComplementDiagram_colLen_zero_le N q κ
  have hprod (η : YoungDiagram) (hη : η.colLen 0 ≤ N) :
      jackMonicPrincipalProduct N θ η =
        ∏ i : Fin N, ∏ j : Fin N, if i < j then
          normalizedPairGamma θ ((η.rowLen i.val : ℝ) - η.rowLen j.val) ((j.val : ℝ) - i.val)
          else 1 := by
    exact (jackPrincipalHookProduct_eq_pairGamma η hη hθ).trans (prod_upper_eq_prod_fin _)
  change jackMonicPrincipalProduct N θ κbar = _
  rw [hprod κbar hκbar, hprod κ hκN]
  rw [prod_fin_pair_rev]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have hcomp (k : Fin N) : (κbar.rowLen k.rev.val : ℝ) = (q : ℝ) - κ.rowLen k.val := by
    unfold κbar
    rw [rectangleComplementDiagram_rowLen]
    simp only [rectangleComplementRows, Fin.revPerm_apply, Fin.rev_rev]
    exact Nat.cast_sub ((κ.rowLen_anti 0 k.val (Nat.zero_le k.val)).trans hκq)
  have hrev (k : Fin N) : (k.rev.val : ℝ) + k.val + 1 = (N : ℝ) := by
    have hk : k.val < N := k.isLt
    exact_mod_cast (show k.rev.val + k.val + 1 = N by rw [Fin.val_rev]; omega)
  have hgap : (i.rev.val : ℝ) - j.rev.val = (j.val : ℝ) - i.val := by
    linarith only [hrev i, hrev j]
  have hrow : (κbar.rowLen j.rev.val : ℝ) - κbar.rowLen i.rev.val =
      (κ.rowLen i.val : ℝ) - κ.rowLen j.val := by
    rw [hcomp j, hcomp i]
    ring
  simp only [Fin.rev_lt_rev, hrow, hgap]

end
end CircJacMoments
