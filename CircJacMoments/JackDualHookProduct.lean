module

public import CircJacMoments.JackPrincipalHookProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! The second hook product in the C-scale for Jack polynomials,
expressed in spectral Gamma coordinates by grouping each row by leg length. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- The shifted row length of a partition padded to `N` rows. -/
def jackSpectralCoordinate (N : ℕ) (θ : ℝ) (κ : YoungDiagram) (i : ℕ) : ℝ :=
  (κ.rowLen i : ℝ) + ((N : ℝ) - 1 - i) * θ

private theorem jackSpectralCoordinate_sub (N : ℕ) (θ : ℝ) (κ : YoungDiagram) (i k : ℕ) :
    jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k =
      (κ.rowLen i : ℝ) - κ.rowLen k + ((k : ℝ) - i) * θ := by
  unfold jackSpectralCoordinate
  ring

private theorem le_jackSpectralCoordinate_sub (N : ℕ) (κ : YoungDiagram) {i k : ℕ}
    (hik : i < k) {θ : ℝ} (hθ : 0 < θ) :
    θ ≤ jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k := by
  rw [jackSpectralCoordinate_sub]
  have hrows : (κ.rowLen k : ℝ) ≤ κ.rowLen i := by
    exact_mod_cast κ.rowLen_anti i k hik.le
  have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
  have hIndex : θ ≤ ((k : ℝ) - i) * θ := by
    simpa using mul_le_mul_of_nonneg_right (by linarith only [hi] : 1 ≤ (k : ℝ) - i) hθ.le
  linarith only [hrows, hIndex]

/-- The dual hook product over one row, obtained by taking shift
`1 - θ` in the rising-product telescope. -/
theorem jackDualHook_row_eq_spectralGamma (κ : YoungDiagram) {N i : ℕ}
    (hκ : κ.colLen 0 ≤ N) (hi : i < N) {θ : ℝ} (hθ : 0 < θ) :
    (∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + 1 + θ * (leg κ (i, j) : ℝ))) =
      Real.Gamma (jackSpectralCoordinate N θ κ i + 1) *
        ∏ k ∈ Ico (i + 1) N,
          (Real.Gamma (jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k + 1 - θ) /
            Real.Gamma (jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k + 1)) := by
  let x := jackSpectralCoordinate N θ κ
  have hshift : 0 < θ + (1 - θ) := by linarith
  have htel := jackHook_row_add_mul_shapePair κ hκ hi hθ (1 - θ) hshift
  have hprod : (∏ j ∈ range (κ.rowLen i),
      ((arm κ (i, j) : ℝ) + θ * ((leg κ (i, j) : ℝ) + 1) + (1 - θ))) =
      ∏ j ∈ range (κ.rowLen i), ((arm κ (i, j) : ℝ) + 1 + θ * (leg κ (i, j) : ℝ)) := by
    refine prod_congr rfl fun _ _ => ?_
    ring
  have hpair : (∏ k ∈ Ico (i + 1) N,
      (Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + (((k : ℝ) - i + 1) * θ + (1 - θ))) /
        Real.Gamma ((κ.rowLen i : ℝ) - κ.rowLen k + (((k : ℝ) - i) * θ + (1 - θ))))) =
      ∏ k ∈ Ico (i + 1) N, Real.Gamma (x i - x k + 1) / Real.Gamma (x i - x k + 1 - θ) := by
    refine prod_congr rfl fun k _ => ?_
    change _ = Real.Gamma (jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k + 1) /
      Real.Gamma (jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k + 1 - θ)
    rw [jackSpectralCoordinate_sub]
    congr 2 <;> ring
  have hx : (κ.rowLen i : ℝ) + (((N : ℝ) - i) * θ + (1 - θ)) = x i + 1 := by
    dsimp [x, jackSpectralCoordinate]
    ring
  rw [hprod, hpair, hx, show θ + (1 - θ) = 1 by ring, Real.Gamma_one, div_one] at htel
  have hnz : (∏ k ∈ Ico (i + 1) N,
      Real.Gamma (x i - x k + 1) / Real.Gamma (x i - x k + 1 - θ)) ≠ 0 := by
    refine (prod_pos fun k hk => div_pos (Real.Gamma_pos_of_pos ?_) (Real.Gamma_pos_of_pos ?_)).ne'
    all_goals
      have hk' : i < k := (mem_Ico.mp hk).1
      have hle : θ ≤ x i - x k := le_jackSpectralCoordinate_sub N κ hk' hθ
      linarith
  change _ = Real.Gamma (x i + 1) *
    ∏ k ∈ Ico (i + 1) N,
      Real.Gamma (x i - x k + 1 - θ) / Real.Gamma (x i - x k + 1)
  rw [(eq_div_iff hnz).mpr htel]
  rw [div_eq_mul_inv, ← prod_inv_distrib]
  simp only [inv_div]

/-- The dual Jack hook product in spectral Gamma coordinates. -/
theorem jackDualHookProduct_eq_spectralGamma (κ : YoungDiagram) {N : ℕ}
    (hκ : κ.colLen 0 ≤ N) {θ : ℝ} (hθ : 0 < θ) :
    (∏ b ∈ κ.cells, ((arm κ b : ℝ) + 1 + θ * (leg κ b : ℝ))) =
      (∏ i ∈ range N, Real.Gamma (jackSpectralCoordinate N θ κ i + 1)) *
        ∏ i ∈ range N, ∏ k ∈ Ico (i + 1) N,
          (Real.Gamma (jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k + 1 - θ) /
            Real.Gamma (jackSpectralCoordinate N θ κ i - jackSpectralCoordinate N θ κ k + 1)) := by
  have hmap (b : ℕ × ℕ) (hb : b ∈ κ.cells) : b.1 ∈ range N := by
    have h₀ : (b.1, 0) ∈ κ := κ.up_left_mem le_rfl (Nat.zero_le b.2) hb
    exact mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp h₀).trans_le hκ)
  rw [← prod_mul_distrib, ← prod_fiberwise_of_maps_to hmap]
  refine prod_congr rfl fun i hi => ?_
  change (∏ b ∈ κ.row i, ((arm κ b : ℝ) + 1 + θ * (leg κ b : ℝ))) = _
  rw [YoungDiagram.row_eq_prod, prod_product, prod_singleton]
  exact jackDualHook_row_eq_spectralGamma κ hκ (mem_range.mp hi) hθ

end
end CircJacMoments
