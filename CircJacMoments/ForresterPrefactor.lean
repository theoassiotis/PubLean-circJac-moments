module

public import CircJacMoments.ForresterIntegerSeed
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The integer circular tilt has the Gamma prefactor of Theorem 2.4.
The finite Morris ratio becomes a product of ratios of linear factors by
the integer-step Gamma recurrence. Euler's Gamma limit evaluates each
column after compensation. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CircJacMoments

noncomputable section

private theorem gamma_add_nat (x : ℝ) (hx : 0 < x) (s : ℕ) :
    Real.Gamma (x + s) = Real.Gamma x * rising x s := by
  induction s with
  | zero => simp [rising]
  | succ s ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
    unfold rising
    rw [Finset.prod_range_succ]
    ring

private theorem gamma_integer_tilt_ratio (t : ℝ) (ht : 0 < t) (s : ℕ) :
    Real.Gamma (t + 2 * s) * Real.Gamma t / Real.Gamma (t + s) ^ 2 =
      ∏ l ∈ Finset.range s, (t + s + l) / (t + l) := by
  rw [show t + 2 * (s : ℝ) = t + s + s by ring, gamma_add_nat (t + s) (by positivity) s,
    Finset.prod_div_distrib]
  have hG (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have htprod : rising t s ≠ 0 := by
    unfold rising
    apply ne_of_gt
    exact Finset.prod_pos fun l _ => add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg l)
  change Real.Gamma (t + s) * rising (t + s) s * Real.Gamma t /
    Real.Gamma (t + s) ^ 2 = rising (t + s) s / rising t s
  rw [gamma_add_nat t ht s]
  field_simp [hG t ht, htprod]

private def tiltBase (β : ℝ) (l : ℕ) : ℝ := (1 + (l : ℝ)) / (β / 2)

private def tiltShift (β : ℝ) (s : ℕ) : ℝ := (s : ℝ) / (β / 2)

private theorem circularJacobiGammaMass_integer_ratio (N : ℕ) {β : ℝ} (hβ : 0 < β) (s : ℕ) :
    circularJacobiGammaMass N β (s : ℂ) / circularJacobiGammaMass N β 0 =
      ∏ l ∈ Finset.range s, ∏ j ∈ Finset.range N,
        (tiltBase β l + tiltShift β s + j) / (tiltBase β l + j) := by
  rw [circularJacobiGammaMass, circularJacobiGammaMass, mul_div_mul_left _ _ (by positivity),
    ← Finset.prod_div_distrib, ← Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  let t : ℝ := 1 + (j : ℝ) * β / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hΓ (x : ℝ) (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hθ : 0 < β / 2 := by positivity
  change (Real.Gamma (t + 2 * (s : ℂ).re) * Real.Gamma (t + β / 2) /
      (Real.Gamma (1 + β / 2) * ‖Complex.Gamma ((t : ℂ) + (s : ℂ))‖ ^ 2)) /
    (Real.Gamma (t + 2 * (0 : ℂ).re) * Real.Gamma (t + β / 2) /
      (Real.Gamma (1 + β / 2) * ‖Complex.Gamma ((t : ℂ) + 0)‖ ^ 2)) = _
  rw [Complex.natCast_re, Complex.zero_re, mul_zero, add_zero, add_zero,
    ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity : 0 < t + (s : ℝ))).le,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ht).le]
  calc
    _ = Real.Gamma (t + 2 * s) * Real.Gamma t / Real.Gamma (t + s) ^ 2 := by
      field_simp [hΓ t ht, hΓ (t + (s : ℝ)) (by positivity),
        hΓ (t + β / 2) (by positivity), hΓ (1 + β / 2) (by positivity)]
    _ = _ := by
      rw [gamma_integer_tilt_ratio t ht s]
      refine Finset.prod_congr rfl fun l _ => ?_
      unfold tiltBase tiltShift t
      field_simp
      ring

private theorem normalized_linearProduct_eq_gammaSeq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 0 < N) :
    (∏ j ∈ Finset.range N, (b + (j : ℝ)) / (a + (j : ℝ))) / (N : ℝ) ^ (b - a) =
      (Real.GammaSeq a N / Real.GammaSeq b N) * ((a + (N : ℝ)) / (b + (N : ℝ))) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpa (i : ℕ) : (∏ j ∈ Finset.range i, (a + (j : ℝ))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg j))
  have hpb (i : ℕ) : (∏ j ∈ Finset.range i, (b + (j : ℝ))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg j))
  have han : a + (N : ℝ) ≠ 0 := by positivity
  have hbn : b + (N : ℝ) ≠ 0 := by positivity
  have hf : (N.factorial : ℝ) ≠ 0 := by positivity
  rw [Real.rpow_sub hn, Finset.prod_div_distrib]
  unfold Real.GammaSeq
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  field_simp [hpa N, hpb N, han, hbn, hf, (Real.rpow_pos_of_pos hn a).ne',
    (Real.rpow_pos_of_pos hn b).ne']

private theorem tendsto_normalized_linearProduct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ =>
      (∏ j ∈ Finset.range N, (b + (j : ℝ)) / (a + (j : ℝ))) / (N : ℝ) ^ (b - a))
      atTop (𝓝 (Real.Gamma a / Real.Gamma b)) := by
  have hInf : Tendsto (fun N : ℕ => b + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop
  have hLin : Tendsto (fun N : ℕ => (a + (N : ℝ)) / (b + (N : ℝ))) atTop (𝓝 1) := by
    have hf := (hInf.const_div_atTop (a - b)).const_add 1
    rw [add_zero] at hf
    apply hf.congr
    intro N
    field_simp [show b + (N : ℝ) ≠ 0 by positivity]
    ring
  have hGamma := ((Real.GammaSeq_tendsto_Gamma a).div (Real.GammaSeq_tendsto_Gamma b)
    (Real.Gamma_pos_of_pos hb).ne').mul hLin
  rw [mul_one] at hGamma
  apply hGamma.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (normalized_linearProduct_eq_gammaSeq ha hb hN).symm

private theorem forresterGammaPrefactor_eq_range (β : ℝ) (s : ℕ) :
    forresterGammaPrefactor β s =
      ∏ l ∈ Finset.range s, Real.Gamma (tiltBase β l) /
        Real.Gamma (tiltBase β l + tiltShift β s) := by
  unfold forresterGammaPrefactor
  symm
  refine Finset.prod_bij (fun l _ => l + 1) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro l _
    have ha : tiltBase β l = 2 * ((l + 1 : ℕ) : ℝ) / β := by
      unfold tiltBase
      push_cast
      ring
    have hb : tiltBase β l + tiltShift β s = 2 * ((s : ℝ) + ((l + 1 : ℕ) : ℝ)) / β := by
      unfold tiltBase tiltShift
      push_cast
      ring
    rw [hb, ha]

/-- The Gamma prefactor in (11) is the limit of the zero-derivative moment. -/
theorem tendsto_circularJacobi_integer_mass {β : ℝ} (hβ : 0 < β) (s : ℕ) :
    Tendsto (fun N : ℕ => jointMoment N β 0 (s : ℝ) 0 /
      (N : ℝ) ^ normalizationExponent β 0 s) atTop (𝓝 (forresterGammaPrefactor β s)) := by
  rw [forresterGammaPrefactor_eq_range β s]
  have hθ : 0 < β / 2 := by positivity
  have hProduct := tendsto_finsetProd (Finset.range s) fun l _ =>
    tendsto_normalized_linearProduct
      (show 0 < tiltBase β l by unfold tiltBase; positivity)
      (show 0 < tiltBase β l + tiltShift β s by unfold tiltBase tiltShift; positivity)
  apply hProduct.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  rw [circularJacobiZeroMoment N β 0 s hβ (by norm_num) (by simp; linarith),
    zero_add, Complex.ofReal_natCast, circularJacobiGammaMass_integer_ratio N hβ s]
  simp only [add_sub_cancel_left, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  congr 1
  unfold tiltShift normalizationExponent
  simp
  ring_nf

/-- The compensating Morris constant for integer tilts has the Gamma product
in Theorem 2.4, independently of the Jack evaluation. -/
theorem normalizationConstant_integer_eq_forresterGammaPrefactor {β : ℝ} (hβ : 0 < β) (s : ℕ) :
    normalizationConstant β 0 (s : ℝ) = forresterGammaPrefactor β s := by
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  exact tendsto_nhds_unique
    (proposition2_3 β 0 s hβ (by norm_num) (by linarith) (by simp; linarith)).2
    (tendsto_circularJacobi_integer_mass hβ s)

end
end CircJacMoments
