module

public import CircJacMoments.MorrisKernelEstimate
import Mathlib.Analysis.PSeries

/-! The uniform tail bound and summability of the increments in Proposition 2.3. -/

@[expose] public section

open Filter Asymptotics
open scoped ENNReal Topology

namespace CircJacMoments

private theorem sum_consecutive_differences (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i - f (i + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem kernel_compensator_bound (D u : ℝ) (hu : 1 ≤ u) :
    |D / u ^ 2 - D * (u⁻¹ - (u + 1)⁻¹)| ≤ |D| * (u ^ 3)⁻¹ := by
  have hupos : 0 < u := by linarith
  have hup : 0 < u + 1 := by linarith
  have hEq : D / u ^ 2 - D * (u⁻¹ - (u + 1)⁻¹) =
      D / (u ^ 2 * (u + 1)) := by field_simp; ring
  rw [hEq, abs_div, abs_of_pos (mul_pos (pow_pos hupos _) hup)]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg D)
  apply inv_anti₀ (pow_pos hupos _)
  calc u ^ 3 = u ^ 2 * u := by ring
       _ ≤ u ^ 2 * (u + 1) := by gcongr; linarith

private theorem inverse_cube_le_squared_difference (u : ℝ) (hu : 1 ≤ u) :
    (u ^ 3)⁻¹ ≤ 2 * ((u ^ 2)⁻¹ - ((u + 1) ^ 2)⁻¹) := by
  have hupos : 0 < u := by linarith
  have hup : 0 < u + 1 := by linarith
  have hdiff : 2 * ((u ^ 2)⁻¹ - ((u + 1) ^ 2)⁻¹) =
      (2 * (2 * u + 1)) / (u ^ 2 * (u + 1) ^ 2) := by field_simp; ring
  rw [hdiff, ← one_div]
  apply (div_le_div_iff₀ (pow_pos hupos _) (mul_pos (pow_pos hupos _) (pow_pos hup _))).mpr
  have hcore : (u + 1) ^ 2 ≤ 2 * (2 * u + 1) * u := by
    have hsq := mul_nonneg (show 0 ≤ u - 1 by linarith) (show 0 ≤ u + 1 by linarith)
    nlinarith
  calc 1 * (u ^ 2 * (u + 1) ^ 2) = u ^ 2 * (u + 1) ^ 2 := one_mul _
       _ ≤ u ^ 2 * (2 * (2 * u + 1) * u) := mul_le_mul_of_nonneg_left hcore (sq_nonneg u)
       _ = 2 * (2 * u + 1) * u ^ 3 := by ring

theorem morrisLogIncrement_sub_bound {β : ℝ} (hβ : 0 < β) (δ : ℂ) (s : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      |morrisLogIncrement β δ s j -
        (s ^ 2 + 2 * s * δ.re) / (1 + (j : ℝ) * β / 2)| ≤
          C / (1 + (j : ℝ) * β / 2) ^ 2 := by
  let D : ℝ := s ^ 2 + 2 * s * δ.re
  obtain ⟨C, hC⟩ := isBigO_iff.mp (morrisLogKernel_sub_isBigO δ s hδ hτ)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  obtain ⟨J, hJ⟩ := exists_nat_gt ((T - 1) * 2 / β)
  let A : ℝ := |C| + |D|
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨2 * A, by positivity, eventually_atTop.2 ⟨J, ?_⟩⟩
  intro j hj
  let t : ℝ := 1 + (j : ℝ) * β / 2
  change |morrisLogIncrement β δ s j - D / t| ≤ 2 * A / t ^ 2
  have hJle : (J : ℝ) ≤ j := Nat.cast_le.mpr hj
  have hTt : T ≤ t := by
    have hh := (div_lt_iff₀ hβ).mp hJ
    have hh' := mul_le_mul_of_nonneg_right hJle hβ.le
    dsimp [t]
    linarith
  have ht : 1 ≤ t := by
    dsimp [t]
    exact le_add_of_nonneg_right (by positivity)
  have hterm (i : ℕ) : let u : ℝ := t + (i : ℝ)
      |morrisLogKernel δ s u - D * (u⁻¹ - (u + 1)⁻¹)| ≤
        2 * A * ((u ^ 2)⁻¹ - ((u + 1) ^ 2)⁻¹) := by
    dsimp only
    let u : ℝ := t + (i : ℝ)
    have htu : t ≤ u := le_add_of_nonneg_right (Nat.cast_nonneg i)
    have hu : 1 ≤ u := ht.trans htu
    have hupos : 0 < u := by linarith
    have hp := hT u (hTt.trans htu)
    simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hupos.le _))] at hp
    change |morrisLogKernel δ s u - D / u ^ 2| ≤ C * (u ^ 3)⁻¹ at hp
    calc
      |morrisLogKernel δ s u - D * (u⁻¹ - (u + 1)⁻¹)| ≤
          |morrisLogKernel δ s u - D / u ^ 2| +
            |D / u ^ 2 - D * (u⁻¹ - (u + 1)⁻¹)| := by
        have he : morrisLogKernel δ s u - D * (u⁻¹ - (u + 1)⁻¹) =
            (morrisLogKernel δ s u - D / u ^ 2) + (D / u ^ 2 - D * (u⁻¹ - (u + 1)⁻¹)) := by ring
        rw [he]
        exact abs_add_le _ _
      _ ≤ |C| * (u ^ 3)⁻¹ + |D| * (u ^ 3)⁻¹ :=
        add_le_add (hp.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
          (kernel_compensator_bound D u hu)
      _ = A * (u ^ 3)⁻¹ := by rw [← add_mul]
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left (inverse_cube_le_squared_difference u hu) hA using 1
        ring
  let error (i : ℕ) : ℝ :=
    morrisLogKernel δ s (t + i) - D * ((t + i)⁻¹ - (t + i + 1)⁻¹)
  have hsum (n : ℕ) : |∑ i ∈ Finset.range n, error i| ≤ 2 * A / t ^ 2 := by
    calc
      |∑ i ∈ Finset.range n, error i| ≤ ∑ i ∈ Finset.range n, |error i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, 2 * A * (((t + (i : ℝ)) ^ 2)⁻¹ -
          ((t + i + 1) ^ 2)⁻¹) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = 2 * A * ((t ^ 2)⁻¹ - ((t + (n : ℝ)) ^ 2)⁻¹) := by
        rw [← Finset.mul_sum]
        have he := sum_consecutive_differences (fun i => ((t + (i : ℝ)) ^ 2)⁻¹) n
        simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at he
        rw [he]
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have hcomp (n : ℕ) : (∑ i ∈ Finset.range n, error i) =
      (∑ i ∈ Finset.range n, morrisLogKernel δ s (t + i)) -
        D * (t⁻¹ - (t + (n : ℝ))⁻¹) := by
    simp only [error, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he := sum_consecutive_differences (fun i => (t + (i : ℝ))⁻¹) n
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at he
    rw [Finset.sum_sub_distrib] at he
    rw [he]
  have hnat : Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (t + (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hd : Tendsto (fun n : ℕ => D * (t⁻¹ - (t + (n : ℝ))⁻¹)) atTop (𝓝 (D / t)) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv :
      Tendsto (fun n : ℕ => t⁻¹ - (t + (n : ℝ))⁻¹) atTop (𝓝 (t⁻¹ - 0)))
  have hlimit : Tendsto (fun n => ∑ i ∈ Finset.range n, error i) atTop
      (𝓝 (morrisLogIncrement β δ s j - D / t)) := by
    simpa only [hcomp] using (tendsto_sum_morrisLogKernel hβ δ s hδ hτ j).sub hd
  exact le_of_tendsto hlimit.abs (Eventually.of_forall hsum)

/-- Summability of the increment with its harmonic first term removed. -/
theorem summable_morrisLogIncrement_sub_harmonic {β : ℝ} (hβ : 0 < β) (δ : ℂ) (s : ℝ)
    (hδ : -(1 / 2 : ℝ) < δ.re) (hτ : -(1 / 2 : ℝ) < s + δ.re) :
    Summable (fun j : ℕ => morrisLogIncrement β δ s j -
      normalizationExponent β δ s / ((j : ℝ) + 1)) := by
  obtain ⟨C, hC, hbound⟩ := morrisLogIncrement_sub_bound hβ δ s hδ hτ
  let D : ℝ := s ^ 2 + 2 * s * δ.re
  let m : ℝ := min 1 (β / 2)
  let b : ℝ := |D * (1 - 2 / β)|
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hc : normalizationExponent β δ s = 2 * D / β := by
    unfold normalizationExponent D
    ring
  have hs : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have hi : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Function.comp_def, Nat.cast_succ] using hi.comp_injective Nat.succ_injective
  apply (hs.mul_left (C / m ^ 2 + b / m)).of_norm_bounded_eventually_nat
  filter_upwards [hbound] with j hj
  let t : ℝ := 1 + (j : ℝ) * β / 2
  let v : ℝ := (j : ℝ) + 1
  have hv : 0 < v := by dsimp [v]; positivity
  have hmv : m * v ≤ t := by
    dsimp [v, t]
    calc
      m * ((j : ℝ) + 1) = m * (j : ℝ) + m := by ring
      _ ≤ (β / 2) * (j : ℝ) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
          (min_le_left _ _)
      _ = _ := by ring
  have ht : 0 < t := (mul_pos hm hv).trans_le hmv
  have hdiff : D / t - (2 * D / β) / v = D * (1 - 2 / β) / (t * v) := by
    have ht' : 1 + (j : ℝ) * β / 2 ≠ 0 := ht.ne'
    have hv' : (j : ℝ) + 1 ≠ 0 := hv.ne'
    dsimp [t, v]
    field_simp
    ring
  have hfirst : C / t ^ 2 ≤ (C / m ^ 2) / v ^ 2 := by
    rw [div_div, ← mul_pow]
    exact div_le_div_of_nonneg_left hC (pow_pos (mul_pos hm hv) _) (by gcongr)
  have hsecond : b / (t * v) ≤ (b / m) / v ^ 2 := by
    rw [div_div, sq, ← mul_assoc]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (mul_pos hm hv) hv)
      (mul_le_mul_of_nonneg_right hmv hv.le)
  change ‖morrisLogIncrement β δ s j - normalizationExponent β δ s / v‖ ≤
    (C / m ^ 2 + b / m) * (1 / v ^ 2)
  rw [Real.norm_eq_abs, hc]
  calc
    |morrisLogIncrement β δ s j - (2 * D / β) / v| ≤
        |morrisLogIncrement β δ s j - D / t| + |D / t - (2 * D / β) / v| := by
      convert abs_add_le (morrisLogIncrement β δ s j - D / t) (D / t - (2 * D / β) / v) using 2
      ring
    _ ≤ C / t ^ 2 + b / (t * v) := by
      rw [hdiff, abs_div, abs_of_pos (mul_pos ht hv)]
      exact add_le_add hj le_rfl
    _ ≤ (C / m ^ 2) / v ^ 2 + (b / m) / v ^ 2 := add_le_add hfirst hsecond
    _ = _ := by ring


theorem circularJacobiNormalization_of_huaPickrell (hmass : HuaPickrellNormalization) :
    CircularJacobiNormalization := by
  intro N β τ hβ hτ
  refine ⟨circularJacobiMass_pos N β τ, circularJacobiMass_lt_top N hβ.le hτ, ?_⟩
  rw [circularJacobiMass_eq_cayley, hmass N β τ hβ hτ,
    ← ENNReal.ofReal_mul (cayleyDensityFactor_pos N β τ).le]
  congr 1
  change cayleyDensityFactor N β τ *
    (circularJacobiGammaMass N β τ / cayleyDensityFactor N β τ) = _
  exact mul_div_cancel₀ _ (cayleyDensityFactor_pos N β τ).ne'

/-- The exact Hua–Pickrell mass is the remaining input to Proposition 2.3. -/
theorem proposition2_3_of_huaPickrellNormalization (hmass : HuaPickrellNormalization) :
    Proposition2_3 := by
  apply proposition2_3_of_normalization_and_summability
    (circularJacobiNormalization_of_huaPickrell hmass)
  intro β δ s hβ hδ hs hτ
  exact summable_morrisLogIncrement_sub_harmonic hβ δ s (by linarith) hτ

end CircJacMoments
