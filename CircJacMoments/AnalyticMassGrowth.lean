module

public import CircJacMoments.Targets
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for the reciprocal of the analytic normalising product in (17).
All Gamma ratios are controlled by beta integrals on the closed beta half-plane. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace CircJacMoments

noncomputable section

private theorem norm_betaIntegral_le_inv {u v : ℂ} (hu : 1 ≤ u.re) (hv : 0 < v.re) :
    ‖Complex.betaIntegral u v‖ ≤ v.re⁻¹ := by
  let g (x : ℝ) := (1 - x) ^ (v.re - 1)
  have hpow : IntervalIntegrable (fun x : ℝ => x ^ (v.re - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hg : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    have hi : IntervalIntegrable g volume 0 1 := by
      simpa only [g, sub_self, sub_zero] using (hpow.comp_sub_left 1).symm
    change Integrable g (volume.restrict (Ioo (0 : ℝ) 1))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact hi.1
  have hval : (∫ x in Ioo (0 : ℝ) 1, g x) = v.re⁻¹ := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    unfold g
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (v.re - 1)) 1,
      sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < v.re - 1)),
      sub_add_cancel, Real.one_rpow, Real.zero_rpow hv.ne', sub_zero, one_div]
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc, ← hval]
  apply norm_integral_le_of_norm_le hg
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
    ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
  simp only [Complex.sub_re, Complex.ofReal_re, g]
  apply mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  exact Real.rpow_le_one hx.1.le hx.2.le (sub_nonneg.mpr hu)

private theorem gamma_add_nat_eq_prod {z : ℂ} (hz : 0 < z.re) (L : ℕ) :
    Complex.Gamma (z + (L : ℂ)) = (∏ k ∈ Finset.range L, (z + (k : ℂ))) * Complex.Gamma z := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one, ih, Finset.prod_range_succ]
      · ring
      · intro h
        have hh := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hh
        linarith [Nat.cast_nonneg (α := ℝ) L]

private theorem norm_gamma_div_gamma_add_le {z : ℂ} {s : ℝ}
    (hz : 1 ≤ z.re) (hs : 0 < s) :
    ‖Complex.Gamma z / Complex.Gamma (z + (s : ℂ))‖ ≤
      s⁻¹ / Real.Gamma s := by
  have hG := Real.Gamma_pos_of_pos hs
  have hb := Complex.betaIntegral_eq_Gamma_mul_div z (s : ℂ)
    (zero_lt_one.trans_le hz) (by simpa)
  have hId : Complex.Gamma z / Complex.Gamma (z + (s : ℂ)) =
      Complex.betaIntegral z (s : ℂ) / Complex.Gamma (s : ℂ) := by
    rw [hb]
    have hsG := Complex.Gamma_ne_zero_of_re_pos (s := (s : ℂ)) (by simpa)
    field_simp
  rw [hId, norm_div, Complex.Gamma_ofReal, Complex.norm_of_nonneg hG.le]
  apply div_le_div_of_nonneg_right _ hG.le
  simpa using norm_betaIntegral_le_inv hz (show 0 < (s : ℂ).re by simpa)

private theorem norm_gamma_add_div_gamma_le {z : ℂ} {s : ℝ} {L : ℕ}
    (hz : 1 ≤ z.re) (hs : 0 < s) (hL : s < (L : ℝ)) :
    ‖Complex.Gamma (z + (s : ℂ)) / Complex.Gamma z‖ ≤
      (((L : ℝ) - s)⁻¹ / Real.Gamma ((L : ℝ) - s)) *
        ∏ k ∈ Finset.range L, ‖z + (k : ℂ)‖ := by
  let d : ℝ := (L : ℝ) - s
  have hd : 0 < d := sub_pos.mpr hL
  have hz' : 1 ≤ (z + (s : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hArg : z + (s : ℂ) + (d : ℂ) = z + (L : ℂ) := by
    dsimp only [d]
    push_cast
    ring
  have hId : Complex.Gamma (z + (s : ℂ)) / Complex.Gamma z =
      (Complex.Gamma (z + (s : ℂ)) / Complex.Gamma (z + (s : ℂ) + (d : ℂ))) *
        (∏ k ∈ Finset.range L, (z + (k : ℂ))) := by
    rw [hArg, gamma_add_nat_eq_prod (zero_lt_one.trans_le hz)]
    have hProd : (∏ k ∈ Finset.range L, (z + (k : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ hk => ?_
      have h := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp
  rw [hId, norm_mul, Complex.norm_prod]
  exact mul_le_mul_of_nonneg_right (norm_gamma_div_gamma_add_le hz' hd) (by positivity)

private def hpGammaArg (β : ℂ) (j : ℕ) : ℂ := β / 2 * (j : ℂ) + 1

private theorem hpGammaArg_re_ge_one {β : ℂ} (hβ : 0 ≤ β.re) (j : ℕ) :
    1 ≤ (hpGammaArg β j).re := by
  have h : (β / 2 * (j : ℂ)).re = β.re / 2 * (j : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.mul_re]
    norm_num [Complex.div_re]
  simp only [hpGammaArg, Complex.add_re, Complex.one_re, h]
  exact le_add_of_nonneg_left (mul_nonneg (div_nonneg hβ (by norm_num)) (Nat.cast_nonneg _))

private theorem norm_hpGammaArg_add_le (β : ℂ) (j k N L : ℕ) (hj : j ≤ N) (hk : k ≤ L) :
    ‖hpGammaArg β j + (k : ℂ)‖ ≤ ((N : ℝ) + (L : ℝ) + 1) * (1 + ‖β‖) := by
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hk' : (k : ℝ) ≤ L := by exact_mod_cast hk
  have hNorm : ‖β / 2 * (j : ℂ)‖ = ‖β‖ / 2 * (j : ℝ) := by simp
  calc
    _ ≤ (‖β / 2 * (j : ℂ)‖ + ‖(1 : ℂ)‖) + ‖(k : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖β‖ / 2 * (j : ℝ) + 1 + (k : ℝ) := by rw [hNorm, norm_one, Complex.norm_natCast]
    _ ≤ ‖β‖ * (N : ℝ) + 1 + (L : ℝ) := by
      have h := mul_le_mul (show ‖β‖ / 2 ≤ ‖β‖ by linarith [norm_nonneg β])
        hj' (Nat.cast_nonneg _) (norm_nonneg β)
      linarith
    _ ≤ _ := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (norm_nonneg β),
        Nat.cast_nonneg (α := ℝ) N, norm_nonneg β]

private def hpGammaFactor (β : ℂ) (τ : ℝ) (j : ℕ) : ℂ :=
  Complex.Gamma (hpGammaArg β j + 2 * (τ : ℂ)) * Complex.Gamma (hpGammaArg β (j+1)) /
    (Complex.Gamma (hpGammaArg β j + (τ : ℂ)) ^ 2 * Complex.Gamma (hpGammaArg β 1))

private def gammaRatioConstant (s : ℝ) : ℝ := s⁻¹ / Real.Gamma s

private theorem gammaRatioConstant_pos {s : ℝ} (hs : 0 < s) : 0 < gammaRatioConstant s :=
  div_pos (inv_pos.mpr hs) (Real.Gamma_pos_of_pos hs)

private theorem norm_hpGammaAdjacent_le {β : ℂ} (hβ : 0 ≤ β.re) (j : ℕ) :
    ‖Complex.Gamma (hpGammaArg β j) * Complex.Gamma (hpGammaArg β 1) /
      Complex.Gamma (hpGammaArg β (j+1))‖ ≤ ‖hpGammaArg β (j+1)‖ := by
  let z := hpGammaArg β j
  let w := hpGammaArg β 1
  let y := hpGammaArg β (j+1)
  have hz : 1 ≤ z.re := hpGammaArg_re_ge_one hβ j
  have hw : 1 ≤ w.re := hpGammaArg_re_ge_one hβ 1
  have hy : 1 ≤ y.re := hpGammaArg_re_ge_one hβ (j+1)
  have hsum : z + w = y + 1 := by
    unfold z w y hpGammaArg
    push_cast
    ring
  have hy0 : y ≠ 0 := by
    intro h
    norm_num [h] at hy
  have hEq : Complex.Gamma z * Complex.Gamma w / Complex.Gamma y =
      y * Complex.betaIntegral z w := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (zero_lt_one.trans_le hz) (zero_lt_one.trans_le hw),
      hsum, Complex.Gamma_add_one _ hy0]
    have hg := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le hy)
    field_simp
  change ‖Complex.Gamma z * Complex.Gamma w / Complex.Gamma y‖ ≤ ‖y‖
  rw [hEq, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg y)
    ((norm_betaIntegral_le_inv hz (zero_lt_one.trans_le hw)).trans (inv_le_one_of_one_le₀ hw))

private def hpGammaFactorBound (N L : ℕ) (τ : ℝ) : ℝ :=
  (gammaRatioConstant ((L : ℝ) - τ) * ((N : ℝ) + (L : ℝ) + 1) ^ L) ^ 2 *
    gammaRatioConstant (2 * τ) * ((N : ℝ) + (L : ℝ) + 1)

private theorem hpGammaFactorBound_pos (N L : ℕ) {τ : ℝ} (hτ : 0 < τ) (hL : τ < (L : ℝ)) :
    0 < hpGammaFactorBound N L τ := by
  unfold hpGammaFactorBound
  have h₁ := gammaRatioConstant_pos (sub_pos.mpr hL)
  have h₂ := gammaRatioConstant_pos (show 0 < 2 * τ by positivity)
  positivity

private theorem norm_hpGammaFactor_inv_le {β : ℂ} (hβ : 0 ≤ β.re)
    (N L : ℕ) {τ : ℝ} (hτ : 0 < τ) (hL : τ < (L : ℝ)) {j : ℕ} (hj : j < N) :
    ‖(hpGammaFactor β τ j)⁻¹‖ ≤ hpGammaFactorBound N L τ * (1 + ‖β‖) ^ (2 * L + 1) := by
  let z := hpGammaArg β j
  let y := hpGammaArg β (j+1)
  let w := hpGammaArg β 1
  let B : ℝ := 1 + ‖β‖
  let D : ℝ := (N : ℝ) + (L : ℝ) + 1
  let K : ℝ := gammaRatioConstant ((L : ℝ) - τ)
  let H : ℝ := gammaRatioConstant (2 * τ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := gammaRatioConstant_pos (sub_pos.mpr hL)
  have hH : 0 < H := gammaRatioConstant_pos (by positivity)
  have hz : 1 ≤ z.re := hpGammaArg_re_ge_one hβ j
  have hz0 := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le hz)
  have hId : (hpGammaFactor β τ j)⁻¹ =
      (Complex.Gamma (z + (τ : ℂ)) / Complex.Gamma z) ^ 2 *
      (Complex.Gamma z / Complex.Gamma (z + 2 * (τ : ℂ))) *
      (Complex.Gamma z * Complex.Gamma w / Complex.Gamma y) := by
    change (Complex.Gamma (z + 2 * (τ : ℂ)) * Complex.Gamma y /
        (Complex.Gamma (z + (τ : ℂ)) ^ 2 * Complex.Gamma w))⁻¹ = _
    have hy0 := Complex.Gamma_ne_zero_of_re_pos
      (zero_lt_one.trans_le (hpGammaArg_re_ge_one hβ (j+1)))
    have hzτ0 : Complex.Gamma (z + 2 * (τ : ℂ)) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
      linarith
    rw [inv_div]
    field_simp [show Complex.Gamma y ≠ 0 from hy0]
  have hProd : (∏ k ∈ Finset.range L, ‖z + (k : ℂ)‖) ≤ D ^ L * B ^ L := by
    calc
      _ ≤ ∏ _k ∈ Finset.range L, D * B := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => ?_
        exact norm_hpGammaArg_add_le β j k N L hj.le (Finset.mem_range.mp hk).le
      _ = _ := by simp [mul_pow]
  have hShift : ‖Complex.Gamma (z + (τ : ℂ)) / Complex.Gamma z‖ ≤ (K * D ^ L) * B ^ L := by
    calc
      _ ≤ K * ∏ k ∈ Finset.range L, ‖z + (k : ℂ)‖ :=
        norm_gamma_add_div_gamma_le hz hτ hL
      _ ≤ K * (D ^ L * B ^ L) := mul_le_mul_of_nonneg_left hProd hK.le
      _ = _ := by ring
  have hInvShift : ‖Complex.Gamma z / Complex.Gamma (z + 2 * (τ : ℂ))‖ ≤ H := by
    simpa only [H, gammaRatioConstant, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      norm_gamma_div_gamma_add_le hz (show (0 : ℝ) < 2 * τ by positivity)
  have hAdjacent : ‖Complex.Gamma z * Complex.Gamma w / Complex.Gamma y‖ ≤ D * B := by
    refine (norm_hpGammaAdjacent_le hβ j).trans ?_
    simpa only [Nat.cast_zero, add_zero] using
      norm_hpGammaArg_add_le β (j+1) 0 N L (Nat.succ_le_of_lt hj) (Nat.zero_le L)
  rw [hId, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ ((K * D ^ L) * B ^ L) ^ 2 * H * (D * B) := by
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) hShift 2
      exact mul_le_mul (mul_le_mul h₁ hInvShift (norm_nonneg _) (by positivity))
        hAdjacent (norm_nonneg _) (by positivity)
    _ = _ := by
      change _ = ((K * D ^ L) ^ 2 * H * D) * B ^ (2 * L + 1)
      rw [show 2 * L + 1 = L * 2 + 1 by omega, pow_succ B, pow_mul B, mul_pow]
      ring

private theorem analyticHuaPickrellMass_eq_factored (N : ℕ) (β : ℂ) (τ : ℝ) :
    analyticHuaPickrellMass N β (τ : ℂ) =
      Complex.cpow 2 (-β * N * ((N : ℂ) - 1) / 2 - 2 * N * (τ : ℂ)) *
        (Real.pi : ℂ) ^ N * ∏ j ∈ Finset.range N, hpGammaFactor β τ j := by
  unfold analyticHuaPickrellMass
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold hpGammaFactor hpGammaArg
  push_cast
  simp only [mul_one]
  ring_nf

/-- The reciprocal analytic Hua–Pickrell mass has polynomial times exponential
growth on the closed right half-plane, for each fixed positive real shape. -/
theorem inv_analyticHuaPickrellMass_growth (N : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ (C A : ℝ) (m : ℕ), 0 < C ∧ 0 ≤ A ∧
      ∀ β : ℂ, 0 ≤ β.re →
        ‖(analyticHuaPickrellMass N β (τ : ℂ))⁻¹‖ ≤
          C * (1 + ‖β‖) ^ m * Real.exp (A * β.re) := by
  obtain ⟨L, hL⟩ := exists_nat_gt τ
  let K := hpGammaFactorBound N L τ
  let A : ℝ := (N : ℝ) * ((N : ℝ) - 1) / 2 * Real.log 2
  let E : ℝ := Real.exp (2 * (N : ℝ) * τ * Real.log 2)
  have hK : 0 < K := hpGammaFactorBound_pos N L hτ hL
  have hA : 0 ≤ A := by
    have hN : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by
      cases N with
      | zero => simp
      | succ n => push_cast; simp; positivity
    exact mul_nonneg (div_nonneg hN (by norm_num)) (Real.log_nonneg (by norm_num))
  refine ⟨E * (Real.pi ^ N)⁻¹ * K ^ N, A, (2 * L + 1) * N, by positivity, hA, ?_⟩
  intro β hβ
  let B : ℝ := 1 + ‖β‖
  let P : ℂ := -β * N * ((N : ℂ) - 1) / 2 - 2 * N * (τ : ℂ)
  have hProd : (∏ j ∈ Finset.range N, ‖(hpGammaFactor β τ j)⁻¹‖) ≤
      K ^ N * B ^ ((2 * L + 1) * N) := by
    calc
      _ ≤ ∏ _j ∈ Finset.range N, K * B ^ (2 * L + 1) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj =>
          norm_hpGammaFactor_inv_le hβ N L hτ hL (Finset.mem_range.mp hj)
      _ = _ := by rw [Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul]
  have hRe : P.re = -β.re * (N : ℝ) * ((N : ℝ) - 1) / 2 - 2 * (N : ℝ) * τ := by
    unfold P
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    norm_num [Complex.div_re, Complex.mul_re, Complex.sub_re, Complex.normSq_apply]
  have hScale : ‖Complex.cpow 2 P‖⁻¹ = E * Real.exp (A * β.re) := by
    change ‖(((2 : ℝ) : ℂ) ^ P)‖⁻¹ = E * Real.exp (A * β.re)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos two_pos, ← Real.rpow_neg two_pos.le,
      Real.rpow_def_of_pos two_pos, ← Real.exp_add, hRe]
    congr 1
    dsimp only [E, A]
    ring
  calc
    _ = ‖Complex.cpow 2 P‖⁻¹ * (Real.pi ^ N)⁻¹ *
        ∏ j ∈ Finset.range N, ‖(hpGammaFactor β τ j)⁻¹‖ := by
      rw [analyticHuaPickrellMass_eq_factored]
      simp only [P, norm_inv, norm_mul, norm_pow,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_prod, mul_inv, Finset.prod_inv_distrib,
        mul_comm, mul_assoc]
    _ ≤ (E * Real.exp (A * β.re)) * (Real.pi ^ N)⁻¹ *
        (K ^ N * B ^ ((2 * L + 1) * N)) := by
      rw [hScale]
      exact mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = _ := by change _ = _ * B ^ _ * _; ring

end

end CircJacMoments
