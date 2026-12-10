module

public import CircJacMoments.HuaPickrellAnalyticDensity

/-! The analytic normaliser (17) and its continuation to the closed beta half-plane. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace CircJacMoments

noncomputable section

private theorem half_mul_nat_re (β : ℂ) (j : ℕ) :
    (β / 2 * (j : ℂ)).re = β.re / 2 * (j : ℝ) := by
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_ofNat]
  simp [Complex.mul_re]

private theorem analyticGammaArgs_positive {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : -(1 / 2 : ℝ) < τ.re) (j : ℕ) :
    0 < (β / 2 * j + 2 * τ + 1).re ∧ 0 < (β / 2 * ((j : ℂ) + 1) + 1).re ∧
      0 < (β / 2 * j + τ + 1).re ∧ 0 < (β / 2 + 1).re := by
  rw [← Nat.cast_succ]
  have htwo : (2 * τ).re = 2 * τ.re := by simp [Complex.mul_re]
  have hhalf : (β / 2).re = β.re / 2 := by
    rw [← Complex.ofReal_ofNat]
    exact Complex.div_ofReal_re β 2
  have hj : 0 ≤ β.re / 2 * (j : ℝ) := by positivity
  have hj' : 0 ≤ β.re / 2 * ((j + 1 : ℕ) : ℝ) := by positivity
  simp only [Complex.add_re, half_mul_nat_re, htwo, hhalf, Complex.one_re]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem analyticHuaPickrellMass_ne_zero (N : ℕ) {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : -(1 / 2 : ℝ) < τ.re) : analyticHuaPickrellMass N β τ ≠ 0 := by
  unfold analyticHuaPickrellMass
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
  · rw [show Complex.cpow 2 (-β * N * ((N : ℂ) - 1) / 2 - 2 * N * τ) =
        Complex.exp (Complex.log 2 * (-β * N * ((N : ℂ) - 1) / 2 - 2 * N * τ)) from
      Complex.cpow_def_of_ne_zero two_ne_zero _]
    exact Complex.exp_ne_zero _
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    obtain ⟨h₁, h₂, h₃, h₄⟩ := analyticGammaArgs_positive hβ hτ j
    exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h₁)
      (Complex.Gamma_ne_zero_of_re_pos h₂)) (mul_ne_zero
        (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h₃)) (Complex.Gamma_ne_zero_of_re_pos h₄))

private theorem differentiableAt_gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n hn
  rw [hn, Complex.neg_re, Complex.natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem differentiableAt_analyticHuaPickrellMass_comp (N : ℕ) {b t : ℂ → ℂ} {z : ℂ}
    (hb : DifferentiableAt ℂ b z) (ht : DifferentiableAt ℂ t z)
    (hβ : 0 ≤ (b z).re) (hτ : -(1 / 2 : ℝ) < (t z).re) :
    DifferentiableAt ℂ (fun w => analyticHuaPickrellMass N (b w) (t w)) z := by
  have hpow : DifferentiableAt ℂ (fun w => Complex.cpow 2
      (-(b w) * N * ((N : ℂ) - 1) / 2 - 2 * N * t w)) z := by
    simp_rw [show ∀ w, Complex.cpow 2 (-(b w) * N * ((N : ℂ) - 1) / 2 - 2 * N * t w) =
         Complex.exp (Complex.log 2 * (-(b w) * N * ((N : ℂ) - 1) / 2 - 2 * N * t w)) from
      fun _ => Complex.cpow_def_of_ne_zero two_ne_zero _]
    fun_prop
  unfold analyticHuaPickrellMass
  refine (hpow.mul (differentiableAt_const _)).mul (DifferentiableAt.fun_finsetProd fun j _ => ?_)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := analyticGammaArgs_positive hβ hτ j
  have d₁ : DifferentiableAt ℂ (fun w => Complex.Gamma (b w / 2 * (j : ℂ) + 2 * t w + 1)) z :=
    (differentiableAt_gamma_of_re_pos h₁).comp z (by fun_prop)
  have d₂ : DifferentiableAt ℂ (fun w => Complex.Gamma (b w / 2 * ((j : ℂ) + 1) + 1)) z :=
    (differentiableAt_gamma_of_re_pos h₂).comp z (by fun_prop)
  have d₃ : DifferentiableAt ℂ (fun w => Complex.Gamma (b w / 2 * (j : ℂ) + t w + 1)) z :=
    (differentiableAt_gamma_of_re_pos h₃).comp z (by fun_prop)
  have d₄ : DifferentiableAt ℂ (fun w => Complex.Gamma (b w / 2 + 1)) z :=
    (differentiableAt_gamma_of_re_pos h₄).comp z (by fun_prop)
  exact (d₁.mul d₂).div ((d₃.pow 2).mul d₄) (mul_ne_zero
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h₃)) (Complex.Gamma_ne_zero_of_re_pos h₄))

theorem differentiableAt_analyticHuaPickrellMass_beta (N : ℕ) {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : -(1 / 2 : ℝ) < τ.re) :
    DifferentiableAt ℂ (fun b => analyticHuaPickrellMass N b τ) β :=
  differentiableAt_analyticHuaPickrellMass_comp N (b := id) (t := fun _ => τ)
    differentiableAt_id (differentiableAt_const τ) hβ hτ

theorem differentiableAt_analyticHuaPickrellMass_tau (N : ℕ) {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : -(1 / 2 : ℝ) < τ.re) :
    DifferentiableAt ℂ (fun t => analyticHuaPickrellMass N β t) τ :=
  differentiableAt_analyticHuaPickrellMass_comp N (b := fun _ => β) (t := id)
    (differentiableAt_const β) differentiableAt_id hβ hτ

private theorem analyticHuaPickrellWeight_ofReal {N : ℕ} (β τ : ℝ) (x : Tuple N) :
    analyticHuaPickrellWeight (β : ℂ) (τ : ℂ) x = (huaPickrellWeight β (τ : ℂ) x : ℂ) := by
  unfold analyticHuaPickrellWeight huaPickrellWeight
  simp only [Complex.ofReal_im, mul_zero, zero_mul, Real.exp_zero, mul_one, Complex.ofReal_mul,
    Complex.ofReal_prod]
  congr 1
  · exact Finset.prod_congr rfl fun p _ => (Complex.ofReal_cpow (abs_nonneg _) β).symm
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h : 0 ≤ 1 + x j ^ (2 : ℕ) := by positivity
    rw [Complex.ofReal_cpow h]
    congr 1
    · push_cast; rfl
    · push_cast
      simp only [Complex.ofReal_re]
      ring

private theorem analyticHuaPickrellMass_ofReal (N : ℕ) {β τ : ℝ} (hβ : 0 ≤ β)
    (hτ : -(1 / 2 : ℝ) < τ) :
    analyticHuaPickrellMass N (β : ℂ) (τ : ℂ) = (huaPickrellGammaMass N β (τ : ℂ) : ℂ) := by
  let e : ℝ := -β * N * ((N : ℝ) - 1) / 2 - 2 * N * τ
  let p : ℝ := ∏ j ∈ Finset.range N,
    let q := 1 + (j : ℝ) * β / 2
    Real.Gamma (q + 2 * τ) * Real.Gamma (q + β / 2) /
      (Real.Gamma (1 + β / 2) * Real.Gamma (q + τ) ^ (2 : ℕ))
  have hp (j : ℕ) : 0 < 1 + (j : ℝ) * β / 2 + τ := by
    linarith [show 0 ≤ (j : ℝ) * β / 2 by positivity]
  have hmass : huaPickrellGammaMass N β (τ : ℂ) = (2 : ℝ) ^ e * Real.pi ^ N * p := by
    unfold huaPickrellGammaMass circularJacobiGammaMass
    simp only [Complex.ofReal_re, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (hp _)).le]
    change (2 * Real.pi) ^ N * p / (2 : ℝ) ^ ((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ) = _
    rw [mul_pow, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_natCast]
    have hpow : (2 : ℝ) ^ e = 2 ^ (N : ℝ) *
        2 ^ (-((N : ℝ) + β * N * ((N : ℝ) - 1) / 2 + 2 * N * τ)) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      unfold e
      ring
    rw [hpow]
    ring
  rw [hmass]
  unfold analyticHuaPickrellMass
  push_cast
  rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  · congr 1
    change (2 : ℂ) ^ (-(β : ℂ) * N * ((N : ℂ) - 1) / 2 - 2 * N * (τ : ℂ)) = _
    congr 1
    unfold e
    push_cast
    ring
  · unfold p
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    have e₁ : ((1 + (j : ℝ) * β / 2 + 2 * τ : ℝ) : ℂ) = (β : ℂ) / 2 * (j : ℂ) + 2 * (τ : ℂ) + 1 := by
      push_cast; ring
    have e₂ : ((1 + (j : ℝ) * β / 2 + β / 2 : ℝ) : ℂ) = (β : ℂ) / 2 * ((j : ℂ) + 1) + 1 := by
      push_cast; ring
    have e₃ : ((1 + (j : ℝ) * β / 2 + τ : ℝ) : ℂ) = (β : ℂ) / 2 * (j : ℂ) + (τ : ℂ) + 1 := by
      push_cast; ring
    have e₄ : ((1 + β / 2 : ℝ) : ℂ) = (β : ℂ) / 2 + 1 := by push_cast; ring
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    simp only [Complex.Gamma_ofReal]
    ring

/-- The real edge of the analytic expression is the labelled Hua–Pickrell moment. -/
theorem analyticHuaPickrellTraceIntegral_ofReal (N r : ℕ) {β τ : ℝ} (hβ : 0 < β)
    (hτ : -(1 / 2 : ℝ) < τ) :
    analyticHuaPickrellTraceIntegral N r (β : ℂ) (τ : ℂ) =
      analyticHuaPickrellMass N (β : ℂ) (τ : ℂ) *
        ((∫ x : Tuple N, trace x ^ r ∂huaPickrellLaw N β (τ : ℂ)) : ℂ) := by
  let c := huaPickrellGammaMass N β (τ : ℂ)
  have hτ' : -(1 / 2 : ℝ) < (τ : ℂ).re := by simpa using hτ
  have hc : 0 < c := div_pos (circularJacobiGammaMass_pos N hβ hτ') (by positivity)
  have hmass : rawHuaPickrellLaw N β (τ : ℂ) univ = ENNReal.ofReal c :=
    huaPickrellNormalization N β (τ : ℂ) hβ hτ'
  rw [analyticHuaPickrellMass_ofReal N hβ.le hτ]
  unfold analyticHuaPickrellTraceIntegral
  simp only [analyticHuaPickrellWeight_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    integral_complex_ofReal]
  apply congrArg Complex.ofReal
  have hraw : (∫ x : Tuple N, trace x ^ r ∂rawHuaPickrellLaw N β (τ : ℂ)) =
      ∫ x : Tuple N, trace x ^ r * huaPickrellWeight β (τ : ℂ) x := by
    unfold rawHuaPickrellLaw weightedLaw
    rw [Measure.restrict_univ, integral_withDensity_eq_integral_toReal_smul
      (measurable_huaPickrellWeight β (τ : ℂ)).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (huaPickrellWeight_nonneg β (τ : ℂ) _)]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => mul_comm _ _
  rw [← hraw]
  change _ = c * ∫ x : Tuple N, trace x ^ r ∂normalize (rawHuaPickrellLaw N β (τ : ℂ))
  rw [normalize, hmass, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private theorem analyticHuaPickrellTraceIntegral_zero_eq_mass_open (N : ℕ) {β τ : ℂ}
    (hβ : 0 < β.re) (hτ : -(1 / 2 : ℝ) < τ.re) :
    analyticHuaPickrellTraceIntegral N 0 β τ = analyticHuaPickrellMass N β τ := by
  have hreal (b : ℝ) (hb : 0 < b) (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) :
      analyticHuaPickrellTraceIntegral N 0 (b : ℂ) t = analyticHuaPickrellMass N (b : ℂ) t := by
    have hb' : 0 ≤ (b : ℂ).re := by exact_mod_cast hb.le
    refine eqOn_halfPlane_of_eqOn_real (-(1 / 2 : ℝ))
      (fun z hz => differentiableAt_analyticHuaPickrellTraceIntegral_tau N 0 hb' (by simpa using hz))
      (fun z hz => differentiableAt_analyticHuaPickrellMass_tau N hb' hz) ?_ ht
    intro s hs
    have hprob := isProbabilityMeasure_huaPickrellLaw N hb.le (by exact_mod_cast hs : -(1 / 2 : ℝ) < (s : ℂ).re)
    rw [analyticHuaPickrellTraceIntegral_ofReal N 0 hb hs]
    simp [pow_zero]
  refine eqOn_halfPlane_of_eqOn_real 0
    (fun _ hz => differentiableAt_analyticHuaPickrellTraceIntegral_beta N 0 hz (by simpa using hτ))
    (fun _ hz => differentiableAt_analyticHuaPickrellMass_beta N hz.le hτ) (fun b hb => hreal b hb τ hτ) hβ

theorem analyticHuaPickrellTraceIntegral_zero_eq_mass (N : ℕ) {β τ : ℂ} (hβ : 0 ≤ β.re)
    (hτ : -(1 / 2 : ℝ) < τ.re) :
    analyticHuaPickrellTraceIntegral N 0 β τ = analyticHuaPickrellMass N β τ := by
  let b (n : ℕ) := β + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hb (n : ℕ) : 0 < (b n).re := by
    simp only [b, Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos hβ (by positivity)
  have ht : Tendsto b atTop (𝓝 β) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [b, Function.comp_apply, Complex.ofReal_zero, add_zero] using h.const_add β
  have hw : Tendsto b atTop (𝓝[{z : ℂ | 0 ≤ z.re}] β) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hb n).le⟩
  have hl₀ : Tendsto (fun z => analyticHuaPickrellTraceIntegral N 0 z τ)
      (𝓝[{z : ℂ | 0 ≤ z.re}] β) (𝓝 (analyticHuaPickrellTraceIntegral N 0 β τ)) :=
    continuousOn_analyticHuaPickrellTraceIntegral_beta N 0 (by simpa using hτ) β hβ
  have hl := hl₀.comp hw
  have hr := (differentiableAt_analyticHuaPickrellMass_beta N hβ hτ).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique hl
    (hr.congr fun n => (analyticHuaPickrellTraceIntegral_zero_eq_mass_open N (hb n) hτ).symm)

/-- Equations (17)–(18), throughout the closed beta half-plane. -/
theorem analyticHuaPickrellNormalization : AnalyticHuaPickrellNormalization := by
  intro N β τ hβ hτ
  refine ⟨analyticHuaPickrellMass_ne_zero N hβ hτ, ?_⟩
  simpa only [analyticHuaPickrellTraceIntegral, pow_zero, one_mul, analyticHuaPickrellWeight] using
    analyticHuaPickrellTraceIntegral_zero_eq_mass N hβ hτ

end

end CircJacMoments
