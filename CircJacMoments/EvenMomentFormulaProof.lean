module

public import CircJacMoments.HuaPickrellAnalyticNormalization
public import CircJacMoments.AnalyticMassGrowth
public import CircJacMoments.HuaPickrellRationality
public import CircJacMoments.CarlsonHalfPlane
public import CircJacMoments.EvenMomentContinuation

/-! Section 4, from integer agreement (34) to the even moments (7). -/

@[expose] public section

open MeasureTheory

namespace CircJacMoments

noncomputable section

/-- The finite linear combination in (16), with the Gamma mass (17) in each denominator. -/
def analyticFiniteTraceEvenMomentSum (β : ℂ) (τ : ℝ) (h : ℕ) : ℂ :=
  (1 / ((2 * h).factorial : ℂ)) * ∑ k ∈ Finset.range (2 * h + 1),
    (-1 : ℂ) ^ (2 * h - k) * ((2 * h).choose k : ℂ) *
      (analyticHuaPickrellTraceIntegral k (2 * h) β (τ : ℂ) /
        analyticHuaPickrellMass k β (τ : ℂ))

private theorem evenOrder_strip {τ : ℝ} {h : ℕ} (hτ : (h : ℝ) - 1 / 2 < τ) :
    ((2 * h : ℕ) : ℝ) / 2 - 1 / 2 < (τ : ℂ).re := by
  push_cast
  simp only [Complex.ofReal_re]
  linarith

theorem analyticFiniteTraceEvenMomentSum_ofReal {β τ : ℝ} {h : ℕ} (hβ : 0 < β)
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    analyticFiniteTraceEvenMomentSum β τ h = (finiteTraceEvenMomentSum β τ h : ℂ) := by
  have hτ₀ : -(1 / 2 : ℝ) < τ := by linarith [Nat.cast_nonneg (α := ℝ) h]
  unfold analyticFiniteTraceEvenMomentSum finiteTraceEvenMomentSum
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [analyticHuaPickrellTraceIntegral_ofReal k _ hβ hτ₀]
  congr 1
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal]
  exact mul_div_cancel_left₀ _ (analyticHuaPickrellMass_ne_zero k (β := (β : ℂ)) (τ := (τ : ℂ))
    (by simpa using hβ.le) (by simpa using hτ₀))

theorem differentiableOn_analyticFiniteTraceEvenMomentSum {τ : ℝ} {h : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    DifferentiableOn ℂ (fun β => analyticFiniteTraceEvenMomentSum β τ h) {β | 0 < β.re} := by
  intro β (hβ : 0 < β.re)
  have hτ₀ : -(1 / 2 : ℝ) < (τ : ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  apply DifferentiableAt.differentiableWithinAt
  unfold analyticFiniteTraceEvenMomentSum
  apply (differentiableAt_const _).mul
  apply DifferentiableAt.fun_sum
  intro k _
  exact (differentiableAt_const _).mul
    ((differentiableAt_analyticHuaPickrellTraceIntegral_beta k _ hβ (evenOrder_strip hτ)).div
      (differentiableAt_analyticHuaPickrellMass_beta k hβ.le hτ₀)
      (analyticHuaPickrellMass_ne_zero k hβ.le hτ₀))

theorem continuousOn_analyticFiniteTraceEvenMomentSum {τ : ℝ} {h : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    ContinuousOn (fun β => analyticFiniteTraceEvenMomentSum β τ h) {β | 0 ≤ β.re} := by
  have hτ₀ : -(1 / 2 : ℝ) < (τ : ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  unfold analyticFiniteTraceEvenMomentSum
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro k _
  refine continuousOn_const.mul
    ((continuousOn_analyticHuaPickrellTraceIntegral_beta k _ (evenOrder_strip hτ)).div ?_ ?_)
  · intro β (hβ : 0 ≤ β.re)
    exact (differentiableAt_analyticHuaPickrellMass_beta k hβ hτ₀).continuousAt.continuousWithinAt
  · intro β (hβ : 0 ≤ β.re)
    exact analyticHuaPickrellMass_ne_zero k hβ hτ₀

private def HalfPlaneGrowth (f : ℂ → ℂ) : Prop :=
  ∃ (C A : ℝ) (m : ℕ), 0 ≤ C ∧ 0 ≤ A ∧
    ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ m * Real.exp (A * z.re)

private theorem HalfPlaneGrowth.const (c : ℂ) : HalfPlaneGrowth (fun _ => c) :=
  ⟨‖c‖, 0, 0, norm_nonneg _, le_rfl, by simp⟩

private theorem HalfPlaneGrowth.mul {f g : ℂ → ℂ} (hf : HalfPlaneGrowth f)
    (hg : HalfPlaneGrowth g) : HalfPlaneGrowth (fun z => f z * g z) := by
  obtain ⟨C, A, m, hC, hA, hf⟩ := hf
  obtain ⟨D, B, n, hD, hB, hg⟩ := hg
  refine ⟨C * D, A + B, m + n, mul_nonneg hC hD, add_nonneg hA hB, ?_⟩
  intro z hz
  rw [norm_mul]
  calc
    ‖f z‖ * ‖g z‖ ≤
        (C * (1 + ‖z‖) ^ m * Real.exp (A * z.re)) *
          (D * (1 + ‖z‖) ^ n * Real.exp (B * z.re)) :=
      mul_le_mul (hf z hz) (hg z hz) (norm_nonneg _) (by positivity)
    _ = C * D * (1 + ‖z‖) ^ (m + n) * Real.exp ((A + B) * z.re) := by
      rw [add_mul, Real.exp_add, pow_add]
      ring

private theorem growth_bound_mono {C A B : ℝ} {m n : ℕ} {z : ℂ}
    (hC : 0 ≤ C) (hAB : A ≤ B) (hmn : m ≤ n) (hz : 0 ≤ z.re) :
    C * (1 + ‖z‖) ^ m * Real.exp (A * z.re) ≤
      C * (1 + ‖z‖) ^ n * Real.exp (B * z.re) := by
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAB hz)) (by positivity)
    (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) hmn) hC

private theorem HalfPlaneGrowth.add {f g : ℂ → ℂ} (hf : HalfPlaneGrowth f)
    (hg : HalfPlaneGrowth g) : HalfPlaneGrowth (fun z => f z + g z) := by
  obtain ⟨C, A, m, hC, hA, hf⟩ := hf
  obtain ⟨D, B, n, hD, hB, hg⟩ := hg
  refine ⟨C + D, A + B, m + n, add_nonneg hC hD, add_nonneg hA hB, ?_⟩
  intro z hz
  calc
    ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖z‖) ^ (m + n) * Real.exp ((A + B) * z.re) +
        D * (1 + ‖z‖) ^ (m + n) * Real.exp ((A + B) * z.re) :=
      add_le_add
        ((hf z hz).trans (growth_bound_mono hC (by linarith) (by omega) hz))
        ((hg z hz).trans (growth_bound_mono hD (by linarith) (by omega) hz))
    _ = _ := by ring

private theorem HalfPlaneGrowth.sub {f g : ℂ → ℂ} (hf : HalfPlaneGrowth f)
    (hg : HalfPlaneGrowth g) : HalfPlaneGrowth (fun z => f z - g z) := by
  have hneg : HalfPlaneGrowth (fun z => -g z) := by
    simpa only [HalfPlaneGrowth, norm_neg] using hg
  simpa only [sub_eq_add_neg] using hf.add hneg

private theorem HalfPlaneGrowth.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ k ∈ s, HalfPlaneGrowth (f k)) : HalfPlaneGrowth (fun z => ∑ k ∈ s, f k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HalfPlaneGrowth.const 0
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem analyticFiniteTraceEvenMomentSum_growth {τ : ℝ} {h : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) (hτpos : 0 < τ) :
    HalfPlaneGrowth (fun β => analyticFiniteTraceEvenMomentSum β τ h) := by
  unfold analyticFiniteTraceEvenMomentSum
  apply (HalfPlaneGrowth.const _).mul
  apply HalfPlaneGrowth.sum
  intro k _
  obtain ⟨C, hC, hnum⟩ := analyticHuaPickrellTraceIntegral_bounded k (2 * h) (evenOrder_strip hτ)
  obtain ⟨D, A, m, hD, hA, hden⟩ := inv_analyticHuaPickrellMass_growth k τ hτpos
  have hN : HalfPlaneGrowth (fun z => analyticHuaPickrellTraceIntegral k (2 * h) z (τ : ℂ)) :=
    ⟨C, 0, 0, hC, le_rfl, by simpa using hnum⟩
  have hD' : HalfPlaneGrowth (fun z => (analyticHuaPickrellMass k z (τ : ℂ))⁻¹) :=
    ⟨D, A, m, hD.le, hA, hden⟩
  simpa only [div_eq_mul_inv] using (HalfPlaneGrowth.const _).mul (hN.mul hD')

private theorem evenMomentFormulaComplex_growth {τ : ℝ} {h : ℕ}
    (hτ : (h : ℝ) - 1 / 2 < τ) :
    HalfPlaneGrowth (fun β => evenMomentFormulaComplex β τ h) := by
  obtain ⟨C, hC, hg⟩ := evenMomentFormulaComplex_polynomial_growth hτ
  exact ⟨C, 0, 4 * h, hC, le_rfl, by simpa using hg⟩

/-- The source equality (34) restricted to positive even beta and integer tau. -/
def ForresterEvenMomentAgreement : Prop :=
  ∀ m h n : ℕ, 0 < m → h ≤ n →
    finiteTraceEvenMomentSum (2 * (m : ℝ)) (n : ℝ) h =
      evenMomentFormula (2 * (m : ℝ)) (n : ℝ) h

/-- Section 4's Carlson argument. The sole premise is integer agreement (34). -/
theorem theorem1_1EvenMoments_of_integer_agreement (hInt : ForresterEvenMomentAgreement) :
    Theorem1_1EvenMoments := by
  intro β τ h μ hβ hτ hμ
  by_cases hh : h = 0
  · subst h
    exact integral_zeroPow_eq_evenMomentFormula β τ μ
  have hτpos : 0 < τ := by
    have hh' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
    linarith
  let f (z : ℂ) := analyticFiniteTraceEvenMomentSum z τ h - evenMomentFormulaComplex z τ h
  have hd : DifferentiableOn ℂ f {z | 0 < z.re} :=
    (differentiableOn_analyticFiniteTraceEvenMomentSum hτ).sub
      (differentiableOn_evenMomentFormulaComplex hτ)
  have hc : ContinuousOn f {z | 0 ≤ z.re} :=
    (continuousOn_analyticFiniteTraceEvenMomentSum hτ).sub
      (continuousOn_evenMomentFormulaComplex hτ)
  obtain ⟨C, A, m, _, _, hM⟩ := (analyticFiniteTraceEvenMomentSum_growth hτ hτpos).sub
    (evenMomentFormulaComplex_growth hτ)
  have hZ (n : ℕ) : f (2 * ((n : ℂ) + 1)) = 0 := by
    let k := n + 1
    have hk : 0 < k := Nat.succ_pos n
    have hkβ : 0 < 2 * (k : ℝ) := by positivity
    have hEq := finiteTraceEvenMomentSum_eq_evenMomentFormula_of_integer_agreement k h hk
      (fun j hj => hInt k h j hk hj) hτ
    rw [show 2 * ((n : ℂ) + 1) = ((2 * (k : ℝ) : ℝ) : ℂ) by
      push_cast [k]
      rfl]
    dsimp only [f]
    rw [analyticFiniteTraceEvenMomentSum_ofReal hkβ hτ,
      evenMomentFormulaComplex_ofReal hkβ hτ, hEq, sub_self]
  have hzero := carlsonHalfPlane_eq_zero_of_growth hd hc hM hZ (β : ℂ) (by simpa using hβ.le)
  change analyticFiniteTraceEvenMomentSum (β : ℂ) τ h - evenMomentFormulaComplex (β : ℂ) τ h = 0 at hzero
  rw [analyticFiniteTraceEvenMomentSum_ofReal hβ hτ, evenMomentFormulaComplex_ofReal hβ hτ] at hzero
  obtain ⟨hi, heq⟩ := integral_huaPickrellLimit_evenPow_eq_finiteTraceEvenMomentSum β τ hβ h hτ μ hμ
  exact ⟨hi, heq.trans (Complex.ofReal_injective (sub_eq_zero.mp hzero))⟩

end
end CircJacMoments
