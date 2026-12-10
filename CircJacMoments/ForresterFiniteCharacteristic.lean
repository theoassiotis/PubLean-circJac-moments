module

public import CircJacMoments.ForresterCauchyCoefficients
public import CircJacMoments.ForresterConfluentCoefficients
public import CircJacMoments.ForresterPrefactor
public import CircJacMoments.Section4Checkpoint

/-! The finite even-moment identity yields the integer slice of Theorem 2.4.
Forrester's finite characteristic function (2.49) is one way to supply
that identity. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace CircJacMoments

noncomputable section

/-- The positive-side finite Cauchy characteristic identity (2.49) of
Forrester v1, after replacing the Fourier argument by `t/N`. -/
def ForresterFiniteCharacteristic : Prop :=
  ∀ (N : ℕ) (β : ℝ) (s : ℕ) (t : ℝ), 0 < N → 0 < β → 0 < t →
    charFun (Measure.map (fun x : Tuple N => trace x / (N : ℝ))
      (huaPickrellLaw N β ((s : ℝ) : ℂ))) t =
      ((Real.exp (-t) * ∑ k ∈ Finset.range (s * N + 1),
        forresterScaledJackCoefficient N β s k * t ^ k : ℝ) : ℂ)

/-- The finite characteristic identity at a single ensemble parameter
and tilt. This lets the Carlson seed use precisely the positive even beta
values and positive integer tilts it needs. -/
def ForresterFiniteCharacteristicAt (β : ℝ) (s : ℕ) : Prop :=
  ∀ (N : ℕ) (t : ℝ), 0 < N → 0 < t →
    charFun (Measure.map (fun x : Tuple N => trace x / (N : ℝ))
      (huaPickrellLaw N β ((s : ℝ) : ℂ))) t =
      ((Real.exp (-t) * ∑ k ∈ Finset.range (s * N + 1),
        forresterScaledJackCoefficient N β s k * t ^ k : ℝ) : ℂ)

private theorem huaPickrell_scaledTrace_evenPow_eq_forresterCoefficient_at
    {β : ℝ} {s : ℕ} (hf : ForresterFiniteCharacteristicAt β s) {N : ℕ} (hN : 0 < N)
    (hβ : 0 < β) {h : ℕ} (hhs : h ≤ s) :
    (∫ x : Tuple N, (trace x / (N : ℝ)) ^ (2 * h)
      ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
      (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) *
        forresterScaledCharacteristicCoefficient N β s (2 * h) := by
  rw [integral_huaPickrell_scaledTrace_evenPow_eq_expFinsetCoeff_of_positive hN hβ hhs
    (s * N) (forresterScaledJackCoefficient N β s)
    (fun t ht => hf N t hN ht), forresterScaledCharacteristicCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hc : (if k ≤ s * N then forresterScaledJackCoefficient N β s k else 0) =
      forresterScaledJackCoefficient N β s k := by
    by_cases hk : k ≤ s * N
    · simp [hk]
    · rw [ite_eq_right hk, forresterScaledJackCoefficient_eq_zero_of_degree_lt N β (lt_of_not_ge hk)]
  rw [hc]
  ring

theorem huaPickrell_scaledTrace_evenPow_eq_forresterCoefficient
    (hf : ForresterFiniteCharacteristic) {N : ℕ} (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) {s h : ℕ} (hhs : h ≤ s) :
    (∫ x : Tuple N, (trace x / (N : ℝ)) ^ (2 * h)
      ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
      (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) *
        forresterScaledCharacteristicCoefficient N β s (2 * h) :=
  huaPickrell_scaledTrace_evenPow_eq_forresterCoefficient_at
    (fun n t hn ht => hf n β s t hn hβ ht) hN hβ hhs

/-- The finite trace moment at positive beta, with integer tilt and even degree. -/
def ForresterFiniteEvenMoments : Prop :=
  ∀ (N : ℕ) (β : ℝ) (s h : ℕ), 0 < N → 0 < β → h ≤ s →
    (∫ x : Tuple N, (trace x / (N : ℝ)) ^ (2 * h)
      ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) =
      (-1 : ℝ) ^ h * ((2 * h).factorial : ℝ) *
        forresterScaledCharacteristicCoefficient N β s (2 * h)

/-- The finite even moments yield the source's integer joint-moment limit,
with its Gamma prefactor and Fourier sign. -/
theorem forresterIntegerLimit_of_finiteEvenMoments (hf : ForresterFiniteEvenMoments) :
    ForresterIntegerLimit := by
  intro β s h hβ hhs
  have htrace := tendsto_forresterScaledCharacteristic_even β s h
  have hnorm := (tendsto_circularJacobi_integer_mass hβ s).div_const ((2 : ℝ) ^ (2 * h))
  refine (hnorm.mul htrace).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hm : (h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hhs
  have hτ : -(1 / 2 : ℝ) < (s : ℝ) + (0 : ℂ).re := by simp; linarith
  have hhτ : (h : ℝ) < (s : ℝ) + (0 : ℂ).re + 1 / 2 := by simp; linarith
  have hPow : (2 : ℝ) ^ (-2 * (h : ℝ)) = ((2 : ℝ) ^ (2 * h))⁻¹ := by
    rw [neg_mul, Real.rpow_neg two_pos.le, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_mul, Real.rpow_natCast]
  have hAbs (x : ℝ) : absPower (2 * (h : ℝ)) x = x ^ (2 * h) := by
    have he : Even (2 * h) := ⟨h, two_mul h⟩
    unfold absPower
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast, he.pow_abs]
  rw [normalizedJointMoment_eq_product hN hβ 0 (s : ℝ) (h : ℝ)
    (by norm_num) hτ (by linarith) hhτ, add_zero, hPow]
  simp_rw [hAbs, hf N β s h hN hβ hhs]
  ring

/-- Forrester's finite characteristic function gives the integer joint-moment limit. -/
theorem forresterIntegerLimit_of_finiteCharacteristic (hf : ForresterFiniteCharacteristic) :
    ForresterIntegerLimit :=
  forresterIntegerLimit_of_finiteEvenMoments (fun _ _ _ _ hN hβ hhs =>
    huaPickrell_scaledTrace_evenPow_eq_forresterCoefficient hf hN hβ hhs)

theorem theorem1_1_of_forresterFiniteCharacteristic (hf : ForresterFiniteCharacteristic) :
    Theorem1_1 :=
  theorem1_1_of_forrester (forresterIntegerLimit_of_finiteCharacteristic hf)

theorem corollary1_2_of_forresterFiniteCharacteristic (hf : ForresterFiniteCharacteristic) :
    Corollary1_2 :=
  corollary1_2_of_forrester (forresterIntegerLimit_of_finiteCharacteristic hf)

/-- The finite characteristic input on the set of parameters used in
Section 4. At degree zero the seed follows from the probability law. -/
def EvenBetaForresterFiniteCharacteristic : Prop :=
  ∀ m s : ℕ, 0 < m → 0 < s → ForresterFiniteCharacteristicAt (2 * (m : ℝ)) s

private theorem absPower_nat_even (h : ℕ) (x : ℝ) : absPower (2 * (h : ℝ)) x = x ^ (2 * h) := by
  have he : Even (2 * h) := ⟨h, two_mul h⟩
  unfold absPower
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast, he.pow_abs]

theorem forresterEvenMomentAgreement_of_evenBetaFiniteCharacteristic
    (hF : EvenBetaForresterFiniteCharacteristic) : ForresterEvenMomentAgreement := by
  intro m h s hm hhs
  let β : ℝ := 2 * (m : ℝ)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hτ₀ : -(1 / 2 : ℝ) < ((s : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  change finiteTraceEvenMomentSum β (s : ℝ) h = evenMomentFormula β (s : ℝ) h
  by_cases hh : h = 0
  · subst h
    let _ := isProbabilityMeasure_huaPickrellLaw 0 hβ.le hτ₀
    simp [finiteTraceEvenMomentSum]
  have hs : 0 < s := (Nat.pos_of_ne_zero hh).trans_le hhs
  let τ : OV.Ensembles.HPParameter := ⟨((s : ℝ) : ℂ), hτ₀⟩
  have hτ : 0 < τ.value.re := by
    change 0 < ((s : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact Nat.cast_pos.mpr hs
  have hhs' : (h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hhs
  have hrad : 2 * (h : ℝ) < 2 * τ.value.re + 1 := by
    change 2 * (h : ℝ) < 2 * ((s : ℝ) : ℂ).re + 1
    rw [Complex.ofReal_re]
    linarith
  let μ := huaPickrellTraceLimitLaw β hβ τ
  have hw := isHuaPickrellLimit_huaPickrellTraceLimitLaw β hβ τ
  have hMom := (huaPickrellTraceLimitLaw_moments_tendsto β hβ τ hτ
    (show 0 ≤ 2 * (h : ℝ) by positivity) hrad).2
  simp only [absPower_nat_even h] at hMom
  have hTarget := tendsto_forresterScaledCharacteristic_even β s h
  have hSeed :
      Tendsto (fun N : ℕ => ∫ x : Tuple N, (trace x / (N : ℝ)) ^ (2 * h)
        ∂huaPickrellLaw N β ((s : ℝ) : ℂ)) atTop (𝓝 (forresterRestrictedPartitionSum β s h)) := by
    refine hTarget.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (huaPickrell_scaledTrace_evenPow_eq_forresterCoefficient_at (hF m s hm hs) hN hβ hhs).symm
  have hEq := tendsto_nhds_unique hMom hSeed
  have hIntegral := (integral_huaPickrellLimit_evenPow_eq_finiteTraceEvenMomentSum β (s : ℝ) hβ h
    (by linarith) μ hw).2
  exact hIntegral.symm.trans (hEq.trans (forresterRestrictedPartitionSum_eq_evenMomentFormula hβ hhs))

theorem theorem1_1_of_evenBetaForresterFiniteCharacteristic
    (hF : EvenBetaForresterFiniteCharacteristic) : Theorem1_1 :=
  ⟨theorem1_1Convergence, barnesNormalization, theorem1_1EvenMoments_of_integer_agreement
    (forresterEvenMomentAgreement_of_evenBetaFiniteCharacteristic hF)⟩

theorem corollary1_2_of_evenBetaForresterFiniteCharacteristic
    (hF : EvenBetaForresterFiniteCharacteristic) : Corollary1_2 :=
  corollary1_2_of_evenMoments (theorem1_1_of_evenBetaForresterFiniteCharacteristic hF).2.2

end
end CircJacMoments
