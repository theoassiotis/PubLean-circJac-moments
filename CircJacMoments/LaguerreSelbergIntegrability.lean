module

public import CircJacMoments.LaguerreNormalization
public import CircJacMoments.LaguerreScaling
import OV.InverseGammaIntegrability
import OV.VandermondeBound
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! The fixed multiplier in (39), including its finite reciprocal-trace
moment. A product of one-variable Gamma envelopes gives the full moment range
`r - 1 < ν` needed for the dominated limit to (40). -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

/-- The factor in (39) that is independent of the Jacobi cutoff. -/
def laguerreSelbergMultiplier {N : ℕ} (β ν : ℝ) (r : ℕ) (x : Tuple N) : ℝ :=
  reciprocalTrace x ^ r * OV.Ensembles.vandermondePower β x * ∏ i, x i ^ ν

theorem measurable_laguerreSelbergMultiplier (N : ℕ) (β ν : ℝ) (r : ℕ) :
    Measurable (laguerreSelbergMultiplier (N := N) β ν r) := by
  unfold laguerreSelbergMultiplier
  exact ((measurable_reciprocalTrace N).pow_const r |>.mul
    (OV.Ensembles.measurable_vandermondePower β N)).mul
    (Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).pow_const ν)

theorem laguerreSelbergMultiplier_mul_exp {N : ℕ} (β ν : ℝ) (r : ℕ) (x : Tuple N) :
    laguerreSelbergMultiplier β ν r x * (∏ i, Real.exp (-x i)) =
      reciprocalTrace x ^ r * laguerreWeight β ν x := by
  unfold laguerreSelbergMultiplier laguerreWeight OV.Ensembles.vandermondePower
    OV.Ensembles.indexPairs pairs
  rw [Finset.prod_mul_distrib]
  ring

private def gammaEnvelope (a p x : ℝ) : ℝ := x ^ a * (1 + x) ^ p * Real.exp (-x)

private theorem integrableOn_gammaEnvelope {a p : ℝ} (ha : -1 < a) (hp : 0 ≤ p) :
    IntegrableOn (gammaEnvelope a p) (Ioi 0) := by
  have hΓ (q : ℝ) (hq : -1 < q) :
      IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ q) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using (Real.GammaIntegral_convergent (s := q + 1) (by linarith))
  have hi := ((hΓ a ha).add (hΓ (a+p) (by linarith))).const_mul ((2 : ℝ)^p)
  apply hi.mono' (by unfold gammaEnvelope; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have hn : 0 ≤ gammaEnvelope a p x := by
    unfold gammaEnvelope
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  calc
    gammaEnvelope a p x ≤ x ^ a * ((2 : ℝ) ^ p * (1 + x ^ p)) * Real.exp (-x) := by
      unfold gammaEnvelope
      gcongr
      exact OV.Ensembles.one_add_rpow_le x p hx'.le hp
    _ = (2 : ℝ) ^ p * (Real.exp (-x) * x ^ a + Real.exp (-x) * (x ^ a * x ^ p)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx']
      rfl

private theorem integrableOn_positiveBox_product {N : ℕ} (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ioi 0)) : IntegrableOn (fun x : Tuple N => ∏ i, g (x i)) (positiveBox N) := by
  have hBox : positiveBox N = univ.pi (fun _ : Fin N => Ioi (0 : ℝ)) := by
    ext x
    simp [positiveBox, Set.mem_pi]
  rw [IntegrableOn, hBox, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ : Fin N => hg)

private theorem reciprocalTrace_le_product {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N) :
    reciprocalTrace x ≤ (N : ℝ) * ∏ i, (1 + (x i)⁻¹) := by
  have hfac (i : Fin N) : 1 ≤ 1 + (x i)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr (hx i).le)
  unfold reciprocalTrace
  calc
    _ ≤ ∑ _i : Fin N, ∏ i, (1 + (x i)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (le_add_of_nonneg_left zero_le_one).trans
      rw [← Finset.mul_prod_erase _ _ hi]
      exact le_mul_of_one_le_right (zero_le_one.trans (hfac i))
        (Finset.one_le_prod₀ (fun j _ => hfac j))
    _ = _ := by simp [nsmul_eq_mul]

private theorem inverseTrace_gammaEnvelope_pointwise {x : ℝ} (hx : 0 < x) (ν p : ℝ) (r : ℕ) :
    (1 + x⁻¹) ^ r * (1 + x) ^ p * (x ^ ν * Real.exp (-x)) =
      gammaEnvelope (ν - (r : ℝ)) (p + (r : ℝ)) x := by
  have he : 1 + x⁻¹ = (1+x) / x := by
    field_simp
    ring
  rw [he, ← Real.rpow_natCast, Real.div_rpow (by positivity) hx.le, div_eq_mul_inv,
    ← Real.rpow_neg hx.le]
  unfold gammaEnvelope
  rw [sub_eq_add_neg ν, Real.rpow_add hx, Real.rpow_add (by positivity : 0 < 1 + x)]
  ring

/-- Integrable domination for (39), throughout the reciprocal moment range. -/
theorem integrableOn_laguerreSelbergMultiplier_mul_exp {N : ℕ} (hN : 0 < N) {β ν : ℝ}
    (hβ : 0 < β) {r : ℕ} (hν : (r : ℝ) - 1 < ν) :
    IntegrableOn (fun x : Tuple N => laguerreSelbergMultiplier β ν r x * ∏ i, Real.exp (-x i))
      (positiveBox N) := by
  let p : ℝ := β * ((N : ℝ) - 1)
  have hp : 0 ≤ p := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    unfold p
    positivity
  have hEnv := integrableOn_positiveBox_product (N := N) (gammaEnvelope (ν - (r : ℝ)) (p + r))
    (integrableOn_gammaEnvelope (by linarith) (by positivity))
  apply (hEnv.const_mul ((N : ℝ) ^ r)).mono'
  · exact ((measurable_laguerreSelbergMultiplier N β ν r).mul
      (Finset.measurable_fun_prod _ fun _ _ => by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
  have hV := OV.Ensembles.vandermondePower_le_one_add_abs β hβ.le x
  have hV' : OV.Ensembles.vandermondePower β x ≤ ∏ i, (1 + x i) ^ p := by
    simpa only [p, abs_of_pos (hx _)] using hV
  have hTrace : reciprocalTrace x ^ r ≤ (N : ℝ) ^ r * ∏ i, (1 + (x i)⁻¹) ^ r := by
    rw [Finset.prod_pow, ← mul_pow]
    exact pow_le_pow_left₀ (reciprocalTrace_nonneg hx) (reciprocalTrace_le_product hx) _
  have hM : 0 ≤ laguerreSelbergMultiplier β ν r x := by
    unfold laguerreSelbergMultiplier
    exact mul_nonneg (mul_nonneg (pow_nonneg (reciprocalTrace_nonneg hx) _)
      (OV.Ensembles.vandermondePower_nonneg _ _))
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i).le _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))]
  unfold laguerreSelbergMultiplier
  calc
    _ ≤ ((N : ℝ)^r * ∏ i, (1 + (x i)⁻¹) ^ r) * (∏ i, (1 + x i) ^ p) *
        (∏ i, x i ^ ν) * ∏ i, Real.exp (-x i) := by
      have h1 : 0 ≤ reciprocalTrace x ^ r := pow_nonneg (reciprocalTrace_nonneg hx) _
      have h2 : 0 ≤ OV.Ensembles.vandermondePower β x := OV.Ensembles.vandermondePower_nonneg _ _
      have h3 : 0 ≤ ∏ i, x i ^ ν := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i).le _
      have h4 : 0 ≤ ∏ i, Real.exp (-x i) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have h5 : 0 ≤ (N : ℝ)^r * ∏ i, (1 + (x i)⁻¹) ^ r :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by positivity [inv_pos.mpr (hx i)])
      gcongr
    _ = (N : ℝ)^r * ∏ i, ((1 + (x i)⁻¹) ^ r * (1 + x i) ^ p *
        (x i ^ ν * Real.exp (-x i))) := by simp only [Finset.prod_mul_distrib]; ring
    _ = _ := by simp only [inverseTrace_gammaEnvelope_pointwise (hx _) ν p r]

theorem integrableOn_laguerreWeight_mul_reciprocalTrace_pow {N : ℕ} (hN : 0 < N) {β ν : ℝ}
    (hβ : 0 < β) {r : ℕ} (hν : (r : ℝ) - 1 < ν) :
    IntegrableOn (fun x : Tuple N => reciprocalTrace x ^ r * laguerreWeight β ν x) (positiveBox N) := by
  simpa only [laguerreSelbergMultiplier_mul_exp] using
    integrableOn_laguerreSelbergMultiplier_mul_exp (N := N) hN hβ hν

/-- The unnormalised limiting integral in (40). -/
def laguerreSelbergIntegral (N : ℕ) (β ν : ℝ) (r : ℕ) : ℝ :=
  ∫ x in positiveBox N, laguerreSelbergMultiplier β ν r x * ∏ i, Real.exp (-x i)

private theorem laguerreWeight_nonneg_on_positiveBox {N : ℕ} {β ν : ℝ} {x : Tuple N}
    (hx : x ∈ positiveBox N) : 0 ≤ laguerreWeight β ν x := by
  unfold laguerreWeight
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le)

theorem laguerreGammaMass_pos (N : ℕ) {β ν : ℝ} (hβ : 0 < β) (hν : -1 < ν) :
    0 < laguerreGammaMass N β ν := by
  unfold laguerreGammaMass
  apply Finset.prod_pos
  intro j _
  have hν1 : 0 < ν + 1 := by linarith
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity))

theorem laguerreSelbergIntegral_zero_eq_gammaMass (N : ℕ) {β ν : ℝ} (hβ : 0 < β) (hν : -1 < ν) :
    laguerreSelbergIntegral N β ν 0 = laguerreGammaMass N β ν := by
  have hNrm := laguerreNormalization N β ν hβ hν
  rw [weightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hNrm
  have hmeas : Measurable (laguerreWeight (N := N) β ν) := by
    have hm : Measurable (fun x : Tuple N => laguerreSelbergMultiplier β ν 0 x * ∏ i, Real.exp (-x i)) :=
      (measurable_laguerreSelbergMultiplier N β ν 0).mul
        (Finset.measurable_fun_prod _ fun _ _ => by fun_prop)
    simpa only [laguerreSelbergMultiplier_mul_exp, pow_zero, one_mul] using hm
  have hpos : 0 ≤ᵐ[(volume : Measure (Tuple N)).restrict (positiveBox N)] laguerreWeight β ν :=
    (ae_restrict_mem (measurableSet_positiveBox N)).mono fun _ hx => laguerreWeight_nonneg_on_positiveBox hx
  simp only [laguerreSelbergIntegral, laguerreSelbergMultiplier_mul_exp, pow_zero, one_mul]
  rw [integral_eq_lintegral_of_nonneg_ae hpos hmeas.aestronglyMeasurable, hNrm,
    ENNReal.toReal_ofReal (laguerreGammaMass_pos N hβ hν).le]

theorem integral_reciprocalTrace_pow_laguerreLaw_eq_selbergIntegral (N : ℕ)
    {β ν : ℝ} (hβ : 0 < β) (hν : -1 < ν) (r : ℕ) :
    (∫ x : Tuple N, reciprocalTrace x ^ r ∂laguerreLaw N β ν) =
      laguerreSelbergIntegral N β ν r / laguerreSelbergIntegral N β ν 0 := by
  let raw := weightedLaw (positiveBox N) (laguerreWeight β ν)
  let μ := (volume : Measure (Tuple N)).restrict (positiveBox N)
  have hmeas : Measurable (laguerreWeight (N := N) β ν) := by
    unfold laguerreWeight
    apply Measurable.mul
    · exact Finset.measurable_fun_prod _ fun _ _ => by fun_prop
    · exact Finset.measurable_fun_prod _ fun _ _ => by fun_prop
  have hraw : (∫ x : Tuple N, reciprocalTrace x ^ r ∂raw) = laguerreSelbergIntegral N β ν r := by
    change (∫ x, reciprocalTrace x ^ r ∂μ.withDensity (fun x => ENNReal.ofReal (laguerreWeight β ν x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
    rw [laguerreSelbergMultiplier_mul_exp, ENNReal.toReal_ofReal (laguerreWeight_nonneg_on_positiveBox hx),
      smul_eq_mul, mul_comm]
  change (∫ x, reciprocalTrace x ^ r ∂(raw univ)⁻¹ • raw) = _
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hraw,
    laguerreSelbergIntegral_zero_eq_gammaMass N hβ hν]
  change (weightedLaw (positiveBox N) (laguerreWeight β ν) univ).toReal⁻¹ * _ = _
  rw [laguerreNormalization N β ν hβ hν, ENNReal.toReal_ofReal (laguerreGammaMass_pos N hβ hν).le,
    div_eq_mul_inv, mul_comm]

end
end CircJacMoments
