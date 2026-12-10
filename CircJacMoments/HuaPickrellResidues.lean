module

public import OV.HuaInterlacingIntegral
import OV.MixedGammaIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! The positive-residue beta integral in the adjacent Hua–Pickrell mass. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CircJacMoments

noncomputable section

open OV.Orbital

private def positiveOrthant (N : ℕ) : Set (Fin N → ℝ) :=
  {r | ∀ i, 0 < r i}

private theorem measurableSet_positiveOrthant (N : ℕ) : MeasurableSet (positiveOrthant N) := by
  simpa only [positiveOrthant, ofPred_forall] using
    MeasurableSet.iInter (fun i : Fin N => measurableSet_lt measurable_const (measurable_pi_apply i))

private def gammaKernel (a s x : ℝ) : ℝ :=
  x ^ (a - 1) * Real.exp (-(s * x))

private theorem gammaKernel_eq_gammaPDFReal {a s x : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hx : 0 < x) : gammaKernel a s x = Real.Gamma a / s ^ a * gammaPDFReal a s x := by
  have hΓ := (Real.Gamma_pos_of_pos ha).ne'
  have hr := (Real.rpow_pos_of_pos hs a).ne'
  simp only [gammaKernel, gammaPDFReal, ite_eq_left hx.le]
  field_simp

private theorem lintegral_gammaKernel {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gammaKernel a s x) =
      ENNReal.ofReal (Real.Gamma a / s ^ a) := by
  have hc : 0 ≤ Real.Gamma a / s ^ a := (div_pos (Real.Gamma_pos_of_pos ha)
    (Real.rpow_pos_of_pos hs a)).le
  have hmass : gammaMeasure a s (Ioi 0) = 1 := by
    have := isProbabilityMeasure_gammaMeasure ha hs
    exact (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp (gammaMeasure_ae_pos_rate a s)
  rw [gammaMeasure, withDensity_apply _ measurableSet_Ioi] at hmass
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.Gamma a / s ^ a) * gammaPDF a s x := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [gammaKernel_eq_gammaPDFReal ha hs hx, ENNReal.ofReal_mul hc, gammaPDF]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]

private theorem lintegral_prod_gammaKernel (N : ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫⁻ r in positiveOrthant N, ENNReal.ofReal (∏ i : Fin N, gammaKernel a s (r i)) =
      ENNReal.ofReal ((Real.Gamma a / s ^ a) ^ N) := by
  let μ (_ : Fin N) := gammaMeasure a s
  have : IsProbabilityMeasure (gammaMeasure a s) := isProbabilityMeasure_gammaMeasure ha hs
  have hmass : gammaMeasure a s (Ioi 0) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp (gammaMeasure_ae_pos_rate a s)
  have hm : Measure.pi μ (positiveOrthant N) = 1 := by
    have hset : positiveOrthant N = Set.univ.pi (fun _ : Fin N => Ioi (0 : ℝ)) := by
      ext r
      simp [positiveOrthant, Set.mem_pi]
    rw [hset, Measure.pi_pi]
    simp [μ, hmass]
  have hd : Measure.pi μ = (volume : Measure (Fin N → ℝ)).withDensity
      (fun r => ENNReal.ofReal (∏ i : Fin N, gammaPDFReal a s (r i))) :=
    OV.finiteProduct_withDensity (fun _ : Fin N => gammaPDFReal a s)
      (fun _ => integrable_gammaPDFReal_rate _ _ ha hs)
      (fun _ => gammaPDFReal_nonneg ha hs)
  rw [hd, withDensity_apply _ (measurableSet_positiveOrthant N)] at hm
  have hc : 0 ≤ Real.Gamma a / s ^ a := (div_pos (Real.Gamma_pos_of_pos ha)
    (Real.rpow_pos_of_pos hs a)).le
  calc
    _ = ∫⁻ r in positiveOrthant N, ENNReal.ofReal ((Real.Gamma a / s ^ a) ^ N) *
          ENNReal.ofReal (∏ i : Fin N, gammaPDFReal a s (r i)) := by
      refine setLIntegral_congr_fun (measurableSet_positiveOrthant N) fun r hr => ?_
      have hr' : ∀ i : Fin N, 0 < r i := hr
      simp_rw [gammaKernel_eq_gammaPDFReal ha hs (hr' _), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul (pow_nonneg hc _)]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm, mul_one]

private def residueScale {N : ℕ} (r : Fin N → ℝ) : ℝ := 1 + ∑ i, r i

private def residuePower {N : ℕ} (θ : ℝ) (r : Fin N → ℝ) : ℝ := ∏ i, (r i) ^ (θ - 1)

private theorem residueScale_pos {N : ℕ} {r : Fin N → ℝ} (hr : r ∈ positiveOrthant N) :
    0 < residueScale r :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hr i).le)

private theorem gammaKernel_product_factor {N : ℕ} (a θ t : ℝ) (r : Fin N → ℝ) :
    gammaKernel a 1 t * (∏ i : Fin N, gammaKernel θ t (r i)) =
      residuePower θ r * gammaKernel a (residueScale r) t := by
  simp only [gammaKernel, residuePower, residueScale, one_mul, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have he : -t + -(t * ∑ i, r i) = -((1 + ∑ i, r i) * t) := by ring
  rw [← he, Real.exp_add]
  ring

private theorem gammaKernel_mul_rate_pow (N : ℕ) {a θ t : ℝ} (ht : 0 < t) :
    gammaKernel a 1 t * (Real.Gamma θ / t ^ θ) ^ N =
      Real.Gamma θ ^ N * gammaKernel (a - (N : ℝ) * θ) 1 t := by
  have he : (t ^ θ) ^ N = t ^ ((N : ℝ) * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm θ]
  rw [div_pow, he, div_eq_mul_inv, ← Real.rpow_neg ht.le]
  simp only [gammaKernel, one_mul]
  rw [show a - (N : ℝ) * θ - 1 = (a - 1) + -((N : ℝ) * θ) by ring, Real.rpow_add ht]
  ring

/-- The multivariate beta integral on the positive residual coordinates.
The proof introduces one Gamma variable and exchanges the nonnegative integrals. -/
private theorem lintegral_positive_residues (N : ℕ) (a θ : ℝ) (hθ : 0 < θ)
    (hshape : 0 < a - (N : ℝ) * θ) :
    ∫⁻ r in positiveOrthant N, ENNReal.ofReal (residueScale r ^ (-a) * residuePower θ r) =
      ENNReal.ofReal (Real.Gamma θ ^ N * Real.Gamma (a - (N : ℝ) * θ) / Real.Gamma a) := by
  have ha : 0 < a := by linarith [mul_nonneg (Nat.cast_nonneg N) hθ.le]
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hΓθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ
  let f (t : ℝ) (r : Fin N → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (gammaKernel a 1 t * ∏ i : Fin N, gammaKernel θ t (r i))
  have hf : Measurable (Function.uncurry f) := by
    unfold f gammaKernel Function.uncurry
    fun_prop
  rw [ENNReal.ofReal_div_of_pos hΓ, ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hΓ).ne'
    ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ r in positiveOrthant N, ∫⁻ t in Ioi (0 : ℝ), f t r := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun (measurableSet_positiveOrthant N) fun r hr => ?_
      have hA := residueScale_pos hr
      have hrp : 0 ≤ residuePower θ r := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hr _).le _
      have he : ∀ t, f t r = ENNReal.ofReal (residuePower θ r) *
          ENNReal.ofReal (gammaKernel a (residueScale r) t) := by
        intro t
        simp only [f, gammaKernel_product_factor, ENNReal.ofReal_mul hrp]
      simp_rw [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gammaKernel ha hA,
        ← ENNReal.ofReal_mul hΓ.le, ← ENNReal.ofReal_mul hrp, Real.rpow_neg hA.le]
      congr 1
      ring
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in positiveOrthant N, f t r :=
      (lintegral_lintegral_swap hf.aemeasurable).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.Gamma θ ^ N) *
        ENNReal.ofReal (gammaKernel (a - (N : ℝ) * θ) 1 t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : 0 < t := ht
      have htG : 0 ≤ gammaKernel a 1 t := by unfold gammaKernel; positivity
      simp only [f, ENNReal.ofReal_mul htG]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_gammaKernel N hθ ht',
        ← ENNReal.ofReal_mul htG, gammaKernel_mul_rate_pow N ht',
        ENNReal.ofReal_mul (pow_nonneg hΓθ.le _)]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gammaKernel hshape one_pos]
      simp only [Real.one_rpow, div_one, ENNReal.ofReal_mul (pow_nonneg hΓθ.le _)]

private theorem lintegral_div_pos {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t, f (t / a)) = ENNReal.ofReal a * ∫⁻ t, f t := by
  simp only [div_eq_mul_inv]
  rw [← lintegral_map hf (measurable_mul_const a⁻¹), Real.map_volume_mul_right (inv_ne_zero ha.ne'),
    inv_inv, abs_of_pos ha, lintegral_smul_measure]
  rfl

private theorem lintegral_hua_slice {N : ℕ} (p b θ : ℝ) {r : Fin N → ℝ}
    (hr : r ∈ positiveOrthant N) :
    (∫⁻ t : ℝ, ENNReal.ofReal (((residueScale r) ^ 2 + t ^ 2) ^ (-p) *
      residuePower θ r * Real.exp (2 * b * Real.arctan (t / residueScale r)))) =
    ENNReal.ofReal (residueScale r ^ (-(2 * p - 1)) * residuePower θ r) *
      ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) ^ (-p) * Real.exp (2 * b * Real.arctan t)) := by
  let A := residueScale r
  have hA : 0 < A := residueScale_pos hr
  let w (t : ℝ) := ENNReal.ofReal ((1 + t ^ 2) ^ (-p) * Real.exp (2 * b * Real.arctan t))
  have hprod : 0 ≤ residuePower θ r := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hr _).le _
  have hc : 0 ≤ A ^ (-2 * p) * residuePower θ r := mul_nonneg (Real.rpow_nonneg hA.le _) hprod
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (A ^ (-2 * p) * residuePower θ r) * w (t / A) := by
      refine lintegral_congr fun t => ?_
      have he : A ^ 2 + t ^ 2 = A ^ 2 * (1 + (t / A) ^ 2) := by
        field_simp [hA.ne']
      have hpow : (A ^ 2 + t ^ 2) ^ (-p) = A ^ (-2 * p) * (1 + (t / A) ^ 2) ^ (-p) := by
        rw [he, Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast_mul hA.le]
        norm_num only [Nat.cast_ofNat]
        rw [show (2 : ℝ) * -p = -2 * p by ring]
      change ENNReal.ofReal ((A ^ 2 + t ^ 2) ^ (-p) * residuePower θ r * _) = _
      simp only [w, ← ENNReal.ofReal_mul hc, hpow]
      congr 1
      ring
    _ = _ := by
      have hw : Measurable w := by unfold w; fun_prop
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_div_pos hw hA,
        ← mul_assoc, ← ENNReal.ofReal_mul hc]
      congr 2
      change A ^ (-2 * p) * residuePower θ r * A = A ^ (-(2 * p - 1)) * residuePower θ r
      rw [show -(2 * p - 1) = -2 * p + 1 by ring, Real.rpow_add hA, Real.rpow_one]
      ring

/-- Separating the unrestricted residue in the adjacent Hua integral leaves
one real-line Hua–Pickrell integral and a multivariate beta factor. -/
theorem huaIntegralConstant_eq_scalar_mul (N : ℕ) (p b θ : ℝ) (hθ : 0 < θ)
    (hshape : 0 < 2 * p - 1 - (N : ℝ) * θ) :
    huaIntegralConstant N p b θ =
      ENNReal.ofReal (Real.Gamma θ ^ N * Real.Gamma (2 * p - 1 - (N : ℝ) * θ) /
        Real.Gamma (2 * p - 1)) *
      ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) ^ (-p) * Real.exp (2 * b * Real.arctan t)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  let g (z : ℝ × (Fin N → ℝ)) : ℝ≥0∞ :=
    ENNReal.ofReal ((residueScale z.2 ^ 2 + z.1 ^ 2) ^ (-p) * residuePower θ z.2 *
      Real.exp (2 * b * Real.arctan (z.1 / residueScale z.2)))
  have hg : Measurable g := by unfold g residueScale residuePower; fun_prop
  have he : MeasurePreserving e (volume : Measure (Fin (N + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin N → ℝ))) :=
    volume_preserving_piFinSuccAbove _ _
  have hs : e ⁻¹' (Set.univ ×ˢ positiveOrthant N) = HuaDomain N := by
    ext r
    change (True ∧ ∀ i : Fin N, 0 < r ((Fin.last N).succAbove i)) ↔ _
    simp only [true_and, Fin.succAbove_last]
    rfl
  have hx (r : Fin (N + 1) → ℝ) : g (e r) = ENNReal.ofReal (huaRootWeight p b θ r) := by
    let rs (i : Fin N) := r ((Fin.last N).succAbove i)
    change ENNReal.ofReal ((residueScale rs ^ 2 + r (Fin.last N) ^ 2) ^ (-p) *
      residuePower θ rs * Real.exp (2 * b * Real.arctan (r (Fin.last N) / residueScale rs))) = _
    simp only [rs, Fin.succAbove_last, residueScale, residuePower, huaRootWeight, huaScale, huaTrace]
  calc
    _ = ∫⁻ r in e ⁻¹' (Set.univ ×ˢ positiveOrthant N), g (e r) := by
      simp only [hs, hx, huaIntegralConstant]
    _ = ∫⁻ z in Set.univ ×ˢ positiveOrthant N, g z ∂volume.prod volume :=
      he.setLIntegral_comp_preimage (MeasurableSet.univ.prod (measurableSet_positiveOrthant N)) hg
    _ = ∫⁻ r in positiveOrthant N, ∫⁻ t : ℝ, g (t, r) := by
      rw [setLIntegral_prod_symm _ hg.aemeasurable]
      simp only [Measure.restrict_univ]
    _ = ∫⁻ r in positiveOrthant N,
        ENNReal.ofReal (residueScale r ^ (-(2 * p - 1)) * residuePower θ r) *
          ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) ^ (-p) * Real.exp (2 * b * Real.arctan t)) := by
      exact setLIntegral_congr_fun (measurableSet_positiveOrthant N) fun r hr => lintegral_hua_slice p b θ hr
    _ = _ := by
      have hm : Measurable (fun r : Fin N → ℝ => ENNReal.ofReal
          (residueScale r ^ (-(2 * p - 1)) * residuePower θ r)) := by
        unfold residueScale residuePower
        fun_prop
      rw [lintegral_mul_const _ hm, lintegral_positive_residues N (2 * p - 1) θ hθ hshape]

theorem huaIntegralConstant_eq_gamma_of_lintegral_scalar (N : ℕ) (p b θ : ℝ)
    (hθ : 0 < θ) (hshape : 0 < 2 * p - 1 - (N : ℝ) * θ)
    (hscalar : (∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) ^ (-p) * Real.exp (2 * b * Real.arctan t))) =
      ENNReal.ofReal (Real.pi * (2 : ℝ) ^ (2 - 2 * p) * Real.Gamma (2 * p - 1) /
        ‖Complex.Gamma ((p : ℂ) + (b : ℂ) * Complex.I)‖ ^ (2 : ℕ))) :
    huaIntegralConstant N p b θ =
      ENNReal.ofReal (Real.pi * (2 : ℝ) ^ (2 - 2 * p) * Real.Gamma θ ^ N *
        Real.Gamma (2 * p - 1 - (N : ℝ) * θ) /
          ‖Complex.Gamma ((p : ℂ) + (b : ℂ) * Complex.I)‖ ^ (2 : ℕ)) := by
  have ha : 0 < 2 * p - 1 := by linarith [mul_nonneg (Nat.cast_nonneg N) hθ.le]
  have hΓ := Real.Gamma_pos_of_pos ha
  have hc : 0 ≤ Real.Gamma θ ^ N * Real.Gamma (2 * p - 1 - (N : ℝ) * θ) /
      Real.Gamma (2 * p - 1) := by
    exact div_nonneg (mul_nonneg (pow_nonneg (Real.Gamma_pos_of_pos hθ).le _)
      (Real.Gamma_pos_of_pos hshape).le) hΓ.le
  rw [huaIntegralConstant_eq_scalar_mul N p b θ hθ hshape, hscalar, ← ENNReal.ofReal_mul hc]
  congr 1
  field_simp [hΓ.ne']

end

end CircJacMoments
