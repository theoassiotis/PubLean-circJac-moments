module

public import CircJacMoments.LaguerreInsertionOfKadell
import CBetaE.BetaKernelIntegral
import CBetaE.GammaRatios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The base case of Kadell's evaluated Jack integral.
The monic Jack at rank one is a monomial, and the remaining integral is
Euler's beta integral, as in Warnaar's proof of Theorem 3. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

private theorem monicJackReal_rankOne {θ : ℝ} (hθ : 0 < θ) (top : CBetaE.Signature 1)
    (x : Tuple 1) : monicJackReal θ hθ top x = x 0 ^ top.val 0 := by
  have he : top = CBetaE.constantSignature 1 (top.val 0) := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    rfl
  conv_lhs => rw [monicJackReal, he, CBetaE.jackEvaluation_constantSignature hθ]
  simp [← Complex.ofReal_pow]

private theorem jacobiJackWeight_rankOne (θ ν : ℝ) (m : ℕ) (x : Tuple 1) :
    jacobiJackWeight θ ν m x = (x 0) ^ ν * (1 - x 0) ^ m := by
  have hp : OV.Ensembles.indexPairs 1 = ∅ := by
    ext ⟨i, j⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [OV.Ensembles.indexPairs]
  simp [jacobiJackWeight, OV.Ensembles.vandermondePower, hp]

private theorem integral_jacobiUnitBox_rankOne (f : ℝ → ℝ) :
    (∫ x : Tuple 1 in jacobiUnitBox 1, f (x 0)) =
      ∫ y in Ioc (0 : ℝ) 1, f y := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : e ⁻¹' Ioc (0 : ℝ) 1 = jacobiUnitBox 1 := by
    ext x
    change x 0 ∈ Ioc (0 : ℝ) 1 ↔ ∀ i : Fin 1, x i ∈ Ioc (0 : ℝ) 1
    simp
  have h := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding f (Ioc (0 : ℝ) 1)
  change (∫ x in e ⁻¹' Ioc (0 : ℝ) 1, f (e x)) = _ at h
  rw [he] at h
  exact h

private theorem integral_real_beta_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioc (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hmeas : Measurable (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) := by fun_prop
  have hpos : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ x ^ (a - 1) * (1 - x) ^ (b - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
      mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  rw [integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hpos hmeas.aestronglyMeasurable,
    CBetaE.lintegral_beta_kernel ha hb,
    ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (Real.Gamma_pos_of_pos ha).le (Real.Gamma_pos_of_pos hb).le)
      (Real.Gamma_pos_of_pos (add_pos ha hb)).le)]

private theorem rising_eq_gamma_div {a : ℝ} (ha : 0 < a) (k : ℕ) :
    rising a k = Real.Gamma (a + k) / Real.Gamma a := by
  rw [show rising a k = CBetaE.rising a k by rw [rising, CBetaE.rising_eq_prod]]
  exact CBetaE.rising_eq_gamma_ratio ha k

private theorem jackMonicPrincipalProduct_rankOne (κ : YoungDiagram)
    (hκ : κ.colLen 0 ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    jackMonicPrincipalProduct 1 θ κ = 1 := by
  unfold jackMonicPrincipalProduct
  rw [jackPrincipalHookProduct_eq_pairGamma κ hκ hθ]
  simp

private theorem selbergGammaProduct_rankOne {θ ν μ : ℝ} (hθ : 0 < θ) :
    selbergGammaProduct 1 θ ν μ =
      Real.Gamma (ν + 1) * Real.Gamma (μ + 1) / Real.Gamma (ν + μ + 2) := by
  have hΓ : Real.Gamma (1 + θ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp only [selbergGammaProduct, Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero,
    zero_mul, add_zero, zero_add, one_mul, Nat.sub_self]
  rw [← mul_assoc, mul_div_mul_right _ _ hΓ]

/-- The rank-one case of `KadellJackIntegral`, including the empty
partition. Euler's integral gives the same identity also at `m = 0`. -/
theorem kadellJackIntegral_rankOne (θ ν : ℝ) (m : ℕ) (hθ : 0 < θ)
    (hν : -1 < ν) (κ : YoungDiagram) (hκ : κ.colLen 0 ≤ 1) :
    (∫ x in jacobiUnitBox 1, jacobiJackWeight θ ν m x *
      monicJackReal θ hθ (jackDiagramSignature 1 κ) x) =
      selbergGammaProduct 1 θ ν (m : ℝ) * jackMonicPrincipalProduct 1 θ κ *
        (generalizedRising (1 / θ) (ν + ((1 - 1 : ℕ) : ℝ) * θ + 1) κ /
          generalizedRising (1 / θ) (ν + (m : ℝ) + 2 * ((1 - 1 : ℕ) : ℝ) * θ + 2) κ) := by
  let k := κ.rowLen 0
  have hfirst : (∫ x in jacobiUnitBox 1, jacobiJackWeight θ ν m x *
      monicJackReal θ hθ (jackDiagramSignature 1 κ) x) =
      ∫ y in Ioc (0 : ℝ) 1, y ^ (ν + (k : ℝ)) * (1 - y) ^ m := by
    rw [← integral_jacobiUnitBox_rankOne]
    apply setIntegral_congr_fun (measurableSet_jacobiUnitBox 1)
    intro x hx
    have hp : 0 < x 0 := (hx 0).1
    change jacobiJackWeight θ ν m x * monicJackReal θ hθ (jackDiagramSignature 1 κ) x =
      x 0 ^ (ν + (k : ℝ)) * (1 - x 0) ^ m
    rw [jacobiJackWeight_rankOne, monicJackReal_rankOne]
    change x 0 ^ ν * (1 - x 0) ^ m * x 0 ^ k = x 0 ^ (ν + (k : ℝ)) * (1 - x 0) ^ m
    rw [mul_right_comm, ← Real.rpow_natCast (x 0) k, ← Real.rpow_add hp]
  rw [hfirst, selbergGammaProduct_rankOne hθ, jackMonicPrincipalProduct_rankOne κ hκ hθ,
    mul_one, generalizedRising_eq_finiteRows κ hκ, generalizedRising_eq_finiteRows κ hκ]
  simp only [finiteRowsGeneralizedRising, Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero,
    zero_div, sub_zero, Nat.sub_self, zero_mul, mul_zero, add_zero]
  change (∫ y in Ioc (0 : ℝ) 1, y ^ (ν + (k : ℝ)) * (1 - y) ^ m) =
    (Real.Gamma (ν + 1) * Real.Gamma ((m : ℝ) + 1) / Real.Gamma (ν + m + 2)) *
      (rising (ν + 1) k / rising (ν + m + 2) k)
  have ha : 0 < ν + 1 := by linarith only [hν]
  have hb : 0 < (m : ℝ) + 1 := by positivity
  have hbase : 0 < ν + m + 2 := by linarith only [ha, hb]
  have hbeta := integral_real_beta_kernel (a := ν + (k : ℝ) + 1)
    (by linarith only [ha, Nat.cast_nonneg (α := ℝ) k]) hb
  simp only [add_sub_cancel_right, Real.rpow_natCast] at hbeta
  rw [hbeta, rising_eq_gamma_div ha, rising_eq_gamma_div hbase]
  rw [show ν + (k : ℝ) + 1 = ν + 1 + (k : ℝ) by ring,
    show ν + 1 + (k : ℝ) + ((m : ℝ) + 1) = ν + m + 2 + (k : ℝ) by ring]
  have hΓ {x : ℝ} (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  field_simp [hΓ ha, hΓ hbase, hΓ (show 0 < ν + m + 2 + (k : ℝ) by positivity)]

end
end CircJacMoments
