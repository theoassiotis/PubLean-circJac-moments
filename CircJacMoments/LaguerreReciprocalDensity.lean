module

public import CircJacMoments.LaguerreObservable
public import CircJacMoments.LaguerreConvergence
public import CircJacMoments.OrderedTrace
public import OV.EnsembleDensities
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite density substitution in Section 5. The inverse ensemble
uses `2/x` and the physical reciprocal trace is half the inverse-array trace. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace CircJacMoments

noncomputable section

def laguerreReciprocal {N : ℕ} (x : Tuple N) : Tuple N := fun i => 2 / x i

def laguerreReciprocalJacobian {N : ℕ} (x : Tuple N) : ℝ := ∏ i, 2 / x i ^ (2 : ℕ)

def inverseLaguerreLabelledWeight {N : ℕ} (β ν : ℝ) (x : Tuple N) : ℝ :=
  (∏ p ∈ pairs N, |x p.1 - x p.2| ^ β) *
    ∏ i, x i ^ (-ν - β * ((N : ℝ) - 1) - 2) * Real.exp (-2 / x i)

theorem trace_laguerreReciprocal {N : ℕ} (x : Tuple N) :
    trace (laguerreReciprocal x) = 2 * reciprocalTrace x := by
  simp only [trace, laguerreReciprocal, reciprocalTrace, div_eq_mul_inv, Finset.mul_sum]

theorem inverseLaguerreLabelledWeight_eq_native {N : ℕ} (β ν : ℝ) (x : OV.Tuple N)
    (hx : x.x ∈ positiveBox N) :
    inverseLaguerreLabelledWeight β ν x.x = OV.Ensembles.ilWeight β ν x := by
  rw [OV.Ensembles.ilWeight, ite_eq_left (show ∀ i, 0 < x.x i from hx)]
  unfold inverseLaguerreLabelledWeight OV.Ensembles.vandermondePower
  exact mul_comm _ _

private theorem reciprocal_pair_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (β : ℝ) :
    |2 / x - 2 / y| ^ β = (2 : ℝ) ^ β * |x-y| ^ β * (x ^ (-β) * y ^ (-β)) := by
  have he : 2 / x - 2 / y = -(2 * (x-y) / (x*y)) := by
    field_simp [hx.ne', hy.ne']
    ring
  rw [he, abs_neg, abs_div, abs_of_pos (mul_pos hx hy), abs_mul, abs_of_pos two_pos,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow two_pos.le (abs_nonneg _),
    Real.mul_rpow hx.le hy.le, div_eq_mul_inv, mul_inv,
    ← Real.rpow_neg hx.le, ← Real.rpow_neg hy.le]

private theorem reciprocal_pairs_card (N : ℕ) : ((pairs N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have h : (pairs N).card = N.choose 2 := by
    simpa only [pairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
      Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N)))
  rw [h, Nat.cast_choose_two]

private theorem reciprocal_pairWeights {N : ℕ} (β : ℝ) (x : Tuple N) (hx : x ∈ positiveBox N) :
    (∏ p ∈ pairs N, |2 / x p.1 - 2 / x p.2| ^ β) =
      (2 : ℝ) ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2) *
        (∏ p ∈ pairs N, |x p.1 - x p.2| ^ β) * ∏ i, x i ^ (-β * ((N : ℝ) - 1)) := by
  simp_rw [reciprocal_pair_rpow (hx _) (hx _)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (s := pairs N), Finset.prod_const,
    ← Real.rpow_mul_natCast two_pos.le, reciprocal_pairs_card,
    prod_pairs_mul (fun i : Fin N => x i ^ (-β))]
  have he : β * ((N : ℝ) * ((N : ℝ) - 1) / 2) = β * (N : ℝ) * ((N : ℝ) - 1) / 2 := by ring
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hN : 1 ≤ N := by have hi := i.isLt; omega
  rw [← Real.rpow_mul_natCast (hx i).le, Nat.cast_sub hN, Nat.cast_one]

private theorem reciprocal_oneBody {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    (2 / x) ^ ν * Real.exp (-(2 / x)) * (2 / x ^ (2 : ℕ)) =
      (2 : ℝ) ^ (ν + 1) * (x ^ (-ν - 2) * Real.exp (-2 / x)) := by
  have hj : 2 / x ^ (2 : ℕ) = (2 : ℝ) ^ (1 : ℝ) * x ^ (-(2 : ℝ)) := by
    rw [Real.rpow_one, Real.rpow_neg hx.le, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      Real.rpow_natCast, div_eq_mul_inv]
  rw [hj, Real.div_rpow two_pos.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le,
    Real.rpow_add two_pos ν 1, sub_eq_add_neg (-ν), Real.rpow_add hx, neg_div]
  ring

/-- The labelled Laguerre weight at `2/x` times the absolute reciprocal
Jacobian is the inverse-Laguerre weight times the exact scalar factor. -/
theorem laguerreWeight_reciprocal {N : ℕ} (β ν : ℝ) (x : Tuple N) (hx : x ∈ positiveBox N) :
    laguerreWeight β ν (laguerreReciprocal x) * laguerreReciprocalJacobian x =
      (2 : ℝ) ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2 + (ν + 1) * (N : ℝ)) *
        inverseLaguerreLabelledWeight β ν x := by
  let pair (i : Fin N) := x i ^ (-β * ((N : ℝ) - 1))
  let body (i : Fin N) := (2 / x i) ^ ν * Real.exp (-(2 / x i))
  let jac (i : Fin N) := 2 / x i ^ (2 : ℕ)
  let newBody (i : Fin N) := x i ^ (-ν - β * ((N : ℝ) - 1) - 2) * Real.exp (-2 / x i)
  have hbody : (∏ i, pair i) * ((∏ i, body i) * ∏ i, jac i) =
      (2 : ℝ) ^ ((ν + 1) * (N : ℝ)) * ∏ i, newBody i := by
    calc
      _ = ∏ i, pair i * (body i * jac i) := by simp only [Finset.prod_mul_distrib]
      _ = ∏ i, (2 : ℝ) ^ (ν + 1) * newBody i := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp [pair, body, jac, newBody]
        rw [reciprocal_oneBody (hx i)]
        have he : -ν - β * ((N : ℝ) - 1) - 2 = (-β * ((N : ℝ) - 1)) + (-ν - 2) := by ring
        rw [he, Real.rpow_add (hx i)]
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_mul_natCast two_pos.le]
  let vandermonde := ∏ p ∈ pairs N, |x p.1 - x p.2| ^ β
  unfold laguerreWeight laguerreReciprocal
  rw [reciprocal_pairWeights β x hx]
  change (2 : ℝ) ^ (β * N * ((N : ℝ) - 1) / 2) * vandermonde * (∏ i, pair i) *
      (∏ i, body i) * (∏ i, jac i) =
    (2 : ℝ) ^ (β * N * ((N : ℝ) - 1) / 2 + (ν + 1) * N) * (vandermonde * ∏ i, newBody i)
  calc
    _ = (2 : ℝ) ^ (β * N * ((N : ℝ) - 1) / 2) * vandermonde *
        ((∏ i, pair i) * ((∏ i, body i) * ∏ i, jac i)) := by ring
    _ = _ := by
      rw [hbody, Real.rpow_add two_pos]
      ring

theorem measurable_laguerreReciprocal (N : ℕ) : Measurable (@laguerreReciprocal N) := by
  unfold laguerreReciprocal
  fun_prop

theorem laguerreReciprocal_involutive (N : ℕ) : Function.Involutive (@laguerreReciprocal N) := by
  intro x
  funext i
  change 2 / (2 / x i) = x i
  by_cases hx : x i = 0
  · simp [hx]
  · field_simp

theorem laguerreReciprocal_mem_positiveBox {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N) :
    laguerreReciprocal x ∈ positiveBox N :=
  fun i => div_pos two_pos (hx i)

private theorem image_laguerreReciprocal (N : ℕ) :
    laguerreReciprocal '' positiveBox N = positiveBox N := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact laguerreReciprocal_mem_positiveBox hy
  · intro hx
    exact ⟨laguerreReciprocal x, laguerreReciprocal_mem_positiveBox hx,
      laguerreReciprocal_involutive N x⟩

private def laguerreReciprocalFDeriv {N : ℕ} (x : Tuple N) : Tuple N →L[ℝ] Tuple N :=
  ContinuousLinearMap.pi fun j => (-(2 / x j ^ (2 : ℕ))) • ContinuousLinearMap.proj j

private theorem hasFDerivAt_laguerreReciprocal {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N) :
    HasFDerivAt laguerreReciprocal (laguerreReciprocalFDeriv x) x := by
  apply hasFDerivAt_pi.mpr
  intro j
  have h : HasDerivAt (fun t : ℝ => 2 / t) (-(2 / x j ^ (2 : ℕ))) (x j) := by
    simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv (hx j).ne').const_mul (2 : ℝ)
  exact h.comp_hasFDerivAt x (ContinuousLinearMap.proj j : Tuple N →L[ℝ] ℝ).hasFDerivAt

private theorem abs_det_laguerreReciprocalFDeriv {N : ℕ} (x : Tuple N) (hx : x ∈ positiveBox N) :
    |(laguerreReciprocalFDeriv x).det| = laguerreReciprocalJacobian x := by
  have hm : LinearMap.toMatrix' (laguerreReciprocalFDeriv x).toLinearMap =
      Matrix.diagonal (fun j => (-(2 / x j ^ (2 : ℕ)) : ℝ)) := by
    ext i j
    simp [LinearMap.toMatrix', laguerreReciprocalFDeriv, Matrix.diagonal_apply, Pi.single_apply]
  change |(laguerreReciprocalFDeriv x).toLinearMap.det| = laguerreReciprocalJacobian x
  rw [← LinearMap.det_toMatrix', hm, Matrix.det_diagonal, Finset.abs_prod]
  unfold laguerreReciprocalJacobian
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [abs_neg, abs_of_pos (div_pos two_pos (pow_pos (hx j) _))]

theorem laguerreReciprocalJacobian_pos {N : ℕ} {x : Tuple N} (hx : x ∈ positiveBox N) :
    0 < laguerreReciprocalJacobian x :=
  Finset.prod_pos (fun j _ => div_pos two_pos (pow_pos (hx j) _))

theorem lintegral_laguerreReciprocal {N : ℕ} (g : Tuple N → ℝ≥0∞) :
    (∫⁻ y in positiveBox N, g y) =
      ∫⁻ x in positiveBox N, ENNReal.ofReal (laguerreReciprocalJacobian x) * g (laguerreReciprocal x) := by
  have hs := measurableSet_positiveBox N
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    hs (fun _ hx => (hasFDerivAt_laguerreReciprocal hx).hasFDerivWithinAt)
    (laguerreReciprocal_involutive N).injective.injOn g
  rw [image_laguerreReciprocal] at h
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [abs_det_laguerreReciprocalFDeriv x hx]

def laguerreReciprocalDensityFactor (N : ℕ) (β ν : ℝ) : ℝ :=
  (2 : ℝ) ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2 + (ν + 1) * (N : ℝ))

theorem laguerreReciprocalDensityFactor_pos (N : ℕ) (β ν : ℝ) :
    0 < laguerreReciprocalDensityFactor N β ν :=
  Real.rpow_pos_of_pos two_pos _

/-- The reciprocal substitution transports the raw labelled density. -/
theorem map_rawLaguerreLaw_reciprocal (N : ℕ) (β ν : ℝ) :
    Measure.map laguerreReciprocal (weightedLaw (positiveBox N) (laguerreWeight β ν)) =
      ENNReal.ofReal (laguerreReciprocalDensityFactor N β ν) •
        weightedLaw (positiveBox N) (inverseLaguerreLabelledWeight β ν) := by
  ext s hs
  have hpre := hs.preimage (measurable_laguerreReciprocal N)
  simp only [Measure.map_apply (measurable_laguerreReciprocal N) hs, weightedLaw,
    withDensity_apply _ hpre, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
  rw [← lintegral_indicator hpre, lintegral_laguerreReciprocal, ← lintegral_indicator hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem, mem_preimage, laguerreReciprocal_involutive N x, hxs]
    rw [← ENNReal.ofReal_mul (laguerreReciprocalJacobian_pos hx).le,
      ← ENNReal.ofReal_mul (laguerreReciprocalDensityFactor_pos N β ν).le,
      mul_comm (laguerreReciprocalJacobian x), laguerreWeight_reciprocal β ν x hx]
    rfl
  · simp [hxs, laguerreReciprocal_involutive N x]

theorem map_laguerreLaw_reciprocal (N : ℕ) (β ν : ℝ) :
    Measure.map laguerreReciprocal (laguerreLaw N β ν) =
      normalize (weightedLaw (positiveBox N) (inverseLaguerreLabelledWeight β ν)) := by
  unfold laguerreLaw
  rw [map_normalize (measurable_laguerreReciprocal N), map_rawLaguerreLaw_reciprocal,
    normalize_smul _ _ (ENNReal.ofReal_pos.mpr (laguerreReciprocalDensityFactor_pos N β ν)).ne'
      ENNReal.ofReal_ne_top]

def supportedInverseLaguerreWeight {N : ℕ} (β ν : ℝ) (x : Tuple N) : ℝ :=
  (positiveBox N).indicator (inverseLaguerreLabelledWeight β ν) x

theorem measurable_supportedInverseLaguerreWeight {N : ℕ} (β ν : ℝ) :
    Measurable (supportedInverseLaguerreWeight (N := N) β ν) := by
  apply Measurable.indicator _ (measurableSet_positiveBox N)
  unfold inverseLaguerreLabelledWeight
  exact (Finset.measurable_fun_prod _ fun _ _ => by fun_prop).mul
    (Finset.measurable_fun_prod _ fun _ _ => by fun_prop)

theorem weightedLaw_supportedInverseLaguerreWeight (N : ℕ) (β ν : ℝ) :
    weightedLaw univ (supportedInverseLaguerreWeight (N := N) β ν) =
      weightedLaw (positiveBox N) (inverseLaguerreLabelledWeight β ν) := by
  unfold weightedLaw
  rw [Measure.restrict_univ, ← withDensity_indicator (measurableSet_positiveBox N)]
  congr 1
  funext x
  by_cases hx : x ∈ positiveBox N <;> simp [supportedInverseLaguerreWeight, hx]

theorem supportedInverseLaguerreWeight_comp_perm {N : ℕ} (β ν : ℝ)
    (σ : Equiv.Perm (Fin N)) (x : Tuple N) :
    supportedInverseLaguerreWeight β ν (x ∘ σ) = supportedInverseLaguerreWeight β ν x := by
  have hs : x ∘ σ ∈ positiveBox N ↔ x ∈ positiveBox N := by
    constructor
    · intro h i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
    · intro h i
      exact h (σ i)
  by_cases hx : x ∈ positiveBox N
  · simp only [supportedInverseLaguerreWeight, indicator_of_mem hx, indicator_of_mem (hs.mpr hx)]
    have hV := (sq_eq_sq_iff_abs_eq_abs _ _).mp
      (CauchyMoments.eigenvalueVandermonde_sq_comp_perm x σ)
    unfold inverseLaguerreLabelledWeight
    simp only [vandermondePower_eq_cauchyVandermonde, hV]
    congr 1
    exact Equiv.prod_comp σ (fun y => x y ^ (-ν - β * ((N : ℝ) - 1) - 2) * Real.exp (-2 / x y))
  · simp [supportedInverseLaguerreWeight, hx, mt hs.mp hx]

theorem supportedInverseLaguerreWeight_zero_of_not_injective {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (ν : ℝ) (x : Tuple N) (hx : ¬Function.Injective x) : supportedInverseLaguerreWeight β ν x = 0 := by
  by_cases hpos : x ∈ positiveBox N
  · simp [supportedInverseLaguerreWeight, hpos, inverseLaguerreLabelledWeight, vandermondePower_eq_cauchyVandermonde,
      CauchyMoments.eigenvalueVandermonde_eq_zero_of_not_injective x hx, Real.zero_rpow hβ.ne']
  · simp [supportedInverseLaguerreWeight, hpos]

theorem map_nativeInverseLaguerreChamber (N : ℕ) (β ν : ℝ) :
    Measure.map OV.Tuple.x (OV.Ensembles.ilUnnormalized β ν N) =
      weightedLaw (descendingChamber N) (supportedInverseLaguerreWeight β ν) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf OV.Tuple.measurable_x]
  unfold OV.Ensembles.ilUnnormalized weightedLaw
  have hw := (measurable_supportedInverseLaguerreWeight (N := N) β ν).ennreal_ofReal
  change (∫⁻ a, (f ∘ OV.Tuple.x) a ∂(OV.Ensembles.chamberVolume N).withDensity
    (fun x => ENNReal.ofReal (OV.Ensembles.ilWeight β ν x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
      (OV.Ensembles.measurable_ilWeight β ν N).ennreal_ofReal (hf.comp OV.Tuple.measurable_x),
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  have he (a : OV.Tuple N) : OV.Ensembles.ilWeight β ν a = supportedInverseLaguerreWeight β ν a.x := by
    by_cases h : a.x ∈ positiveBox N
    · rw [supportedInverseLaguerreWeight, indicator_of_mem h, inverseLaguerreLabelledWeight_eq_native β ν a h]
    · rw [OV.Ensembles.ilWeight_eq_zero_of_not_pos β ν a h, supportedInverseLaguerreWeight, indicator_of_notMem h]
  simp_rw [he]
  change (∫⁻ a, ((fun x : Tuple N => ENNReal.ofReal (supportedInverseLaguerreWeight β ν x)) * f) a.x
    ∂OV.Ensembles.chamberVolume N) = _
  rw [← lintegral_map (hw.mul hf) OV.Tuple.measurable_x, OV.Ensembles.chamberVolume_map_x]
  rfl

theorem inverseLaguerreLabelledMass_eq_factorial_mul_native (N : ℕ) {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    weightedLaw (positiveBox N) (inverseLaguerreLabelledWeight β ν) univ =
      (N.factorial : ℝ≥0∞) * OV.Ensembles.ilUnnormalized β ν N univ := by
  have h := congrArg (fun μ : Measure (Tuple N) => μ univ) (map_nativeInverseLaguerreChamber N β ν)
  rw [Measure.map_apply OV.Tuple.measurable_x MeasurableSet.univ, preimage_univ] at h
  rw [h, ← weightedLaw_supportedInverseLaguerreWeight N β ν]
  simp only [weightedLaw, Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ]
  exact lintegral_symmetric_eq_factorial_mul_descendingChamber
    (fun x : Tuple N => ENNReal.ofReal (supportedInverseLaguerreWeight β ν x))
    (fun e x => by rw [supportedInverseLaguerreWeight_comp_perm β ν e x])
    (fun x hx => by rw [supportedInverseLaguerreWeight_zero_of_not_injective hβ ν x hx, ENNReal.ofReal_zero])

/-- The native inverse row sum has twice the reciprocal trace law of the
ordinary Laguerre row. -/
theorem laguerreReciprocalTraceTransport : LaguerreReciprocalTraceTransport := by
  intro N β hβ ν
  let f : Tuple N → ℝ := fun x => trace x / 2
  have hf : Measurable f := measurable_trace.div_const _
  have he : f ∘ laguerreReciprocal = reciprocalTrace := by
    funext x
    change trace (laguerreReciprocal x) / 2 = reciprocalTrace x
    rw [trace_laguerreReciprocal]
    ring
  rw [← he, ← Measure.map_map hf (measurable_laguerreReciprocal N), map_laguerreLaw_reciprocal,
    ← weightedLaw_supportedInverseLaguerreWeight N β ν.value,
    map_normalize_weightedLaw_eq_descendingChamber f hf _
      (fun e x => by simp only [f, trace_comp_perm e x])
      (supportedInverseLaguerreWeight_comp_perm β ν.value)
      (supportedInverseLaguerreWeight_zero_of_not_injective hβ ν.value),
    ← map_nativeInverseLaguerreChamber, ← map_normalize OV.Tuple.measurable_x,
    Measure.map_map hf OV.Tuple.measurable_x]
  change Measure.map (fun a : OV.Tuple N => a.sum / 2) (normalize (OV.Ensembles.ilUnnormalized β ν.value N)) = _
  unfold normalize
  rw [← OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_rowMeasure β hβ ν N,
    OV.Orbital.rowLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_nativeRowSum.div_const _) (OV.InterlacingArray.measurable_row N)]
  rfl

/-- The labelled reciprocal trace has the weak limit in Proposition 5.1. -/
theorem laguerreTraceLimitLaw_isLaguerreLimit (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) :
    IsLaguerreLimit β ν.value (laguerreTraceLimitLaw β hβ ν) :=
  isLaguerreLimit_laguerreTraceLimitLaw laguerreReciprocalTraceTransport β hβ ν

/-- The real-moment convergence clause of Proposition 5.1. -/
theorem tendsto_laguerreMoment_div_rpow (β : ℝ) (hβ : 0 < β)
    (ν : OV.Ensembles.ILParameter) (hν : 0 < ν.value)
    {r : ℝ} (hr : 0 ≤ r) (hrt : r < ν.value + 1) :
    Integrable (fun x : ℝ => x ^ r) (laguerreTraceLimitLaw β hβ ν : Measure ℝ) ∧
      Tendsto (fun N : ℕ => laguerreMoment N β ν.value r / (N : ℝ) ^ r)
        atTop (𝓝 (∫ x : ℝ, x ^ r ∂(laguerreTraceLimitLaw β hβ ν : Measure ℝ))) :=
  laguerreTraceLimitLaw_moments_tendsto laguerreReciprocalTraceTransport β hβ ν hν hr hrt

end

end CircJacMoments
