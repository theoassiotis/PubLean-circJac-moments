module

public import CircJacMoments.DiagonalMixedMoment
public import CircJacMoments.HuaPickrellIntegrability
public import CircJacMoments.HuaPickrellTraceLimit
import CircJacMoments.Polarization
import OrbitalBeta.Foundations.CoherentDiagonalExchangeability
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Ring

/-! The finite-rank reduction of Proposition 3.9. The first `k` diagonal
increments telescope to the trace in rank `k`. Exchangeability gives the same
law for every `k`-element subset. Applying polarization and counting subsets
gives the alternating sum in (16), with the rank-zero term included. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CircJacMoments

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations OrbitalBetaRandomEntire

private theorem diagonal_eq_nativeTrace_sub (a : OV.InterlacingArray) (n : ℕ) :
    diagonal (forgetArray a) n = (a.row (n + 1)).sum - (a.row n).sum := by
  cases n with
  | zero => simp [diagonal, forgetArray, ofTuple, rowSum, OV.Tuple.sum]
  | succ _ => rfl

private theorem sum_nativeDiagonal_eq_rowSum (a : OV.InterlacingArray) (k : ℕ) :
    (∑ j : Fin k, diagonal (forgetArray a) j.val) = (a.row k).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp [OV.Tuple.sum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, diagonal_eq_nativeTrace_sub]
    ring

/-- Choose a prefix permutation taking the first `k` indices to `S`.
This finite argument is adapted from `JointMoments/ExchangeableSubsetMoments.lean`. -/
private theorem exists_perm_map_castLE {m k : ℕ} (hk : k ≤ m)
    (S : Finset (Fin m)) (hS : S.card = k) :
    ∃ σ : Equiv.Perm (Fin m), (Finset.univ.map (Fin.castLEEmb hk)).map σ.toEmbedding = S := by
  classical
  let T := Finset.univ.map (Fin.castLEEmb hk)
  have hT : T.card = k := by simp [T]
  let e : T ≃ S := (Finset.equivFinOfCardEq hT).trans (Finset.equivFinOfCardEq hS).symm
  refine ⟨e.extendSubtype, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Equiv.extendSubtype_mem e j hj
  · intro hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    exact Finset.mem_map.mpr ⟨j, j.property,
      (Equiv.extendSubtype_apply_of_mem e j j.property).trans (congrArg Subtype.val hj)⟩

/-- The exchangeability step in (14) and the trace identification in (13).
A subset of diagonal coordinates has the same sum law as the row trace at
its cardinality. -/
theorem map_nativeDiagonal_subsetSum_eq_rowSum (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) {m : ℕ}
    (S : Finset (Fin m)) :
    Measure.map (fun a => ∑ i ∈ S, diagonal (forgetArray a) i.val)
      (M : Measure OV.InterlacingArray) =
      Measure.map (fun a => (a.row S.card).sum) (M : Measure OV.InterlacingArray) := by
  classical
  cases m with
  | zero =>
    have hS : S = ∅ := Subsingleton.elim _ _
    simp [hS, OV.Tuple.sum]
  | succ m =>
    have hle : S.card ≤ m + 1 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    obtain ⟨σ, hσ⟩ := exists_perm_map_castLE hle S rfl
    let d : OV.InterlacingArray → Fin (m+1) → ℝ := fun a i => diagonal (forgetArray a) i.val
    let f : (Fin (m+1) → ℝ) → ℝ := fun x => ∑ j : Fin S.card, x (Fin.castLE hle j)
    let perm : (Fin (m+1) → ℝ) → Fin (m+1) → ℝ := fun x => x ∘ σ
    have hd : Measurable d := Measurable.of_eval fun i =>
      (measurable_diagonal i.val).comp measurable_forgetArray
    have hf : Measurable f := by unfold f; fun_prop
    have hp : Measurable perm := by unfold perm; fun_prop
    have hPrefix : Measure.map d (M : Measure OV.InterlacingArray) =
        finiteOrbitalJointDiagonalLaw t m (lawRowMarginals (forgetLaw M) m : Measure (Row (m+1))) := by
      rw [finiteOrbitalJointDiagonalLaw_rowMarginal_eq t _ (coherent_forgetLaw t M hM),
        map_initialCoordinates_diagonalLaw, forgetLaw_coe,
        Measure.map_map (Measurable.of_eval fun i : Fin (m+1) => measurable_diagonal i.val)
          measurable_forgetArray]
      rfl
    have hExchange : Measure.map perm (Measure.map d (M : Measure OV.InterlacingArray)) =
        Measure.map d (M : Measure OV.InterlacingArray) := by
      rw [hPrefix]
      exact finiteOrbitalJointDiagonalLaw_map_perm t m (lawRowMarginals (forgetLaw M) m) σ
    have he : (fun a : OV.InterlacingArray => ∑ i ∈ S, diagonal (forgetArray a) i.val) = f ∘ perm ∘ d := by
      funext a
      simp only [Function.comp_apply, f, perm, d]
      conv_lhs => rw [← hσ, Finset.sum_map, Finset.sum_map]
      rfl
    have hTrace : f ∘ d = fun a : OV.InterlacingArray => (a.row S.card).sum := by
      funext a
      exact sum_nativeDiagonal_eq_rowSum a S.card
    rw [he, ← Measure.map_map hf (hp.comp hd), ← Measure.map_map hp hd, hExchange,
      Measure.map_map hf hd, hTrace]

private theorem sum_powerset_by_card (r : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, f S.card) =
      ∑ k ∈ Finset.range (r+1), (r.choose k : ℝ) * f k := by
  classical
  let U : Finset (Fin r) := Finset.univ
  have hCard (k : ℕ) : (U.powerset.filter fun S => S.card = k) = U.powersetCard k := by
    ext S
    simp
  have hMaps : ∀ S ∈ U.powerset, S.card ∈ Finset.range (r+1) := by
    intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
  change (∑ S ∈ U.powerset, f S.card) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hMaps f]
  apply Finset.sum_congr rfl
  intro k _
  rw [hCard k, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  simp [U]

/-- Proposition 3.9, equations (13)–(14), on the native array space. It applies also to
the inverse-Laguerre coherent arrays, with all finite moments taken in the
native, unscaled row convention. -/
theorem native_gamma1_pow_eq_rowSum_moments (t : PositiveTheta)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) (r : ℕ)
    (hFirst : Integrable (fun a => |(a.row 1).sum| ^ r) (M : Measure OV.InterlacingArray)) :
    Integrable (fun a => (nativeArrayBoundary a).gamma1 ^ r) (M : Measure OV.InterlacingArray) ∧
    (∫ a, (nativeArrayBoundary a).gamma1 ^ r ∂(M : Measure OV.InterlacingArray)) =
      (1 / (r.factorial : ℝ)) * ∑ k ∈ Finset.range (r+1),
        (-1 : ℝ) ^ (r-k) * (r.choose k : ℝ) *
          ∫ a, (a.row k).sum ^ r ∂(M : Measure OV.InterlacingArray) := by
  by_cases hr : r = 0
  · subst r
    simp
  obtain ⟨_, hGamma, hProduct⟩ := native_gamma1_pow_eq_diagonal_prod t M hM r
    (Nat.pos_of_ne_zero hr) hFirst
  let f (S : Finset (Fin r)) (a : OV.InterlacingArray) :=
    (∑ i ∈ S, diagonal (forgetArray a) i.val) ^ r
  let g (k : ℕ) := ∫ a, (a.row k).sum ^ r ∂(M : Measure OV.InterlacingArray)
  have hPow : Measurable (fun x : ℝ => x ^ r) := measurable_id.pow_const r
  have hRow (k : ℕ) : Measurable (fun a : OV.InterlacingArray => (a.row k).sum) :=
    measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row k)
  have hSubset (S : Finset (Fin r)) : Measurable (fun a : OV.InterlacingArray =>
      ∑ i ∈ S, diagonal (forgetArray a) i.val) :=
    Finset.measurable_fun_sum S fun i _ => (measurable_diagonal i.val).comp measurable_forgetArray
  have hAbsPow : Measurable (fun x : ℝ => |x| ^ r) := continuous_abs.measurable.pow_const r
  have hFirstLaw := (integrable_map_measure hAbsPow.aestronglyMeasurable (hRow 1).aemeasurable).2 hFirst
  have hn : (r : ENNReal) ≠ 0 := by exact_mod_cast hr
  have hCoordinate (i : ℕ) :
      MemLp (fun a => diagonal (forgetArray a) i) (r : ENNReal) (M : Measure OV.InterlacingArray) := by
    let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
    have hMap := map_nativeDiagonal_subsetSum_eq_rowSum t M hM {j}
    simp only [Finset.sum_singleton, j] at hMap
    change Measure.map (fun a => diagonal (forgetArray a) i) (M : Measure OV.InterlacingArray) =
      Measure.map (fun a => (a.row 1).sum) (M : Measure OV.InterlacingArray) at hMap
    have hm := (measurable_diagonal i).comp measurable_forgetArray
    have h := hFirstLaw
    rw [← hMap] at h
    have hNative : Integrable (fun a => |diagonal (forgetArray a) i| ^ r)
        (M : Measure OV.InterlacingArray) := h.comp_aemeasurable hm.aemeasurable
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable hn (ENNReal.natCast_ne_top r)).1
    simpa only [Function.comp_apply, ENNReal.toReal_natCast, Real.norm_eq_abs, Real.rpow_natCast]
      using hNative
  have hInt (S : Finset (Fin r)) : Integrable (f S) (M : Measure OV.InterlacingArray) := by
    have hLp := memLp_finsetSum S fun i _ => hCoordinate i.val
    apply (integrable_norm_iff ((hSubset S).pow_const r).aestronglyMeasurable).1
    simpa only [norm_pow] using hLp.integrable_norm_pow hr
  have hClass (S : Finset (Fin r)) : (∫ a, f S a ∂(M : Measure OV.InterlacingArray)) = g S.card := by
    have h := congrArg (fun μ : Measure ℝ => ∫ x, x ^ r ∂μ)
      (map_nativeDiagonal_subsetSum_eq_rowSum t M hM S)
    simpa only [f, g, integral_map (hSubset S).aemeasurable hPow.aestronglyMeasurable,
      integral_map (hRow S.card).aemeasurable hPow.aestronglyMeasurable] using h
  have hPol : (r.factorial : ℝ) * (∫ a, (nativeArrayBoundary a).gamma1 ^ r
      ∂(M : Measure OV.InterlacingArray)) =
      ∑ k ∈ Finset.range (r+1), (-1 : ℝ) ^ (r-k) * (r.choose k : ℝ) * g k := calc
    _ = ∫ a, (r.factorial : ℝ) * ∏ i : Fin r, diagonal (forgetArray a) i.val
        ∂(M : Measure OV.InterlacingArray) := by rw [hProduct, integral_const_mul]
    _ = ∫ a, ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : ℝ) ^ (r - S.card) * f S a
        ∂(M : Measure OV.InterlacingArray) :=
      integral_congr_ae (ae_of_all _ fun a => polarization_finite_tuple
        (fun i => diagonal (forgetArray a) i.val))
    _ = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : ℝ) ^ (r - S.card) * g S.card := by
      rw [integral_finsetSum _ (fun S _ => (hInt S).const_mul _)]
      exact Finset.sum_congr rfl fun S _ => by rw [integral_const_mul, hClass S]
    _ = _ := by
      rw [sum_powerset_by_card r (fun k => (-1 : ℝ) ^ (r-k) * g k)]
      exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨hGamma, ?_⟩
  change _ = _ * ∑ k ∈ Finset.range (r+1), (-1 : ℝ) ^ (r-k) * (r.choose k : ℝ) * g k
  rw [← hPol]
  field_simp [show (r.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero r]

/-- Proposition 3.9's finite-rank trace formula for natural powers. All finite
trace powers have the same admissible range as the rank-one moment. -/
theorem integral_huaPickrellLimit_pow_eq_finiteTraceMoments (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) (μ : ProbabilityMeasure ℝ)
    (hμ : IsHuaPickrellLimit β τ.value μ) (r : ℕ) (hrτ : (r : ℝ) < 2 * τ.value.re + 1) :
    Integrable (fun x : ℝ => x ^ r) (μ : Measure ℝ) ∧
    (∫ x, x ^ r ∂(μ : Measure ℝ)) =
      (1 / (r.factorial : ℝ)) * ∑ k ∈ Finset.range (r+1),
        (-1 : ℝ) ^ (r-k) * (r.choose k : ℝ) *
          ∫ x, trace x ^ r ∂huaPickrellLaw k β τ.value := by
  let M := nativeHuaPickrellArrayLaw β hβ τ
  have hPow : Measurable (fun x : ℝ => x ^ r) := measurable_id.pow_const r
  have hRow (k : ℕ) : Measurable (fun a : OV.InterlacingArray => (a.row k).sum) :=
    measurable_nativeRowSum.comp (OV.InterlacingArray.measurable_row k)
  have hFirst : Integrable (fun a => |(a.row 1).sum| ^ r) (M : Measure OV.InterlacingArray) := by
    have hAbs := integrable_absPower_trace_huaPickrellLaw (N := 1) (by decide) hβ.le τ.admissible
      (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg r)) hrτ
    have hFinite : Integrable (fun x : Tuple 1 => |trace x| ^ r) (huaPickrellLaw 1 β τ.value) :=
      by simpa only [absPower, Real.rpow_natCast] using hAbs
    have hMeas : Measurable (fun x : ℝ => |x| ^ r) := continuous_abs.measurable.pow_const r
    have hMap := (integrable_map_measure hMeas.aestronglyMeasurable measurable_trace.aemeasurable).2 hFinite
    rw [← map_nativeHuaPickrell_rowSum 1 β hβ τ] at hMap
    exact hMap.comp_aemeasurable (hRow 1).aemeasurable
  have hTr (k : ℕ) :
      (∫ a, (a.row k).sum ^ r ∂(M : Measure OV.InterlacingArray)) =
        ∫ x, trace x ^ r ∂huaPickrellLaw k β τ.value := by
    have h := congrArg (fun ρ : Measure ℝ => ∫ x, x ^ r ∂ρ)
      (map_nativeHuaPickrell_rowSum k β hβ τ)
    simpa only [M, integral_map (hRow k).aemeasurable hPow.aestronglyMeasurable,
      integral_map measurable_trace.aemeasurable hPow.aestronglyMeasurable] using h
  obtain ⟨hInt, hEq⟩ := native_gamma1_pow_eq_rowSum_moments (ensembleTheta β hβ) M
    (nativeHuaPickrellArrayLaw_coherent β hβ τ) r hFirst
  have hBoundary : Measurable (fun a : OV.InterlacingArray => (nativeArrayBoundary a).gamma1) :=
    OV.Parameters.continuous_gamma1.measurable.comp measurable_nativeArrayBoundary
  have hUniq := isTraceLimitLaw_unique hμ (isHuaPickrellLimit_huaPickrellTraceLimitLaw β hβ τ)
  rw [hUniq]
  change Integrable (fun x : ℝ => x ^ r) (Measure.map _ (M : Measure OV.InterlacingArray)) ∧
    (∫ x, x ^ r ∂Measure.map _ (M : Measure OV.InterlacingArray)) = _
  refine ⟨(integrable_map_measure hPow.aestronglyMeasurable hBoundary.aemeasurable).2 hInt, ?_⟩
  rw [integral_map hBoundary.aemeasurable hPow.aestronglyMeasurable, hEq]
  simp_rw [hTr]

/-- Proposition 3.12, equation (16), in terms of the finite absolute moments used in the
statement of the paper. At `h = 0` only the rank-zero term survives. -/
theorem integral_huaPickrellLimit_evenPow_eq_finiteMoments (β : ℝ) (hβ : 0 < β)
    (τ : OV.Ensembles.HPParameter) (μ : ProbabilityMeasure ℝ)
    (hμ : IsHuaPickrellLimit β τ.value μ) (h : ℕ) (hhτ : (h : ℝ) - 1 / 2 < τ.value.re) :
    Integrable (fun x : ℝ => x ^ (2*h)) (μ : Measure ℝ) ∧
    (∫ x, x ^ (2*h) ∂(μ : Measure ℝ)) =
      (1 / ((2*h).factorial : ℝ)) * ∑ k ∈ Finset.range (2*h+1),
        (-1 : ℝ) ^ (2*h-k) * ((2*h).choose k : ℝ) *
          huaPickrellMoment k β τ.value (2 * (h : ℝ)) := by
  have hτ : ((2*h : ℕ) : ℝ) < 2 * τ.value.re + 1 := by
    push_cast
    linarith
  have hAbs (x : ℝ) : absPower (2 * (h : ℝ)) x = x ^ (2*h) := by
    have hEven : Even (2*h) := ⟨h, two_mul h⟩
    unfold absPower
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast, hEven.pow_abs]
  simpa only [huaPickrellMoment, hAbs] using
    integral_huaPickrellLimit_pow_eq_finiteTraceMoments β hβ τ μ hμ (2*h) hτ

end CircJacMoments
