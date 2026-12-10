module

public import CircJacMoments.LaguerreSelbergIntegrability
public import CircJacMoments.LaguerreFormulaProof
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equations (38)–(40) of Section 5. The Selberg insertion of Forrester
(arXiv:2012.08618v1, Proposition 4.1) is the named input. The normalization
uses the actual Jacobi mass, so its common scale cancels before taking the
limit. The finite Jack factors use `α = 2 / β`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace CircJacMoments

noncomputable section

/-- The Jacobi integration box. The upper endpoint carries zero weight at
the strictly positive cutoff orders in (38). -/
def jacobiUnitBox (N : ℕ) : Set (Tuple N) :=
  {x | ∀ j, x j ∈ Ioc (0 : ℝ) 1}

/-- The labelled unnormalised integral on the left of (38), for integer
Jacobi parameter `m`. Its order-zero value is the normalising integral. -/
def jacobiReciprocalIntegral (N : ℕ) (β ν : ℝ) (m r : ℕ) : ℝ :=
  ∫ x in jacobiUnitBox N, laguerreSelbergMultiplier β ν r x * ∏ j, (1 - x j) ^ m

def jacobiRowGammaShift (N : ℕ) (β ν : ℝ) (j : ℕ) : ℝ :=
  ν + β / 2 * ((N : ℝ) + j - 1) + 2

def jacobiRowGammaRatio (N : ℕ) (β ν : ℝ) (m j k : ℕ) : ℝ :=
  Real.Gamma ((m : ℝ) + jacobiRowGammaShift N β ν j) /
    Real.Gamma ((m : ℝ) + jacobiRowGammaShift N β ν j - (k : ℝ))

/-- The right-hand side of (38), with the Jack evaluation at `1^N`
expanded into boxes using `α = 2 / β`. -/
def jacobiFiniteJackFormula (N : ℕ) (β ν : ℝ) (m r : ℕ) : ℝ :=
  (r.factorial : ℝ) * (2 / β) ^ r * ∑ p : Nat.Partition r,
    let κ := YoungDiagram.ofPartition p
    ((∏ b ∈ κ.cells, ((2 / β) * (b.2 : ℝ) + (N : ℝ) - b.1)) * laguerreJackWeight β ν p) *
      ∏ j ∈ Finset.range (κ.colLen 0), jacobiRowGammaRatio N β ν m j (κ.rowLen j)

/-- The insertion in (38) on the positive integer cutoff sequence. The
denominator is the actual order-zero labelled Selberg integral. -/
def LaguerreSelbergInsertion : Prop :=
  ∀ (N : ℕ) (β ν : ℝ) (m r : ℕ), 0 < N → 0 < β → 0 < m → 0 < r → (r : ℝ) - 1 < ν →
    jacobiReciprocalIntegral N β ν m r / jacobiReciprocalIntegral N β ν m 0 =
      jacobiFiniteJackFormula N β ν m r

private theorem gamma_ratio_eq_prod_nat_shift (a : ℝ) (k : ℕ) (hk : (k : ℝ) < a) :
    Real.Gamma a / Real.Gamma (a - (k : ℝ)) =
      ∏ j ∈ Finset.range k, (a - (j : ℝ) - 1) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.prod_empty] at *
    exact div_self (Real.Gamma_pos_of_pos hk).ne'
  | succ k ih =>
    have hb : 0 < a - ((k + 1 : ℕ) : ℝ) := sub_pos.mpr hk
    have hap : (k : ℝ) < a := by push_cast at hk; linarith
    have ha : a - (k : ℝ) = (a - ((k + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
    have hΓ := Real.Gamma_add_one hb.ne'
    rw [← ha] at hΓ
    rw [Finset.prod_range_succ, ← ih hap, hΓ]
    have he : a - (k : ℝ) - 1 = a - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [he]
    field_simp [(Real.Gamma_pos_of_pos hb).ne', hb.ne']

/-- The natural shift in each row of (39) gives a finite product whose
scaled factors tend to one. -/
theorem tendsto_scaledGammaRatio_natShift (c : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ => Real.Gamma ((m : ℝ) + c) /
      ((m : ℝ) ^ k * Real.Gamma ((m : ℝ) + c - (k : ℝ)))) atTop (𝓝 1) := by
  have h := tendsto_finsetProd (Finset.range k) (fun j _ =>
    (tendsto_const_div_atTop_nhds_zero_nat (c - (j : ℝ) - 1)).const_add (1 : ℝ))
  simp only [add_zero, Finset.prod_const_one] at h
  refine h.congr' ?_
  have hLarge : Tendsto (fun m : ℕ => (m : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop
  filter_upwards [hLarge (eventually_gt_atTop (k : ℝ)), eventually_gt_atTop (0 : ℕ)] with m hm₁ hm₀
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  calc
    _ = ∏ j ∈ Finset.range k, ((m : ℝ) + c - (j : ℝ) - 1) / (m : ℝ) := by
      apply Finset.prod_congr rfl
      intro j _
      field_simp
      ring
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        ← gamma_ratio_eq_prod_nat_shift _ _ hm₁, div_div, mul_comm]

private theorem sum_partition_rowLen {r : ℕ} (p : Nat.Partition r) :
    ∑ j ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0), (YoungDiagram.ofPartition p).rowLen j = r := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe,
    ← YoungDiagram.rowLens, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]

private theorem tendsto_scaledJacobiPartitionRows (N : ℕ) (β ν : ℝ) {r : ℕ} (p : Nat.Partition r) :
    let κ := YoungDiagram.ofPartition p
    Tendsto (fun m : ℕ =>
      (∏ j ∈ Finset.range (κ.colLen 0), jacobiRowGammaRatio N β ν m j (κ.rowLen j)) / (m : ℝ) ^ r)
      atTop (𝓝 1) := by
  let κ := YoungDiagram.ofPartition p
  have h := tendsto_finsetProd (Finset.range (κ.colLen 0)) (fun j _ =>
    tendsto_scaledGammaRatio_natShift (jacobiRowGammaShift N β ν j) (κ.rowLen j))
  simp only [Finset.prod_const_one] at h
  refine h.congr ?_
  intro m
  have he (j : ℕ) :
      Real.Gamma ((m : ℝ) + jacobiRowGammaShift N β ν j) /
        ((m : ℝ) ^ κ.rowLen j * Real.Gamma ((m : ℝ) + jacobiRowGammaShift N β ν j - (κ.rowLen j : ℝ))) =
          jacobiRowGammaRatio N β ν m j (κ.rowLen j) / (m : ℝ) ^ κ.rowLen j := by
    rw [jacobiRowGammaRatio, div_div, mul_comm (Real.Gamma _)]
  simp_rw [he, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    show ∑ j ∈ Finset.range (κ.colLen 0), κ.rowLen j = r from sum_partition_rowLen p]
  rfl

/-- The scaled finite partition sum in (39) tends to the formula (40). -/
theorem tendsto_scaledJacobiFiniteJackFormula (N : ℕ) (β ν : ℝ) (r : ℕ) :
    Tendsto (fun m : ℕ => jacobiFiniteJackFormula N β ν m r / (m : ℝ) ^ r) atTop
      (𝓝 (laguerreFiniteJackFormula N β ν r)) := by
  let W (p : Nat.Partition r) : ℝ :=
    (∏ b ∈ (YoungDiagram.ofPartition p).cells, ((2 / β) * (b.2 : ℝ) + (N : ℝ) - b.1)) *
      laguerreJackWeight β ν p
  have h := (tendsto_finsetSum (Finset.univ : Finset (Nat.Partition r)) fun p _ =>
    (tendsto_scaledJacobiPartitionRows N β ν p).const_mul (W p)).const_mul ((r.factorial : ℝ) * (2 / β) ^ r)
  simp only [mul_one] at h
  refine h.congr ?_
  intro m
  unfold jacobiFiniteJackFormula
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact (mul_div_assoc _ _ _).symm

private def jacobiScaledBox (N : ℕ) (c : ℝ) : Set (Tuple N) :=
  {x | ∀ j, x j ∈ Ioc (0 : ℝ) c}

private theorem measurableSet_jacobiScaledBox (N : ℕ) (c : ℝ) : MeasurableSet (jacobiScaledBox N c) := by
  have he : jacobiScaledBox N c = ⋂ j : Fin N, (fun x : Tuple N => x j) ⁻¹' Ioc (0 : ℝ) c := by
    ext x
    simp [jacobiScaledBox]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Ioc.preimage (measurable_pi_apply j)

private theorem smul_image_jacobiUnitBox (N : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun x : Tuple N => c • x) '' jacobiUnitBox N = jacobiScaledBox N c := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    intro j
    exact ⟨mul_pos hc (hy j).1, mul_le_of_le_one_right hc.le (hy j).2⟩
  · intro hx
    refine ⟨c⁻¹ • x, ?_, ?_⟩
    · intro j
      change c⁻¹ * x j ∈ Ioc (0 : ℝ) 1
      rw [← div_eq_inv_mul]
      exact ⟨div_pos (hx j).1 hc, (div_le_one hc).mpr (hx j).2⟩
    · change c • (c⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

private theorem setIntegral_jacobiScaledBox {N : ℕ} {c : ℝ} (hc : 0 < c) (g : Tuple N → ℝ) :
    (∫ x in jacobiScaledBox N c, g x) = c ^ N * ∫ x in jacobiUnitBox N, g (c • x) := by
  let L : Tuple N →L[ℝ] Tuple N := c • ContinuousLinearMap.id ℝ _
  have hDet : |L.det| = c ^ N := by
    change |(c • (LinearMap.id : Tuple N →ₗ[ℝ] Tuple N)).det| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin,
      abs_of_nonneg (pow_nonneg hc.le _)]
  have hDeriv (x : Tuple N) (_ : x ∈ jacobiUnitBox N) :
      HasFDerivWithinAt (fun x : Tuple N => c • x) L (jacobiUnitBox N) x :=
    L.hasFDerivAt.hasFDerivWithinAt
  have hInjective : Function.Injective (fun x : Tuple N => c • x) := smul_right_injective _ hc.ne'
  have hSet : MeasurableSet (jacobiUnitBox N) := measurableSet_jacobiScaledBox N 1
  rw [← smul_image_jacobiUnitBox N hc,
    integral_image_eq_integral_abs_det_fderiv_smul volume hSet hDeriv hInjective.injOn g]
  simp only [hDet, smul_eq_mul, integral_const_mul]

/-- The left-hand integral of (39) before the common Selberg prefactor. -/
def scaledJacobiIntegral (N : ℕ) (β ν : ℝ) (m r : ℕ) : ℝ :=
  ∫ x in positiveBox N, laguerreSelbergMultiplier β ν r x * ∏ j, scaledJacobiCutoff m (x j)

private theorem scaledJacobiIntegral_eq_setIntegral (N : ℕ) (β ν : ℝ) (m r : ℕ) :
    scaledJacobiIntegral N β ν m r =
      ∫ x in jacobiScaledBox N (m : ℝ), laguerreSelbergMultiplier β ν r x *
        ∏ j, (1 - x j / (m : ℝ)) ^ m := by
  let g (x : Tuple N) := laguerreSelbergMultiplier β ν r x * ∏ j, (1 - x j / (m : ℝ)) ^ m
  have he (x : Tuple N) : laguerreSelbergMultiplier β ν r x * (∏ j, scaledJacobiCutoff m (x j)) =
      (jacobiScaledBox N (m : ℝ)).indicator g x := by
    by_cases hx : x ∈ jacobiScaledBox N (m : ℝ)
    · rw [indicator_of_mem hx]
      unfold scaledJacobiCutoff g
      congr 1
      exact Finset.prod_congr rfl fun j _ => indicator_of_mem (hx j) _
    · rw [indicator_of_notMem hx]
      obtain ⟨j, hj⟩ := not_forall.mp hx
      have hzero : (∏ j, scaledJacobiCutoff m (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)
      rw [hzero, mul_zero]
  unfold scaledJacobiIntegral
  simp_rw [he, integral_indicator (measurableSet_jacobiScaledBox N (m : ℝ))]
  rw [Measure.restrict_restrict_of_subset (show jacobiScaledBox N (m : ℝ) ⊆ positiveBox N from
    fun _ hx j => (hx j).1)]

private theorem reciprocalTrace_smul {N : ℕ} (c : ℝ) (x : Tuple N) :
    reciprocalTrace (c • x) = reciprocalTrace x / c := by
  simp only [reciprocalTrace, Pi.smul_apply, smul_eq_mul, mul_inv, div_eq_inv_mul, Finset.mul_sum]

private theorem jacobi_indexPairs_card (N : ℕ) :
    ((OV.Ensembles.indexPairs N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have h : (OV.Ensembles.indexPairs N).card = N.choose 2 := by
    simpa only [OV.Ensembles.indexPairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
      Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N)))
  rw [h, Nat.cast_choose_two]

private theorem laguerreSelbergMultiplier_smul {N : ℕ} {c : ℝ} (hc : 0 < c) (β ν : ℝ) (r : ℕ)
    (x : Tuple N) (hx : x ∈ positiveBox N) :
    laguerreSelbergMultiplier β ν r (c • x) =
      c ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2 + ν * (N : ℝ)) / c ^ r *
        laguerreSelbergMultiplier β ν r x := by
  have hV : OV.Ensembles.vandermondePower β (c • x) =
      c ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2) * OV.Ensembles.vandermondePower β x := by
    unfold OV.Ensembles.vandermondePower
    simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.rpow_mul_natCast hc.le, jacobi_indexPairs_card]
    congr 1
    ring_nf
  have hBody : (∏ i, (c * x i) ^ ν) = c ^ (ν * (N : ℝ)) * ∏ i, x i ^ ν := by
    simp_rw [Real.mul_rpow hc.le (hx _).le]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_mul_natCast hc.le]
  unfold laguerreSelbergMultiplier
  rw [reciprocalTrace_smul, div_pow, hV]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hBody, Real.rpow_add hc]
  ring

private def jacobiLaguerreScale (N : ℕ) (β ν : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2 + (ν + 1) * (N : ℝ))

private theorem scaledJacobiIntegral_eq_scaled_raw (N : ℕ) (β ν : ℝ) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    scaledJacobiIntegral N β ν m r = jacobiLaguerreScale N β ν m / (m : ℝ) ^ r *
      jacobiReciprocalIntegral N β ν m r := by
  let c : ℝ := m
  have hc : 0 < c := Nat.cast_pos.mpr hm
  rw [scaledJacobiIntegral_eq_setIntegral, setIntegral_jacobiScaledBox hc]
  have hFix (x : Tuple N) (hx : x ∈ jacobiUnitBox N) :
      laguerreSelbergMultiplier β ν r (c • x) * (∏ j, (1 - (c • x) j / c) ^ m) =
        (c ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2 + ν * (N : ℝ)) / c ^ r) *
          (laguerreSelbergMultiplier β ν r x * ∏ j, (1 - x j) ^ m) := by
    have hPos : x ∈ positiveBox N := fun j => (hx j).1
    rw [laguerreSelbergMultiplier_smul hc β ν r x hPos]
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hc.ne', mul_assoc]
  have hScale : c ^ N * c ^ (β * (N : ℝ) * ((N : ℝ) - 1) / 2 + ν * (N : ℝ)) =
      jacobiLaguerreScale N β ν m := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc]
    unfold jacobiLaguerreScale
    change c ^ _ = c ^ _
    congr 1
    ring
  change c ^ N * (∫ x in jacobiUnitBox N, laguerreSelbergMultiplier β ν r (c • x) *
    ∏ j, (1 - (c • x) j / c) ^ m) = _
  have hSet : MeasurableSet (jacobiUnitBox N) := measurableSet_jacobiScaledBox N 1
  rw [setIntegral_congr_fun hSet hFix, integral_const_mul, jacobiReciprocalIntegral]
  rw [← mul_assoc, ← mul_div_assoc, hScale]

private theorem scaledJacobiIntegral_ratio (N : ℕ) (β ν : ℝ) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    scaledJacobiIntegral N β ν m r / scaledJacobiIntegral N β ν m 0 =
      (jacobiReciprocalIntegral N β ν m r / jacobiReciprocalIntegral N β ν m 0) / (m : ℝ) ^ r := by
  have hScale : jacobiLaguerreScale N β ν m ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _).ne'
  rw [scaledJacobiIntegral_eq_scaled_raw N β ν hm r, scaledJacobiIntegral_eq_scaled_raw N β ν hm 0,
    pow_zero, div_one, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_mul_left _ _ hScale, div_div, div_div,
    mul_comm ((m : ℝ) ^ r)]

/-- Analytic convergence of the scaled Selberg integral in (39). -/
theorem tendsto_scaledJacobiIntegral (N : ℕ) (hN : 0 < N) {β ν : ℝ} (hβ : 0 < β)
    {r : ℕ} (hν : (r : ℝ) - 1 < ν) :
    Tendsto (fun m : ℕ => scaledJacobiIntegral N β ν m r) atTop
      (𝓝 (laguerreSelbergIntegral N β ν r)) :=
  tendsto_integral_scaledJacobiCutoff (measurable_laguerreSelbergMultiplier N β ν r)
    (integrableOn_laguerreSelbergMultiplier_mul_exp hN hβ hν)

private theorem laguerreFiniteJackFormula_zero_order (N : ℕ) (β ν : ℝ) :
    laguerreFiniteJackFormula N β ν 0 = 1 := by
  have hc (p : Nat.Partition 0) : (YoungDiagram.ofPartition p).cells = ∅ :=
    Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition p)
  have hl (p : Nat.Partition 0) : (YoungDiagram.ofPartition p).colLen 0 = 0 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, hc]
    simp
  simp [laguerreFiniteJackFormula, laguerreJackWeight, hc, hl]

/-- The checked passage from Selberg insertion (38) to the corrected
ordinary Laguerre evaluation (40). The zeroth-order Jacobi integral
cancels the common scale and tends to the checked Laguerre Gamma mass. -/
theorem laguerreFiniteJackMoments_of_selbergInsertion (hS : LaguerreSelbergInsertion) :
    LaguerreFiniteJackMoments := by
  intro N β ν r hN hβ hν
  have hν₀ : -1 < ν := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hM : laguerreSelbergIntegral N β ν 0 ≠ 0 := by
    rw [laguerreSelbergIntegral_zero_eq_gammaMass N hβ hν₀]
    exact (laguerreGammaMass_pos N hβ hν₀).ne'
  rw [integral_reciprocalTrace_pow_laguerreLaw_eq_selbergIntegral N hβ hν₀ r]
  by_cases hr : r = 0
  · subst r
    rw [div_self hM, laguerreFiniteJackFormula_zero_order]
  have h₀ : (0 : ℝ) - 1 < ν := by simpa using hν₀
  have hLeft := (tendsto_scaledJacobiIntegral N hN hβ hν).div
    (tendsto_scaledJacobiIntegral (r := 0) N hN hβ (by simpa using h₀)) hM
  have hRight := tendsto_scaledJacobiFiniteJackFormula N β ν r
  have he : (fun m : ℕ => scaledJacobiIntegral N β ν m r / scaledJacobiIntegral N β ν m 0) =ᶠ[atTop]
      (fun m : ℕ => jacobiFiniteJackFormula N β ν m r / (m : ℝ) ^ r) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    rw [scaledJacobiIntegral_ratio N β ν hm r, hS N β ν m r hN hβ hm (Nat.pos_of_ne_zero hr) hν]
  exact tendsto_nhds_unique (hLeft.congr' he) hRight

/-- Proposition 5.1 from the explicit Selberg insertion in (38). -/
theorem proposition5_1_of_selbergInsertion (hS : LaguerreSelbergInsertion) : Proposition5_1 :=
  proposition5_1_of_finiteJackMoments (laguerreFiniteJackMoments_of_selbergInsertion hS)

end
end CircJacMoments
