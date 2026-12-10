module

public import CircJacMoments.LaguerreJackPositive
public import CircJacMoments.JackPowerSumExpansion
public import CircJacMoments.JackJacobiIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite reciprocal Laguerre moment from the positive Jack expectation.
The complementary shape cancels against the tilted Laguerre mass before
inserting the C-normalized power sum. -/

@[expose] public section

open CBetaE Finset MeasureTheory MvPolynomial Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

/-- The reciprocal Gamma factors in (40), indexed by all padded rows. -/
def laguerreJackReciprocalGamma {N : ℕ} (θ ν : ℝ) (top : Signature N) : ℝ :=
  ∏ j : Fin N,
    Real.Gamma (ν + 1 + θ * (j.val : ℝ) - top.val j) /
      Real.Gamma (ν + 1 + θ * (j.val : ℝ))

private theorem laguerreGammaMass_eq_prod_fin (N : ℕ) (θ ν : ℝ) :
    laguerreGammaMass N (2 * θ) ν =
      ∏ i : Fin N, Real.Gamma (ν + 1 + θ * (i.val : ℝ)) *
        Real.Gamma (1 + θ * ((i.val : ℝ) + 1)) / Real.Gamma (1 + θ) := by
  unfold laguerreGammaMass
  rw [show 2 * θ / 2 = θ by ring]
  exact (Fin.prod_univ_eq_prod_range (fun j : ℕ =>
    Real.Gamma (ν + 1 + θ * (j : ℝ)) * Real.Gamma (1 + θ * ((j : ℝ) + 1)) / Real.Gamma (1 + θ)) N).symm

/-- The positive Jack Gamma ratios of the complementary shape, multiplied
by the tilted Laguerre mass ratio, give the reciprocal factors. -/
theorem laguerreGammaMass_mul_complementGamma {N q : ℕ} {θ ν : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν - (q : ℝ)) (top : Signature N) (hq : ∀ i, top.val i ≤ q) :
    (laguerreGammaMass N (2 * θ) (ν - q) / laguerreGammaMass N (2 * θ) ν) *
      laguerreJackGamma θ (ν - q) (top.complement q) =
      laguerreJackReciprocalGamma θ ν top := by
  have hrev :
      laguerreJackGamma θ (ν - q) (top.complement q) =
        ∏ j : Fin N, Real.Gamma (ν + 1 + θ * (j.val : ℝ) - top.val j) /
          Real.Gamma (ν - q + 1 + θ * (j.val : ℝ)) := by
    unfold laguerreJackGamma
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply]
    have hi : N - 1 - i.val = i.rev.val := by rw [Fin.val_rev]; omega
    change Real.Gamma (ν - q + 1 + θ * ((N - 1 - i.val : ℕ) : ℝ) + (q - top.val i.rev : ℕ)) /
      Real.Gamma (ν - q + 1 + θ * ((N - 1 - i.val : ℕ) : ℝ)) = _
    rw [hi, Nat.cast_sub (hq i.rev)]
    congr 2
    ring
  rw [hrev, laguerreGammaMass_eq_prod_fin, laguerreGammaMass_eq_prod_fin]
  simp only [laguerreJackReciprocalGamma, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hν₀ : -1 < ν := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hνShift : 0 < ν - q + 1 + θ * (i.val : ℝ) :=
    add_pos_of_pos_of_nonneg (by linarith only [hν]) (by positivity)
  have hνPlain : 0 < ν + 1 + θ * (i.val : ℝ) :=
    add_pos_of_pos_of_nonneg (by linarith only [hν₀]) (by positivity)
  have hG {x : ℝ} (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  field_simp [hG hνShift, hG hνPlain,
    hG (show 0 < 1 + θ * ((i.val : ℝ) + 1) by positivity), hG (show 0 < 1 + θ by positivity)]

private theorem laguerreWeight_measurable {N : ℕ} (β ν : ℝ) :
    Measurable (laguerreWeight (N := N) β ν) := by
  unfold laguerreWeight
  fun_prop

private theorem laguerreWeight_nonneg_of_mem {N : ℕ} (β ν : ℝ) {x : Tuple N}
    (hx : x ∈ positiveBox N) : 0 ≤ laguerreWeight β ν x := by
  unfold laguerreWeight
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le)

private theorem integral_laguerreLaw_eq_div_weighted {N : ℕ} {β ν : ℝ}
    (hβ : 0 < β) (hν : -1 < ν) (f : Tuple N → ℝ) :
    (∫ x, f x ∂laguerreLaw N β ν) =
      (∫ x in positiveBox N, laguerreWeight β ν x * f x) / laguerreGammaMass N β ν := by
  let raw := weightedLaw (positiveBox N) (laguerreWeight β ν)
  let μ := (volume : Measure (Tuple N)).restrict (positiveBox N)
  have hRaw : (∫ x, f x ∂raw) = ∫ x in positiveBox N, laguerreWeight β ν x * f x := by
    change (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (laguerreWeight β ν x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (laguerreWeight_measurable β ν).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
    rw [ENNReal.toReal_ofReal (laguerreWeight_nonneg_of_mem β ν hx), smul_eq_mul]
  have hmass : raw univ = ENNReal.ofReal (laguerreGammaMass N β ν) :=
    laguerreNormalization N β ν hβ hν
  change (∫ x, f x ∂(raw univ)⁻¹ • raw) = _
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hmass,
    ENNReal.toReal_ofReal (laguerreGammaMass_pos N hβ hν).le, hRaw, div_eq_mul_inv, mul_comm]

private theorem integrable_laguerreLaw_iff_weighted {N : ℕ} {β ν : ℝ}
    (hβ : 0 < β) (hν : -1 < ν) (f : Tuple N → ℝ) :
    Integrable f (laguerreLaw N β ν) ↔
      IntegrableOn (fun x => laguerreWeight β ν x * f x) (positiveBox N) := by
  let raw := weightedLaw (positiveBox N) (laguerreWeight β ν)
  let μ := (volume : Measure (Tuple N)).restrict (positiveBox N)
  have hmass : raw univ = ENNReal.ofReal (laguerreGammaMass N β ν) :=
    laguerreNormalization N β ν hβ hν
  have hmass_pos : raw univ ≠ 0 := hmass ▸
    ENNReal.ofReal_ne_zero_iff.mpr (laguerreGammaMass_pos N hβ hν)
  have hmass_fin : raw univ ≠ ⊤ := hmass ▸ ENNReal.ofReal_ne_top
  change Integrable f ((raw univ)⁻¹ • raw) ↔ _
  rw [integrable_smul_measure (ENNReal.inv_ne_zero.mpr hmass_fin) (ENNReal.inv_ne_top.mpr hmass_pos)]
  change Integrable f (μ.withDensity (fun x => ENNReal.ofReal (laguerreWeight β ν x))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul' (laguerreWeight_measurable β ν).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
  rw [ENNReal.toReal_ofReal (laguerreWeight_nonneg_of_mem β ν hx), smul_eq_mul]

private theorem laguerreWeight_eval_normalizedJack_inv_eq_complement
    {N q : ℕ} {θ ν : ℝ} (hθ : 0 < θ) (top : Signature N)
    (hq : ∀ i, top.val i ≤ q) {x : Tuple N} (hx : x ∈ positiveBox N) :
    laguerreWeight (2 * θ) ν x *
      MvPolynomial.eval (fun i => (x i)⁻¹) (normalizedJackPolynomial θ hθ top) =
      laguerreWeight (2 * θ) (ν - (q : ℝ)) x *
        MvPolynomial.eval x (normalizedJackPolynomial θ hθ (top.complement q)) := by
  have hEval := monicJackReal_rectangular_complement hθ top hq x (fun i => hx i)
  simp only [monicJackReal_eq_eval_jackPolynomial] at hEval
  have hbody : (∏ i, x i ^ ν * Real.exp (-x i)) =
      (∏ i, x i ^ (ν - (q : ℝ)) * Real.exp (-x i)) * ∏ i, x i ^ q := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show x i ^ ν = x i ^ (ν - (q : ℝ)) * x i ^ q by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hx i), sub_add_cancel]]
    ring
  unfold laguerreWeight normalizedJackPolynomial
  rw [hbody, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
    jackPrincipalSignature_complement hθ top hq, ← hEval]
  ring

/-- A reciprocal normalized Jack remains integrable when the tilted
shape exponent lies in the ordinary Laguerre range. -/
theorem integrable_eval_normalizedJackPolynomial_inv_laguerreLaw {N q : ℕ} {θ ν : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν - (q : ℝ)) (top : Signature N) (hq : ∀ i, top.val i ≤ q) :
    Integrable (fun x : Tuple N => MvPolynomial.eval (fun i => (x i)⁻¹)
      (normalizedJackPolynomial θ hθ top)) (laguerreLaw N (2 * θ) ν) := by
  have hβ : 0 < 2 * θ := by positivity
  have hν₀ : -1 < ν := by linarith [Nat.cast_nonneg (α := ℝ) q]
  rw [integrable_laguerreLaw_iff_weighted hβ hν₀]
  apply (integrableOn_eval_mul_laguerreWeight hθ.le hν (normalizedJackPolynomial θ hθ (top.complement q))).congr
  filter_upwards [ae_restrict_mem (measurableSet_positiveBox N)] with x hx
  rw [mul_comm, ← laguerreWeight_eval_normalizedJack_inv_eq_complement hθ top hq hx]

/-- Exact normalized inverse Jack average under the labelled Laguerre law. -/
theorem integral_eval_normalizedJackPolynomial_inv_laguerreLaw {N q : ℕ} {θ ν : ℝ}
    (hθ : 0 < θ) (hν : -1 < ν - (q : ℝ)) (top : Signature N) (hq : ∀ i, top.val i ≤ q) :
    (∫ x : Tuple N, MvPolynomial.eval (fun i => (x i)⁻¹)
      (normalizedJackPolynomial θ hθ top) ∂laguerreLaw N (2 * θ) ν) =
      laguerreJackReciprocalGamma θ ν top := by
  have hβ : 0 < 2 * θ := by positivity
  have hν₀ : -1 < ν := by linarith [Nat.cast_nonneg (α := ℝ) q]
  rw [integral_laguerreLaw_eq_div_weighted hβ hν₀]
  have htilt : (∫ x in positiveBox N, laguerreWeight (2 * θ) ν x *
      MvPolynomial.eval (fun i => (x i)⁻¹) (normalizedJackPolynomial θ hθ top)) =
      ∫ x in positiveBox N, laguerreWeight (2 * θ) (ν - (q : ℝ)) x *
        MvPolynomial.eval x (normalizedJackPolynomial θ hθ (top.complement q)) := by
    apply setIntegral_congr_fun (measurableSet_positiveBox N)
    intro x hx
    exact laguerreWeight_eval_normalizedJack_inv_eq_complement hθ top hq hx
  rw [htilt]
  have hpos := integral_eval_normalizedJackPolynomial_laguerreLaw hθ hν (top.complement q)
  rw [integral_laguerreLaw_eq_div_weighted hβ hν] at hpos
  rw [(div_eq_iff (laguerreGammaMass_pos N hβ hν).ne').mp hpos,
    ← laguerreGammaMass_mul_complementGamma hθ hν top hq]
  ring

private def laguerreDiagramReciprocalGamma (θ ν : ℝ) (κ : YoungDiagram) : ℝ :=
  ∏ j ∈ Finset.range (κ.colLen 0),
    Real.Gamma (ν + θ * (j : ℝ) + 1 - κ.rowLen j) /
      Real.Gamma (ν + θ * (j : ℝ) + 1)

private theorem laguerreJackReciprocalGamma_diagram (κ : YoungDiagram) {N : ℕ}
    (hκ : κ.colLen 0 ≤ N) {θ ν : ℝ} (hθ : 0 < θ) (hν : -1 < ν) :
    laguerreJackReciprocalGamma θ ν (jackDiagramSignature N κ) =
      laguerreDiagramReciprocalGamma θ ν κ := by
  unfold laguerreJackReciprocalGamma laguerreDiagramReciprocalGamma
  simp_rw [show ∀ t : ℝ, ν + 1 + θ * t = ν + θ * t + 1 by intro t; ring]
  refine youngDiagram_prod_fin_rows_eq_prod_range κ hκ
    (fun j k => Real.Gamma (ν + θ * (j : ℝ) + 1 - k) /
      Real.Gamma (ν + θ * (j : ℝ) + 1)) ?_
  intro j _ _
  have h : 0 < ν + θ * (j : ℝ) + 1 := by
    have hm : 0 ≤ θ * (j : ℝ) := by positivity
    linarith
  simp [(Real.Gamma_pos_of_pos h).ne']

private theorem jackCScale_mul_jackPrincipalSignature {N r : ℕ} (θ : ℝ)
    (p : Nat.Partition r) (hp : p ∈ jackPartitions N r) :
    jackCScale θ p * jackPrincipalSignature θ (jackDiagramSignature N (YoungDiagram.ofPartition p)) =
      jackCPrincipalValue N θ p := by
  let κ := YoungDiagram.ofPartition p
  have hκ : κ.colLen 0 ≤ N := (Finset.mem_filter.mp hp).2
  rw [jackPrincipalSignature, jackSignatureDiagram_jackDiagramSignature _ hκ]
  let α : ℝ := 1 / θ
  let S : ℝ := (r.factorial : ℝ) * α ^ r
  let A (b : ℕ × ℕ) : ℝ := α * ((arm κ b : ℝ) + 1) + leg κ b
  let B (b : ℕ × ℕ) : ℝ := α * (arm κ b : ℝ) + leg κ b + 1
  let Z (b : ℕ × ℕ) : ℝ := (N : ℝ) + α * (b.2 : ℝ) - b.1
  change (S / ∏ b ∈ κ.cells, A b) * (∏ b ∈ κ.cells, Z b / B b) =
    S * ∏ b ∈ κ.cells, Z b / (A b * B b)
  rw [Finset.prod_div_distrib Z B, Finset.prod_div_distrib Z (fun b => A b * B b),
    Finset.prod_mul_distrib]
  ring

private theorem reciprocalTrace_pow_eq_normalizedJack_sum {N r : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (x : Tuple N) :
    reciprocalTrace x ^ r = ∑ p ∈ jackPartitions N r,
      jackCPrincipalValue N θ p * MvPolynomial.eval (fun i => (x i)⁻¹)
        (normalizedJackPolynomial θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p))) := by
  have h := congrArg Complex.re (jackPowerSumExpansion N r θ hθ (fun i => (x i)⁻¹))
  have he : reciprocalTrace x ^ r = ∑ p ∈ jackPartitions N r,
      jackCScale θ p * monicJackReal θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p))
        (fun i => (x i)⁻¹) := by
    simpa only [← Complex.ofReal_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, monicJackReal, reciprocalTrace] using h
  rw [he]
  refine Finset.sum_congr rfl fun p hp => ?_
  let top := jackDiagramSignature N (YoungDiagram.ofPartition p)
  have hP : jackPrincipalSignature θ top ≠ 0 := (jackPrincipalSignature_pos hθ top).ne'
  rw [← jackCScale_mul_jackPrincipalSignature θ p hp, normalizedJackPolynomial,
    monicJackReal_eq_eval_jackPolynomial, map_mul, MvPolynomial.eval_C]
  change jackCScale θ p * MvPolynomial.eval (fun i => (x i)⁻¹) (CBetaE.jackPolynomial θ hθ top) =
    jackCScale θ p * jackPrincipalSignature θ top *
      ((jackPrincipalSignature θ top)⁻¹ * MvPolynomial.eval (fun i => (x i)⁻¹)
        (CBetaE.jackPolynomial θ hθ top))
  field_simp [hP]

private theorem laguerreFiniteJackFormula_from_principal (N r : ℕ) (θ ν : ℝ) :
    (∑ p ∈ jackPartitions N r, jackCPrincipalValue N θ p *
      laguerreDiagramReciprocalGamma θ ν (YoungDiagram.ofPartition p)) =
      laguerreFiniteJackFormula N (2 * θ) ν r := by
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · unfold laguerreFiniteJackFormula
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [jackCPrincipalValue, laguerreJackWeight, laguerreDiagramReciprocalGamma]
    rw [show 2 / (2 * θ) = 1 / θ by ring, show 2 * θ / 2 = θ by ring, Finset.prod_div_distrib]
    let κ := YoungDiagram.ofPartition p
    have hbox : (∏ b ∈ κ.cells, ((N : ℝ) + 1 / θ * (b.2 : ℝ) - b.1)) =
        ∏ b ∈ κ.cells, (1 / θ * (b.2 : ℝ) + (N : ℝ) - b.1) := by
      refine Finset.prod_congr rfl fun b _ => ?_
      ring
    rw [hbox]
    simp only [Finset.prod_inv_distrib, div_eq_mul_inv]
    ring
  · intro p _ hp
    rw [jackCPrincipalValue_eq_zero_of_tall N θ p hp, zero_mul]

/-- The corrected finite reciprocal moment (40) follows from the positive
Laguerre Jack average, without a separate Selberg insertion hypothesis. -/
theorem laguerreFiniteJackMoments : LaguerreFiniteJackMoments := by
  intro N β ν r _ hβ hν
  let θ := β / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hβθ : 2 * θ = β := by dsimp [θ]; ring
  have hν₀ : -1 < ν := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hνr : -1 < ν - (r : ℝ) := by linarith
  let P (p : Nat.Partition r) := jackDiagramSignature N (YoungDiagram.ofPartition p)
  let J (p : Nat.Partition r) (x : Tuple N) :=
    MvPolynomial.eval (fun i => (x i)⁻¹) (normalizedJackPolynomial θ hθ (P p))
  have hRows (p : Nat.Partition r) (i : Fin N) : (P p).val i ≤ r := by
    change (YoungDiagram.ofPartition p).rowLen i.val ≤ r
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (YoungDiagram.card_ofPartition p)
  have hInt (p : Nat.Partition r) : Integrable (J p) (laguerreLaw N (2 * θ) ν) :=
    integrable_eval_normalizedJackPolynomial_inv_laguerreLaw hθ hνr (P p) (hRows p)
  rw [← hβθ]
  calc
    _ = ∑ p ∈ jackPartitions N r, jackCPrincipalValue N θ p * ∫ x, J p x ∂laguerreLaw N (2 * θ) ν := by
      simp_rw [reciprocalTrace_pow_eq_normalizedJack_sum hθ]
      rw [integral_finsetSum (jackPartitions N r)
        (fun p _ => (hInt p).const_mul (jackCPrincipalValue N θ p))]
      simp_rw [← integral_const_mul]
    _ = ∑ p ∈ jackPartitions N r, jackCPrincipalValue N θ p *
        laguerreDiagramReciprocalGamma θ ν (YoungDiagram.ofPartition p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      change jackCPrincipalValue N θ p * (∫ x : Tuple N, MvPolynomial.eval (fun i => (x i)⁻¹)
        (normalizedJackPolynomial θ hθ (P p)) ∂laguerreLaw N (2 * θ) ν) = _
      rw [integral_eval_normalizedJackPolynomial_inv_laguerreLaw hθ hνr (P p) (hRows p)]
      rw [laguerreJackReciprocalGamma_diagram _ (Finset.mem_filter.mp hp).2 hθ hν₀]
    _ = _ := laguerreFiniteJackFormula_from_principal N r θ ν

/-- Proposition 5.1, including the proved reciprocal finite Jack evaluation. -/
theorem proposition5_1 : Proposition5_1 :=
  proposition5_1_of_finiteJackMoments laguerreFiniteJackMoments

end
end CircJacMoments
