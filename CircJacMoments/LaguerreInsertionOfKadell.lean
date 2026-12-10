module

public import CircJacMoments.JackCNormalization
public import CircJacMoments.JackJacobiIntegrability
public import CircJacMoments.JackPrincipalComplementProduct
public import CircJacMoments.JackPowerSumExpansion

/-! The reciprocal Selberg insertion (38) from the positive-domain
Macdonald–Kadell–Kaneko integral and Jack C-normalization. The monic
rectangular complementation is proved by the checked branching sum. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- The positive-domain Kadell integral in the evaluated form of Warnaar,
Theorem 3, on the integer Jacobi cutoff sequence needed for (38). -/
def KadellJackIntegral : Prop :=
  ∀ (N : ℕ) (θ ν : ℝ) (m : ℕ) (hθ : 0 < θ),
    0 < N → -1 < ν → 0 < m → ∀ κ : YoungDiagram, κ.colLen 0 ≤ N →
    (∫ x in jacobiUnitBox N, jacobiJackWeight θ ν m x *
      monicJackReal θ hθ (jackDiagramSignature N κ) x) =
      selbergGammaProduct N θ ν (m : ℝ) * jackMonicPrincipalProduct N θ κ *
        (generalizedRising (1 / θ) (ν + ((N - 1 : ℕ) : ℝ) * θ + 1) κ /
          generalizedRising (1 / θ) (ν + (m : ℝ) + 2 * ((N - 1 : ℕ) : ℝ) * θ + 2) κ)

private theorem jackDiagram_rowLen_le_degree {r : ℕ} (p : Nat.Partition r) (i : ℕ) :
    (YoungDiagram.ofPartition p).rowLen i ≤ r := by
  rw [YoungDiagram.rowLen_eq_card]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (YoungDiagram.card_ofPartition p)

private theorem jacobiJackWeight_inverseJack_eq_complement
    {N q : ℕ} {θ ν : ℝ} (hθ : 0 < θ) (m : ℕ)
    (top : CBetaE.Signature N) (hq : ∀ i, top.val i ≤ q) {x : Tuple N} (hx : x ∈ jacobiUnitBox N) :
    jacobiJackWeight θ ν m x * monicJackReal θ hθ top (fun i => (x i)⁻¹) =
      jacobiJackWeight θ (ν - (q : ℝ)) m x * monicJackReal θ hθ (top.complement q) x := by
  have hpos (i : Fin N) : 0 < x i := (hx i).1
  have hpowers : (∏ i, x i ^ ν) =
      (∏ i, x i ^ (ν - (q : ℝ))) * ∏ i, x i ^ q := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (hpos i), sub_add_cancel]
  have hEval := monicJackReal_rectangular_complement hθ top hq x hpos
  unfold jacobiJackWeight
  rw [hpowers, ← hEval]
  ring

private def jacobiInverseGammaFactors (N : ℕ) (θ ν : ℝ) (m : ℕ) (κ : YoungDiagram) : ℝ :=
  ∏ j ∈ Finset.range (κ.colLen 0),
    (Real.Gamma (ν + 1 + (j : ℝ) * θ - κ.rowLen j) /
      Real.Gamma (ν + 1 + (j : ℝ) * θ)) *
    jacobiRowGammaRatio N (2 * θ) ν m j (κ.rowLen j)

private theorem jacobiJackWeight_mass_of_kadell (hK : KadellJackIntegral)
    {N : ℕ} (hN : 0 < N) {θ ν : ℝ} (hθ : 0 < θ) (hν : -1 < ν)
    {m : ℕ} (hm : 0 < m) :
    jacobiReciprocalIntegral N (2 * θ) ν m 0 = selbergGammaProduct N θ ν (m : ℝ) := by
  have hbot : (⊥ : YoungDiagram).colLen 0 ≤ N := by
    by_contra! h
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
  have he : jackDiagramSignature N (⊥ : YoungDiagram) = zeroJackSignature N := by
    apply Subtype.ext
    funext i
    change (⊥ : YoungDiagram).rowLen i.val = 0
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, YoungDiagram.cells_bot]
    simp
  have h := hK N θ ν m hθ hN hν hm (⊥ : YoungDiagram) hbot
  rw [he] at h
  simp only [monicJackReal_zeroSignature, mul_one, jackMonicPrincipalProduct, generalizedRising,
    YoungDiagram.cells_bot, Finset.prod_empty, div_one] at h
  simpa only [jacobiReciprocalIntegral, laguerreSelbergMultiplier, pow_zero, one_mul,
    jacobiJackWeight] using h

private theorem jacobi_inverseJack_average_of_kadell (hK : KadellJackIntegral)
    {N r : ℕ} (hN : 0 < N) {θ ν : ℝ} (hθ : 0 < θ) (hν : (r : ℝ) - 1 < ν)
    {m : ℕ} (hm : 0 < m) (p : Nat.Partition r) (hp : p ∈ jackPartitions N r) :
    (∫ x in jacobiUnitBox N, jacobiJackWeight θ ν m x *
      monicJackReal θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p)) (fun i => (x i)⁻¹)) /
        selbergGammaProduct N θ ν (m : ℝ) =
      jackMonicPrincipalProduct N θ (YoungDiagram.ofPartition p) *
        jacobiInverseGammaFactors N θ ν m (YoungDiagram.ofPartition p) := by
  let κ := YoungDiagram.ofPartition p
  let top := jackDiagramSignature N κ
  let tc := top.complement r
  have hqr : ∀ i, top.val i ≤ r := fun i => jackDiagram_rowLen_le_degree p i.val
  have hNκ : κ.colLen 0 ≤ N := (Finset.mem_filter.mp hp).2
  have hνq : -1 < ν - (r : ℝ) := by linarith
  have hm' : -1 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hN' : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  have hswap : (∫ x in jacobiUnitBox N, jacobiJackWeight θ ν m x *
      monicJackReal θ hθ top (fun i => (x i)⁻¹)) =
      (∫ x in jacobiUnitBox N, jacobiJackWeight θ (ν - (r : ℝ)) m x * monicJackReal θ hθ tc x) := by
    apply setIntegral_congr_fun (measurableSet_jacobiUnitBox N)
    intro x hx
    exact jacobiJackWeight_inverseJack_eq_complement hθ m top hqr hx
  have hsigs : tc = jackDiagramSignature N (rectangleComplementDiagram N r κ) := by
    apply Subtype.ext
    funext i
    change tc.val i = (rectangleComplementDiagram N r κ).rowLen i.val
    rw [rectangleComplementDiagram_rowLen]
    rfl
  have hfactor :
      ((selbergGammaProduct N θ (ν - (r : ℝ)) (m : ℝ)) / selbergGammaProduct N θ ν (m : ℝ)) *
          (generalizedRising (1 / θ) (ν - r + ((N - 1 : ℕ) : ℝ) * θ + 1)
              (rectangleComplementDiagram N r κ) /
            generalizedRising (1 / θ) (ν - r + (m : ℝ) + 2 * ((N - 1 : ℕ) : ℝ) * θ + 2)
              (rectangleComplementDiagram N r κ)) =
        jacobiInverseGammaFactors N θ ν m κ := by
    rw [selbergGammaProduct_youngDiagramComplement_ratio κ hNκ (jackDiagram_rowLen_le_degree p 0) hθ hνq hm']
    unfold jacobiInverseGammaFactors
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold jacobiRowGammaRatio jacobiRowGammaShift
    have he : (m : ℝ) + (ν + 2 * θ / 2 * ((N : ℝ) + j - 1) + 2) =
        ν + (m : ℝ) + 2 + (((N - 1 : ℕ) : ℝ) + j) * θ := by rw [hN']; ring
    rw [he]
  change (∫ x in jacobiUnitBox N, jacobiJackWeight θ ν m x *
      monicJackReal θ hθ top (fun i => (x i)⁻¹)) / selbergGammaProduct N θ ν (m : ℝ) =
      jackMonicPrincipalProduct N θ κ * jacobiInverseGammaFactors N θ ν m κ
  rw [hswap, hsigs, hK N θ _ m hθ hN hνq hm (rectangleComplementDiagram N r κ)
    (rectangleComplementDiagram_colLen_zero_le N r κ),
    jackMonicPrincipalProduct_complement κ hNκ (jackDiagram_rowLen_le_degree p 0) hθ, ← hfactor]
  ring

private theorem jackCPrincipalValue_eq_scale_mul_monicProduct {N r : ℕ} {θ : ℝ}
    (p : Nat.Partition r) :
    jackCScale θ p * jackMonicPrincipalProduct N θ (YoungDiagram.ofPartition p) =
      jackCPrincipalValue N θ p := by
  let κ := YoungDiagram.ofPartition p
  let α : ℝ := 1 / θ
  let S : ℝ := (r.factorial : ℝ) * α ^ r
  let A (b : ℕ × ℕ) : ℝ := α * ((arm κ b : ℝ) + 1) + leg κ b
  let B (b : ℕ × ℕ) : ℝ := α * (arm κ b : ℝ) + leg κ b + 1
  let C (b : ℕ × ℕ) : ℝ := (N : ℝ) + α * (b.2 : ℝ) - b.1
  change (S / ∏ b ∈ κ.cells, A b) * (∏ b ∈ κ.cells, C b / B b) =
    S * ∏ b ∈ κ.cells, C b / (A b * B b)
  rw [Finset.prod_div_distrib C B, Finset.prod_div_distrib C (fun b => A b * B b),
    Finset.prod_mul_distrib]
  ring

private theorem reciprocalTrace_pow_eq_jack_sum (hC : JackPowerSumExpansion) {N r : ℕ}
    {θ : ℝ} (hθ : 0 < θ) (x : Tuple N) :
    reciprocalTrace x ^ r = ∑ p ∈ jackPartitions N r,
      jackCScale θ p * monicJackReal θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p))
        (fun i => (x i)⁻¹) := by
  have h := congrArg Complex.re (hC N r θ hθ (fun i => (x i)⁻¹))
  simpa only [← Complex.ofReal_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, monicJackReal, reciprocalTrace] using h

private theorem jacobiFiniteJackFormula_from_principal (N r : ℕ) (θ ν : ℝ) (m : ℕ) :
    (∑ p ∈ jackPartitions N r, jackCPrincipalValue N θ p *
      jacobiInverseGammaFactors N θ ν m (YoungDiagram.ofPartition p)) =
      jacobiFiniteJackFormula N (2 * θ) ν m r := by
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · unfold jacobiFiniteJackFormula
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [jackCPrincipalValue, jacobiInverseGammaFactors, laguerreJackWeight]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      show 2 / (2 * θ) = 1 / θ by ring,
      show 2 * θ / 2 = θ by ring]
    let κ := YoungDiagram.ofPartition p
    have hbox : (∏ b ∈ κ.cells, ((N : ℝ) + 1 / θ * (b.2 : ℝ) - b.1)) =
        ∏ b ∈ κ.cells, (1 / θ * (b.2 : ℝ) + (N : ℝ) - b.1) := by
      refine Finset.prod_congr rfl fun b _ => ?_
      ring
    have hrows : (∏ j ∈ Finset.range (κ.colLen 0),
        Real.Gamma (ν + 1 + (j : ℝ) * θ - κ.rowLen j) / Real.Gamma (ν + 1 + (j : ℝ) * θ)) =
        ∏ j ∈ Finset.range (κ.colLen 0),
          Real.Gamma (ν + θ * (j : ℝ) + 1 - κ.rowLen j) / Real.Gamma (ν + θ * (j : ℝ) + 1) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show ν + 1 + (j : ℝ) * θ = ν + θ * (j : ℝ) + 1 by ring]
    rw [hbox, hrows]
    dsimp only [κ]
    simp only [Finset.prod_inv_distrib, div_eq_mul_inv]
    ring
  · intro p _ hp
    rw [jackCPrincipalValue_eq_zero_of_tall N θ p hp, zero_mul]

/-- The reciprocal insertion (38) follows from the evaluated Kadell integral
and the C-normalized expansion of the power sum. -/
theorem laguerreSelbergInsertion_of_kadell (hK : KadellJackIntegral)
    (hC : JackPowerSumExpansion) : LaguerreSelbergInsertion := by
  intro N β ν m r hN hβ hm _ hν
  let θ := β / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hβθ : 2 * θ = β := by dsimp [θ]; ring
  have hν₀ : -1 < ν := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hνr : -1 < ν - (r : ℝ) := by linarith
  let P (p : Nat.Partition r) := jackDiagramSignature N (YoungDiagram.ofPartition p)
  let term (p : Nat.Partition r) (x : Tuple N) := jacobiJackWeight θ ν m x *
    monicJackReal θ hθ (P p) (fun i => (x i)⁻¹)
  have hInt (p : Nat.Partition r) : IntegrableOn (term p) (jacobiUnitBox N) := by
    apply (integrableOn_jacobiJackWeight_mul_monicJack hN hθ hνr m ((P p).complement r)).congr
    filter_upwards [ae_restrict_mem (measurableSet_jacobiUnitBox N)] with x hx
    exact (jacobiJackWeight_inverseJack_eq_complement hθ m (P p)
      (fun i => jackDiagram_rowLen_le_degree p i.val) hx).symm
  have hNumer : jacobiReciprocalIntegral N (2 * θ) ν m r =
      ∑ p ∈ jackPartitions N r, jackCScale θ p * ∫ x in jacobiUnitBox N, term p x := by
    unfold jacobiReciprocalIntegral
    calc
      _ = ∫ x in jacobiUnitBox N, ∑ p ∈ jackPartitions N r, jackCScale θ p * term p x := by
        apply setIntegral_congr_fun (measurableSet_jacobiUnitBox N)
        intro x _
        change _ = ∑ p ∈ jackPartitions N r, jackCScale θ p * term p x
        simp_rw [show ∀ p, jackCScale θ p * term p x =
            jacobiJackWeight θ ν m x * (jackCScale θ p *
              monicJackReal θ hθ (P p) (fun i => (x i)⁻¹)) by intro p; unfold term; ring]
        rw [← Finset.mul_sum, ← reciprocalTrace_pow_eq_jack_sum hC hθ x]
        unfold laguerreSelbergMultiplier jacobiJackWeight
        ring
      _ = _ := by
        rw [integral_finsetSum (jackPartitions N r) (fun p _ => (hInt p).const_mul (jackCScale θ p))]
        simp_rw [integral_const_mul]
  rw [← hβθ, jacobiJackWeight_mass_of_kadell hK hN hθ hν₀ hm, hNumer, Finset.sum_div,
    ← jacobiFiniteJackFormula_from_principal]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mul_div_assoc]
  change jackCScale θ p * ((∫ x in jacobiUnitBox N, jacobiJackWeight θ ν m x *
      monicJackReal θ hθ (P p) (fun i => (x i)⁻¹)) / selbergGammaProduct N θ ν (m : ℝ)) = _
  rw [jacobi_inverseJack_average_of_kadell hK hN hθ hν hm p hp, ← mul_assoc,
    jackCPrincipalValue_eq_scale_mul_monicProduct p]

theorem proposition5_1_of_kadell (hK : KadellJackIntegral)
    (hC : JackPowerSumExpansion) : Proposition5_1 :=
  proposition5_1_of_selbergInsertion (laguerreSelbergInsertion_of_kadell hK hC)

/-- Proposition 5.1 follows from the evaluated Kadell integral alone. -/
theorem proposition5_1_of_kadellIntegral (hK : KadellJackIntegral) : Proposition5_1 :=
  proposition5_1_of_kadell hK jackPowerSumExpansion

end
end CircJacMoments
