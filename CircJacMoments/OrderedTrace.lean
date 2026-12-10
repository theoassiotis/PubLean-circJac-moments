module

public import CircJacMoments.EnsembleMeasures
public import CauchyMoments.SymmetricChamberIntegration
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fin.Rev

/-! Identification of labelled trace statistics with the decreasing chamber.
The pinned Cauchy ensemble supplies the permutation chamber integral. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

def descendingChamber (N : ℕ) : Set (Tuple N) :=
  {x | Antitone x}

private theorem reverse_mem_ascendingChamber_iff {N : ℕ} (x : Tuple N) :
    CauchyMoments.tuplePermutation Fin.revPerm x ∈ CauchyMoments.ascendingChamber N ↔
      StrictAnti x := by
  change StrictMono (CauchyMoments.tuplePermutation Fin.revPerm x) ↔ StrictAnti x
  rw [CauchyMoments.tuplePermutation_apply]
  constructor
  · intro h i j hij
    have hr := h (a := j.rev) (b := i.rev) (Fin.rev_lt_rev.mpr hij)
    simpa only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] using hr
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)

theorem measurableSet_descendingChamber (N : ℕ) : MeasurableSet (descendingChamber N) := by
  change MeasurableSet {x : Tuple N | ∀ i j, i ≤ j → x j ≤ x i}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

theorem lintegral_symmetric_eq_factorial_mul_descendingChamber {N : ℕ}
    (f : Tuple N → ℝ≥0∞) (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x)
    (hzero : ∀ x, ¬Function.Injective x → f x = 0) :
    (∫⁻ x, f x) = (N.factorial : ℝ≥0∞) * ∫⁻ x in descendingChamber N, f x := by
  classical
  rw [CauchyMoments.lintegral_symmetric_eq_factorial_mul_ascendingChamber f hperm hzero]
  congr 1
  let rev : Tuple N ≃ᵐ Tuple N := CauchyMoments.tuplePermutation Fin.revPerm
  have hset : rev ⁻¹' CauchyMoments.ascendingChamber N = {x | StrictAnti x} := by
    ext x
    exact reverse_mem_ascendingChamber_iff x
  have hstrict : MeasurableSet {x : Tuple N | StrictAnti x} := by
    rw [← hset]
    exact rev.measurable (CauchyMoments.measurableSet_ascendingChamber N)
  calc
    _ = ∫⁻ x in rev ⁻¹' CauchyMoments.ascendingChamber N, f (rev x) :=
      ((CauchyMoments.measurePreserving_tuplePermutation Fin.revPerm).setLIntegral_comp_preimage_emb
        rev.measurableEmbedding f _).symm
    _ = ∫⁻ x in {x | StrictAnti x}, f x := by
      rw [hset]
      congr with x
      change f (CauchyMoments.tuplePermutation Fin.revPerm x) = f x
      rw [CauchyMoments.tuplePermutation_apply, hperm]
    _ = _ := by
      rw [← lintegral_indicator hstrict, ← lintegral_indicator (measurableSet_descendingChamber N)]
      apply lintegral_congr
      intro x
      by_cases hinj : Function.Injective x
      · by_cases hanti : Antitone x
        · have hs : StrictAnti x := hanti.strictAnti_iff_injective.mpr hinj
          simp [descendingChamber, hs, hanti]
        · have hs : ¬StrictAnti x := fun h => hanti h.antitone
          simp [descendingChamber, hs, hanti]
      · simp [Set.indicator_apply, hzero x hinj]

/-- A symmetric statistic has the same law on labelled or decreasing rows.
The factorial from the chamber decomposition cancels on normalisation. -/
theorem map_normalize_weightedLaw_eq_descendingChamber {N : ℕ} {T : Type*} [MeasurableSpace T]
    (g : Tuple N → T) (hg : Measurable g)
    (w : Tuple N → ℝ) (hgperm : ∀ (σ : Equiv.Perm (Fin N)) x, g (x ∘ σ) = g x)
    (hwperm : ∀ (σ : Equiv.Perm (Fin N)) x, w (x ∘ σ) = w x)
    (hwzero : ∀ x, ¬Function.Injective x → w x = 0) :
    Measure.map g (normalize (weightedLaw univ w)) =
      Measure.map g (normalize (weightedLaw (descendingChamber N) w)) := by
  classical
  have hraw : Measure.map g (weightedLaw univ w) =
      (N.factorial : ℝ≥0∞) • Measure.map g (weightedLaw (descendingChamber N) w) := by
    ext B hB
    have hpre := hg hB
    simp only [Measure.map_apply hg hB, Measure.smul_apply, smul_eq_mul, weightedLaw,
      Measure.restrict_univ, withDensity_apply _ hpre]
    rw [← lintegral_indicator hpre, ← lintegral_indicator hpre]
    apply lintegral_symmetric_eq_factorial_mul_descendingChamber
    · intro σ x
      by_cases hx : g x ∈ B
      · have hy : g (x ∘ σ) ∈ B := by rwa [hgperm σ x]
        simp [hx, hy, hwperm]
      · have hy : g (x ∘ σ) ∉ B := by rwa [hgperm σ x]
        simp [hx, hy]
    · intro x hx
      simp [hwzero x hx]
  rw [map_normalize hg, map_normalize hg, hraw, normalize_smul]
  · simp [Nat.factorial_ne_zero]
  · simp

theorem vandermondePower_eq_cauchyVandermonde {N : ℕ} (β : ℝ) (x : Tuple N) :
    (∏ p ∈ pairs N, |x p.1 - x p.2| ^ β) =
      |CauchyMoments.eigenvalueVandermonde x| ^ β := by
  have hprod : (∏ p ∈ pairs N, |x p.1 - x p.2|) =
      |CauchyMoments.eigenvalueVandermonde x| := by
    rw [pairs, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product,
      CauchyMoments.eigenvalueVandermonde, Finset.abs_prod]
    simp_rw [Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    have hfilter : (Finset.univ.filter fun j : Fin N => i < j) = Finset.Ioi i := by
      ext j
      simp
    rw [hfilter]
    exact Finset.prod_congr rfl fun j _ => abs_sub_comm (x i) (x j)
  rw [Real.finsetProd_rpow _ _ (fun p _ => abs_nonneg _), hprod]

theorem huaPickrellWeight_comp_perm {N : ℕ} (β : ℝ) (τ : ℂ)
    (σ : Equiv.Perm (Fin N)) (x : Tuple N) :
    huaPickrellWeight β τ (x ∘ σ) = huaPickrellWeight β τ x := by
  have hV := (sq_eq_sq_iff_abs_eq_abs _ _).mp
    (CauchyMoments.eigenvalueVandermonde_sq_comp_perm x σ)
  unfold huaPickrellWeight
  simp only [vandermondePower_eq_cauchyVandermonde, hV]
  congr 1
  exact Equiv.prod_comp σ (fun j => (1 + x j ^ (2 : ℕ)) ^
    (-τ.re - β * ((N : ℝ) - 1) / 2 - 1) * Real.exp (2 * τ.im * Real.arctan (x j)))

theorem huaPickrellWeight_eq_zero_of_not_injective {N : ℕ} {β : ℝ} (hβ : 0 < β) (τ : ℂ)
    (x : Tuple N) (hx : ¬Function.Injective x) :
    huaPickrellWeight β τ x = 0 := by
  simp only [huaPickrellWeight, vandermondePower_eq_cauchyVandermonde,
    CauchyMoments.eigenvalueVandermonde_eq_zero_of_not_injective x hx,
    abs_zero, Real.zero_rpow hβ.ne', zero_mul]

theorem measurable_trace {N : ℕ} : Measurable (@trace N) := by
  unfold trace
  exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)

theorem trace_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Tuple N) :
    trace (x ∘ σ) = trace x :=
  Equiv.sum_comp σ x

theorem map_trace_huaPickrellLaw_eq_descendingChamber {N : ℕ} {β : ℝ}
    (hβ : 0 < β) (τ : ℂ) :
    Measure.map trace (huaPickrellLaw N β τ) =
      Measure.map trace (normalize (weightedLaw (descendingChamber N) (huaPickrellWeight β τ))) :=
  map_normalize_weightedLaw_eq_descendingChamber trace measurable_trace (huaPickrellWeight β τ)
    trace_comp_perm (huaPickrellWeight_comp_perm β τ) (huaPickrellWeight_eq_zero_of_not_injective hβ τ)

end

end CircJacMoments
