module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! The backward conditional-expectation identity for the diagonal averages in
Proposition 3.8. The invariance hypothesis uses the maps in
`OrbitalBeta.coherent_diagonalLaw_map_swap`. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CircJacMoments

/-- The mean of the first `n + 1` coordinates of a real sequence. -/
noncomputable def diagonalAverage (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), x i) / (n + 1 : ℝ)

/-- The exchangeable filtration of Proposition 3.8. At index `n` the
events are Borel and invariant under permutations of the first `n + 1`
coordinates. -/
@[instance_reducible]
def diagonalAverageTail (n : ℕ) : MeasurableSpace (ℕ → ℝ) where
  MeasurableSet' s := MeasurableSet s ∧
    ∀ e : Equiv.Perm ℕ, (∀ i, n < i → e i = i) →
      (fun x : ℕ → ℝ => x ∘ e) ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ => Set.preimage_empty⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun e he => by
    rw [Set.preimage_compl, hs.2 e he]⟩
  measurableSet_iUnion s hs :=
    ⟨MeasurableSet.iUnion (fun k => (hs k).1), fun e he => by
      rw [Set.preimage_iUnion]
      exact congrArg Set.iUnion (funext fun k => (hs k).2 e he)⟩

theorem measurable_diagonalAverage (n : ℕ) : Measurable (diagonalAverage n) := by
  unfold diagonalAverage
  fun_prop

theorem diagonalAverageTail_le (n : ℕ) :
    diagonalAverageTail n ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  fun _ hs => hs.1

theorem antitone_diagonalAverageTail : Antitone diagonalAverageTail :=
  fun _ _ h _ hs => ⟨hs.1, fun e he => hs.2 e fun i hi => he i (h.trans_lt hi)⟩

private theorem diagonalAverage_perm (n : ℕ) (e : Equiv.Perm ℕ)
    (he : ∀ i, n < i → e i = i) (x : ℕ → ℝ) :
    diagonalAverage n (x ∘ e) = diagonalAverage n x := by
  unfold diagonalAverage
  congr 1
  refine Finset.sum_equiv e ?_ (fun _ _ => rfl)
  intro i
  simp only [Finset.mem_range]
  constructor
  · intro hi
    by_contra hn
    have he' : e (e i) = e i := he (e i) (by omega)
    have hei : e i = i := e.injective he'
    omega
  · intro hi
    by_contra hn
    have hei : e i = i := he i (by omega)
    omega

theorem measurable_diagonalAverage_of_le {n k : ℕ} (hnk : n ≤ k) :
    Measurable[diagonalAverageTail n] (diagonalAverage k) := by
  intro s hs
  refine ⟨measurable_diagonalAverage k hs, fun e he => ?_⟩
  ext x
  simp [diagonalAverage_perm k e (fun i hi => he i (hnk.trans_lt hi))]

private theorem preimage_swap_diagonalAverageTail {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    {s : Set (ℕ → ℝ)} (hs : MeasurableSet[diagonalAverageTail n] s) :
    (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ⁻¹' s = s := by
  apply hs.2 (Equiv.swap i j)
  intro k hk
  simp [Equiv.swap_apply_def, show k ≠ i by omega, show k ≠ j by omega]

private theorem measurePreserving_diagonalSwap (μ : Measure (ℕ → ℝ))
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    (i j : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ μ :=
  ⟨measurable_pi_iff.mpr fun k => measurable_pi_apply (Equiv.swap i j k), hswap i j⟩

private theorem integrable_diagonalCoordinate {μ : Measure (ℕ → ℝ)}
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    (h0 : Integrable (fun x : ℕ → ℝ => x 0) μ) (i : ℕ) :
    Integrable (fun x : ℕ → ℝ => x i) μ := by
  simpa only [Function.comp_def, Equiv.swap_apply_left] using
    (measurePreserving_diagonalSwap μ hswap 0 i).integrable_comp_of_integrable h0

theorem integrable_diagonalAverage {μ : Measure (ℕ → ℝ)}
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    (h0 : Integrable (fun x : ℕ → ℝ => x 0) μ) (n : ℕ) :
    Integrable (diagonalAverage n) μ :=
  (integrable_finsetSum (Finset.range (n + 1)) fun i _ =>
    integrable_diagonalCoordinate hswap h0 i).div_const _

/-- Integrating over an exchangeable event treats every coordinate of the
initial prefix alike. -/
theorem setIntegral_diagonalAverage {μ : Measure (ℕ → ℝ)}
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    (h0 : Integrable (fun x : ℕ → ℝ => x 0) μ) {n : ℕ} {s : Set (ℕ → ℝ)}
    (hs : MeasurableSet[diagonalAverageTail n] s) :
    (∫ x in s, diagonalAverage n x ∂μ) = ∫ x in s, x 0 ∂μ := by
  have hle := diagonalAverageTail_le n
  have hiEq (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (∫ x in s, x i ∂μ) = ∫ x in s, x 0 ∂μ := by
    let σ := fun x : ℕ → ℝ => x ∘ Equiv.swap 0 i
    have hp : MeasurePreserving σ μ μ := measurePreserving_diagonalSwap μ hswap 0 i
    have hpre : σ ⁻¹' s = s :=
      preimage_swap_diagonalAverageTail (Nat.zero_le n)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hs
    have hmap : Measure.map σ (μ.restrict s) = μ.restrict s := by
      calc
        _ = Measure.map σ (μ.restrict (σ ⁻¹' s)) := by rw [hpre]
        _ = (Measure.map σ μ).restrict s := (Measure.restrict_map hp.measurable (hle s hs)).symm
        _ = _ := by rw [hp.map_eq]
    have hi := integral_map (μ := μ.restrict s) hp.measurable.aemeasurable
      (measurable_pi_apply (X := fun _ : ℕ => ℝ) 0).aestronglyMeasurable
    rw [hmap] at hi
    simpa only [σ, Function.comp_def, Equiv.swap_apply_left] using hi.symm
  unfold diagonalAverage
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    (integrable_diagonalCoordinate hswap h0 i).integrableOn)]
  have hsum := Finset.sum_congr rfl hiEq
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The average is the conditional expectation of the first diagonal coordinate
given the events invariant under permutations of the initial coordinates. -/
theorem diagonalAverage_ae_eq_condExp {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    (h0 : Integrable (fun x : ℕ → ℝ => x 0) μ) (n : ℕ) :
    diagonalAverage n =ᵐ[μ] μ[(fun x : ℕ → ℝ => x 0) | diagonalAverageTail n] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (diagonalAverageTail_le n) h0
    (fun _ _ _ => (integrable_diagonalAverage hswap h0 n).integrableOn)
    (fun _ hs _ => setIntegral_diagonalAverage hswap h0 hs)
    (measurable_diagonalAverage_of_le le_rfl).aestronglyMeasurable

/-- The averages are a backward martingale for the exchangeable filtration. -/
theorem condExp_diagonalAverage_of_le {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) μ = μ)
    (h0 : Integrable (fun x : ℕ → ℝ => x 0) μ) {n k : ℕ} (hnk : n ≤ k) :
    μ[diagonalAverage n | diagonalAverageTail k] =ᵐ[μ] diagonalAverage k := by
  calc
    _ =ᵐ[μ] μ[μ[(fun x : ℕ → ℝ => x 0) | diagonalAverageTail n] | diagonalAverageTail k] :=
      condExp_congr_ae (diagonalAverage_ae_eq_condExp hswap h0 n)
    _ =ᵐ[μ] μ[(fun x : ℕ → ℝ => x 0) | diagonalAverageTail k] :=
      condExp_condExp_of_le (antitone_diagonalAverageTail hnk) (diagonalAverageTail_le n)
    _ =ᵐ[μ] _ := (diagonalAverage_ae_eq_condExp hswap h0 k).symm

end CircJacMoments
