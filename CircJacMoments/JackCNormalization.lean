module

public import CircJacMoments.JackRectangularComplement
public import CircJacMoments.Targets

/-! The two Jack normalization identities used in Forrester v1
(2.36), (3.7) and (3.8), in the checked CBetaE branching convention.
Here `θ` is the branching parameter and the hook parameter is `1/θ`. -/

@[expose] public section

open scoped BigOperators

namespace CircJacMoments

noncomputable section

/-- Read a Young diagram as a decreasing signature with `N` padded rows. -/
def jackDiagramSignature (N : ℕ) (κ : YoungDiagram) : CBetaE.Signature N :=
  ⟨fun i => κ.rowLen i.val, fun i j hij => κ.rowLen_anti i.val j.val hij⟩

def jackPartitions (N r : ℕ) : Finset (Nat.Partition r) :=
  Finset.univ.filter fun p => (YoungDiagram.ofPartition p).colLen 0 ≤ N

/-- Multiplier converting the monic Jack polynomial to C-normalization. -/
def jackCScale (θ : ℝ) {r : ℕ} (p : Nat.Partition r) : ℝ :=
  let κ := YoungDiagram.ofPartition p
  (r.factorial : ℝ) * (1 / θ) ^ r /
    ∏ b ∈ κ.cells, ((1 / θ) * ((arm κ b : ℝ) + 1) + leg κ b)

/-- Explicit principal specialization of the C-normalized Jack polynomial. -/
def jackCPrincipalValue (N : ℕ) (θ : ℝ) {r : ℕ} (p : Nat.Partition r) : ℝ :=
  let κ := YoungDiagram.ofPartition p
  (r.factorial : ℝ) * (1 / θ) ^ r *
    ∏ b ∈ κ.cells, ((N : ℝ) + (1 / θ) * (b.2 : ℝ) - b.1) / hookProduct (1 / θ) κ b

/-- The source normalization (2.36), with partitions fitting the rank. -/
def JackPowerSumExpansion : Prop :=
  ∀ (N r : ℕ) (θ : ℝ) (hθ : 0 < θ) (x : Tuple N),
    (∑ i, (x i : ℂ)) ^ r =
      ∑ p ∈ jackPartitions N r,
        (jackCScale θ p : ℂ) *
          CBetaE.jackEvaluation θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p))
            (fun i => (x i : ℂ))

/-- The source specialization (3.7)–(3.8) for the same C-normalization. -/
def JackCPrincipalSpecialization : Prop :=
  ∀ (N r : ℕ) (θ : ℝ) (hθ : 0 < θ) (p : Nat.Partition r),
    p ∈ jackPartitions N r →
    (jackCScale θ p : ℂ) *
        CBetaE.jackEvaluation θ hθ (jackDiagramSignature N (YoungDiagram.ofPartition p)) (fun _ => 1) =
      (jackCPrincipalValue N θ p : ℂ)

theorem jackPrincipal_boxProduct_eq_zero_of_tall (N : ℕ) (α : ℝ) {r : ℕ}
    (p : Nat.Partition r) (h : p ∉ jackPartitions N r) :
    (∏ b ∈ (YoungDiagram.ofPartition p).cells, ((N : ℝ) + α * (b.2 : ℝ) - b.1)) = 0 := by
  have hrows : N < (YoungDiagram.ofPartition p).colLen 0 := by
    simpa [jackPartitions, Nat.not_le] using h
  have hcell : (N, 0) ∈ (YoungDiagram.ofPartition p).cells :=
    YoungDiagram.mem_iff_lt_colLen.mpr hrows
  exact Finset.prod_eq_zero hcell (by simp)

theorem jackCPrincipalValue_eq_zero_of_tall (N : ℕ) (θ : ℝ) {r : ℕ}
    (p : Nat.Partition r) (h : p ∉ jackPartitions N r) :
    jackCPrincipalValue N θ p = 0 := by
  dsimp only [jackCPrincipalValue]
  rw [Finset.prod_div_distrib, jackPrincipal_boxProduct_eq_zero_of_tall N (1 / θ) p h, zero_div,
    mul_zero]

end
end CircJacMoments
