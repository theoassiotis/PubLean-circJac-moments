module

public import CircJacMoments.Cayley
public import CircJacMoments.Ensembles
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Basic.Complex.BigOperators

/-! The principal complex powers in (3) and (8), expressed as real densities. -/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace CircJacMoments

noncomputable section

private def polarLog (r φ : ℝ) : ℂ := (Real.log r : ℂ) + (φ : ℂ) * Complex.I

private theorem exp_polarLog (r φ : ℝ) (hr : 0 < r) :
    Complex.exp (polarLog r φ) = (r : ℂ) * anglePoint φ := by
  unfold polarLog anglePoint
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr,
    mul_comm (φ : ℂ) Complex.I]

private theorem log_exp_polarLog (r φ : ℝ) (hφ : -Real.pi < φ ∧ φ < Real.pi) :
    Complex.log (Complex.exp (polarLog r φ)) = polarLog r φ := by
  apply Complex.log_exp
  · simpa [polarLog, Complex.mul_im] using hφ.1
  · simpa [polarLog, Complex.mul_im] using hφ.2.le

private theorem cpow_polarPair (r φ : ℝ) (z : ℂ) (hr : 0 < r)
    (hφ : -Real.pi < φ ∧ φ < Real.pi) :
    Complex.cpow (Complex.exp (polarLog r φ)) z *
        Complex.cpow (Complex.exp (polarLog r (-φ))) (conj z) =
      ((r ^ (2 * z.re) * Real.exp (-2 * z.im * φ) : ℝ) : ℂ) := by
  have hneg : -Real.pi < -φ ∧ -φ < Real.pi := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have hlog : polarLog r φ * z + polarLog r (-φ) * conj z =
      ((Real.log r * (2 * z.re) + (-2 * z.im * φ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [polarLog, Complex.mul_re, Complex.mul_im] <;> ring
  change Complex.exp (polarLog r φ) ^ z * Complex.exp (polarLog r (-φ)) ^ conj z = _
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _) z,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _) (conj z), log_exp_polarLog r φ hφ,
    log_exp_polarLog r (-φ) hneg, ← Complex.exp_add, hlog, ← Complex.ofReal_exp,
    Real.exp_add, Real.rpow_def_of_pos hr]

private theorem conj_anglePoint (u : ℝ) : conj (anglePoint u) = anglePoint (-u) := by
  unfold anglePoint
  rw [← Complex.exp_conj]
  congr 1
  simp

private theorem conj_exp_polarLog (r φ : ℝ) :
    conj (Complex.exp (polarLog r φ)) = Complex.exp (polarLog r (-φ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [polarLog, mul_neg, neg_mul]

private theorem circularChord_polar (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    1 - anglePoint θ =
      Complex.exp (polarLog (2 * Real.sin (θ / 2)) (-((Real.pi - θ) / 2))) := by
  let φ := (Real.pi - θ) / 2
  let r := 2 * Real.sin (θ / 2)
  have hr : 0 < r := mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have hphase : anglePoint φ * (1 - anglePoint θ) = (r : ℂ) := realPhase_one θ
  have hprod : anglePoint φ * anglePoint (-φ) = 1 := by
    rw [← anglePoint_add, add_neg_cancel]
    simp [anglePoint]
  change 1 - anglePoint θ = Complex.exp (polarLog r (-φ))
  rw [exp_polarLog r (-φ) hr]
  apply mul_left_cancel₀ (a := anglePoint φ) (Complex.exp_ne_zero _)
  rw [hphase, mul_left_comm, hprod, mul_one]

/-- The conjugate pair of complex powers in the circular Jacobi density (3). -/
theorem circularJacobi_oneBody_cpow (δ : ℂ) (θ : ℝ)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Complex.cpow (1 - anglePoint (-θ)) δ * Complex.cpow (1 - anglePoint θ) (conj δ) =
      (((2 * Real.sin (θ / 2)) ^ (2 * δ.re) *
        Real.exp (δ.im * (θ - Real.pi)) : ℝ) : ℂ) := by
  let φ := (Real.pi - θ) / 2
  let r := 2 * Real.sin (θ / 2)
  have hr : 0 < r := mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have hφ : -Real.pi < φ ∧ φ < Real.pi := by
    dsimp [φ]
    constructor <;> linarith [Real.pi_pos, hθ.1, hθ.2]
  have hpos : 1 - anglePoint θ = Complex.exp (polarLog r (-φ)) := circularChord_polar θ hθ
  have hneg : 1 - anglePoint (-θ) = Complex.exp (polarLog r φ) := by
    simpa only [map_sub, map_one, conj_anglePoint, conj_exp_polarLog, neg_neg] using
      congrArg (starRingEnd ℂ) hpos
  rw [hneg, hpos, cpow_polarPair r φ δ hr hφ]
  rw [show -2 * δ.im * φ = δ.im * (θ - Real.pi) by dsimp [φ]; ring]

private theorem lineFactor_polar (x : ℝ) :
    1 + Complex.I * (x : ℂ) =
      Complex.exp (polarLog (Real.sqrt (1 + x ^ (2 : ℕ))) (Real.arctan x)) := by
  let r := Real.sqrt (1 + x ^ (2 : ℕ))
  have hr : 0 < r := by dsimp [r]; positivity
  rw [exp_polarLog _ _ hr, anglePoint,
    show Complex.I * (Real.arctan x : ℂ) = (Real.arctan x : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Real.cos_arctan, Real.sin_arctan] <;>
    field_simp [show Real.sqrt (1 + x ^ (2 : ℕ)) ≠ 0 from hr.ne'] <;> rfl

/-- The conjugate pair of complex powers in the Hua–Pickrell density (8).
Here `u` is the real dimension-dependent shift. -/
theorem huaPickrell_oneBody_cpow (τ : ℂ) (u x : ℝ) :
    Complex.cpow (1 + Complex.I * (x : ℂ)) (-τ - (u : ℂ)) *
        Complex.cpow (1 - Complex.I * (x : ℂ)) (-conj τ - (u : ℂ)) =
      (((1 + x ^ (2 : ℕ)) ^ (-τ.re - u) * Real.exp (2 * τ.im * Real.arctan x) : ℝ) : ℂ) := by
  let z := -τ - (u : ℂ)
  let r := Real.sqrt (1 + x ^ (2 : ℕ))
  have hconj : conj z = -conj τ - (u : ℂ) := by simp [z]
  have hr : 0 < r := by dsimp [r]; positivity
  have hφ : -Real.pi < Real.arctan x ∧ Real.arctan x < Real.pi := by
    constructor <;> linarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x]
  have hneg : 1 - Complex.I * (x : ℂ) = Complex.exp (polarLog r (-Real.arctan x)) := by
    simpa [r, sub_eq_add_neg, mul_neg, Real.arctan_neg] using lineFactor_polar (-x)
  rw [lineFactor_polar, hneg, ← hconj, cpow_polarPair r (Real.arctan x) z hr hφ]
  have hrpow : r ^ (2 * z.re) = (1 + x ^ (2 : ℕ)) ^ (-τ.re - u) := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + x ^ (2 : ℕ))]
    congr 1
    simp [z]
  rw [hrpow, show -2 * z.im * Real.arctan x = 2 * τ.im * Real.arctan x by simp [z]]

/-- The real circular Jacobi weight agrees on the angle box with (3). -/
theorem circularJacobiWeight_eq_cpow {N : ℕ} (β : ℝ) (δ : ℂ) (θ : Tuple N)
    (hθ : θ ∈ circleBox N) :
    (circularJacobiWeight β δ θ : ℂ) =
      ((∏ p ∈ pairs N, ‖anglePoint (θ p.1) - anglePoint (θ p.2)‖ ^ β : ℝ) : ℂ) *
        ∏ j, Complex.cpow (1 - anglePoint (-θ j)) δ * Complex.cpow (1 - anglePoint (θ j)) (conj δ) := by
  simp only [circularJacobiWeight, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simpa only [Complex.ofReal_mul] using (circularJacobi_oneBody_cpow δ (θ j) (hθ j)).symm

/-- The real Hua–Pickrell weight agrees on the line with (8). -/
theorem huaPickrellWeight_eq_cpow {N : ℕ} (β : ℝ) (τ : ℂ) (x : Tuple N) :
    (huaPickrellWeight β τ x : ℂ) =
      ((∏ p ∈ pairs N, |x p.1 - x p.2| ^ β : ℝ) : ℂ) *
        ∏ j, Complex.cpow (1 + Complex.I * (x j : ℂ))
          (-τ - ((β * ((N : ℝ) - 1) / 2 + 1 : ℝ) : ℂ)) *
          Complex.cpow (1 - Complex.I * (x j : ℂ))
            (-conj τ - ((β * ((N : ℝ) - 1) / 2 + 1 : ℝ) : ℂ)) := by
  simp only [huaPickrellWeight, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [huaPickrell_oneBody_cpow, Complex.ofReal_mul]
  rw [show -τ.re - β * ((N : ℝ) - 1) / 2 - 1 =
    -τ.re - (β * ((N : ℝ) - 1) / 2 + 1) by ring]

end

end CircJacMoments
