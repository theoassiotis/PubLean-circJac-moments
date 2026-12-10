module

public import CircJacMoments.Characteristic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The pointwise logarithmic derivative and scalar Cayley Jacobian in
Proposition 2.2. The angle-to-line map uses the increasing branch. -/

@[expose] public section

open scoped BigOperators

namespace CircJacMoments

noncomputable section

theorem anglePoint_add (a b : ℝ) : anglePoint (a + b) = anglePoint a * anglePoint b := by
  simp only [anglePoint, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem norm_anglePoint (a : ℝ) : ‖anglePoint a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal a

private theorem anglePoint_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    anglePoint (∑ j ∈ s, a j) = ∏ j ∈ s, anglePoint (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [anglePoint]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, anglePoint_add, ih]

theorem realPhase_one (v : ℝ) :
    anglePoint ((Real.pi - v) / 2) * (1 - anglePoint v) = (2 * Real.sin (v / 2) : ℝ) := by
  let z : ℂ := ((v : ℂ) / 2) * Complex.I
  have hphase : Complex.I * (((Real.pi - v) / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I - z := by
    push_cast
    dsimp [z]
    ring
  have hv : Complex.I * (v : ℂ) = z + z := by
    dsimp [z]
    ring
  have hsin : ((2 * Real.sin (v / 2) : ℝ) : ℂ) =
      (Complex.exp (-z) - Complex.exp z) * Complex.I := by
    push_cast
    rw [Complex.two_sin]
    simp [z, neg_mul]
  simp only [anglePoint]
  rw [hphase, hv, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, Complex.exp_add, hsin,
    Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

/-- The phase-corrected expression in (1) is the real sine product. -/
theorem realPhase_characteristic {N : ℕ} (θ : Tuple N) (u : ℝ) :
    anglePoint (((N : ℝ) * (Real.pi - u) + trace θ) / 2) * circularCharacteristic θ u =
      (realCharacteristic θ u : ℂ) := by
  have hsum : ((N : ℝ) * (Real.pi - u) + trace θ) / 2 =
      ∑ j : Fin N, (Real.pi - (u - θ j)) / 2 := by
    have hangle (t : ℝ) : Real.pi - (u - t) = (Real.pi - u) + t := by ring
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hangle, trace, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, anglePoint_sum, circularCharacteristic, ← Finset.prod_mul_distrib]
  change (∏ j, anglePoint ((Real.pi - (u - θ j)) / 2) * (1 - anglePoint (u - θ j))) =
    Complex.ofRealHom (∏ j, (2 * Real.sin ((u - θ j) / 2)))
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => realPhase_one (u - θ j))

theorem abs_realCharacteristic_eq_norm {N : ℕ} (θ : Tuple N) (u : ℝ) :
    |realCharacteristic θ u| = ‖circularCharacteristic θ u‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← realPhase_characteristic, norm_mul,
    norm_anglePoint, one_mul]

def cayleyCoordinate (θ : ℝ) : ℝ := -(Real.cos (θ / 2) / Real.sin (θ / 2))

def cayleyAngle (x : ℝ) : ℝ := Real.pi + 2 * Real.arctan x

theorem cayleyCoordinate_eq_tan (θ : ℝ) :
    cayleyCoordinate θ = Real.tan (θ / 2 - Real.pi / 2) := by
  rw [cayleyCoordinate, Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub]
  simp [neg_div]

theorem cayleyCoordinate_cayleyAngle (x : ℝ) : cayleyCoordinate (cayleyAngle x) = x := by
  rw [cayleyCoordinate_eq_tan, cayleyAngle,
    show (Real.pi + 2 * Real.arctan x) / 2 - Real.pi / 2 = Real.arctan x by linarith,
    Real.tan_arctan]

theorem cayleyAngle_mem_circle (x : ℝ) : cayleyAngle x ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hlo := Real.neg_pi_div_two_lt_arctan x
  have hhi := Real.arctan_lt_pi_div_two x
  constructor <;> unfold cayleyAngle <;> linarith

theorem cayleyAngle_cayleyCoordinate (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    cayleyAngle (cayleyCoordinate θ) = θ := by
  have h : θ / 2 - Real.pi / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [cayleyAngle, cayleyCoordinate_eq_tan, Real.arctan_tan h.1 h.2]
  linarith

theorem hasDerivAt_cayleyAngle (x : ℝ) :
    HasDerivAt cayleyAngle (2 / (1 + x ^ (2 : ℕ))) x := by
  change HasDerivAt (fun y => Real.pi + 2 * Real.arctan y) _ x
  simpa only [div_eq_mul_inv, one_mul] using
    ((Real.hasDerivAt_arctan x).const_mul 2).const_add Real.pi

theorem sin_half_cayleyAngle (x : ℝ) :
    Real.sin (cayleyAngle x / 2) = 1 / Real.sqrt (1 + x ^ (2 : ℕ)) := by
  rw [show cayleyAngle x / 2 = Real.arctan x + Real.pi / 2 by
    unfold cayleyAngle
    linarith, Real.sin_add_pi_div_two, Real.cos_arctan]

private theorem norm_anglePoint_sub (a b : ℝ) :
    ‖anglePoint a - anglePoint b‖ = |2 * Real.sin ((a - b) / 2)| := by
  have h : anglePoint a = anglePoint (a - b) * anglePoint b := by
    rw [← anglePoint_add, sub_add_cancel]
  calc
    ‖anglePoint a - anglePoint b‖ = ‖(anglePoint (a - b) - 1) * anglePoint b‖ := by
      rw [h, sub_mul, one_mul]
    _ = ‖anglePoint (a - b) - 1‖ := by
      rw [norm_mul, norm_anglePoint, mul_one]
    _ = _ := by
      simpa [anglePoint, Real.norm_eq_abs] using Complex.norm_exp_I_mul_ofReal_sub_one (a - b)

/-- The pair-distance factor used in the Vandermonde transformation. -/
theorem norm_anglePoint_cayley_sub (x y : ℝ) :
    ‖anglePoint (cayleyAngle x) - anglePoint (cayleyAngle y)‖ =
      2 * |x - y| / (Real.sqrt (1 + x ^ (2 : ℕ)) * Real.sqrt (1 + y ^ (2 : ℕ))) := by
  rw [norm_anglePoint_sub, show (cayleyAngle x - cayleyAngle y) / 2 =
    Real.arctan x - Real.arctan y by
      unfold cayleyAngle
      linarith]
  have hsin : Real.sin (Real.arctan x - Real.arctan y) =
      (x - y) / (Real.sqrt (1 + x ^ (2 : ℕ)) * Real.sqrt (1 + y ^ (2 : ℕ))) := by
    have hx : Real.sqrt (1 + x ^ (2 : ℕ)) ≠ 0 := by positivity
    have hy : Real.sqrt (1 + y ^ (2 : ℕ)) ≠ 0 := by positivity
    rw [Real.sin_sub, Real.sin_arctan x, Real.sin_arctan y,
      Real.cos_arctan x, Real.cos_arctan y]
    field_simp [hx, hy]
  rw [hsin, abs_mul, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (1 + x ^ (2 : ℕ)) * Real.sqrt (1 + y ^ (2 : ℕ))),
    mul_div_assoc]

theorem sin_half_pos {N : ℕ} (θ : Tuple N) (hθ : θ ∈ circleBox N) (j : Fin N) :
    0 < Real.sin (θ j / 2) := by
  have hj := hθ j
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hj.1]) (by linarith [hj.2])

theorem realCharacteristic_zero_ne_zero {N : ℕ} (θ : Tuple N) (hθ : θ ∈ circleBox N) :
    realCharacteristic θ 0 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  simp only [zero_sub, neg_div, Real.sin_neg]
  exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (sin_half_pos θ hθ j).ne')

theorem realCharacteristic_logDerivative {N : ℕ} (θ : Tuple N)
    (hθ : θ ∈ circleBox N) :
    deriv (realCharacteristic θ) 0 / realCharacteristic θ 0 =
      trace (fun j => cayleyCoordinate (θ j)) / 2 := by
  let f : Fin N → ℝ → ℝ := fun j u => 2 * Real.sin ((u - θ j) / 2)
  let d : Fin N → ℝ := fun j => Real.cos (θ j / 2)
  have hsin (j : Fin N) : Real.sin (θ j / 2) ≠ 0 := (sin_half_pos θ hθ j).ne'
  have hf (j : Fin N) : f j 0 ≠ 0 := by
    simpa [f, neg_div] using mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (neg_ne_zero.mpr (hsin j))
  have hd (j : Fin N) : HasDerivAt (f j) (d j) 0 := by
    have hlin : HasDerivAt (fun u : ℝ => (u - θ j) / 2) (1 / 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).sub_const (θ j)).div_const 2
    convert ((Real.hasDerivAt_sin ((0 - θ j) / 2)).comp 0 hlin).const_mul 2 using 1 <;>
      simp [d, f, neg_div]
    ring
  change logDeriv (fun u => ∏ j, f j u) 0 =
    trace (fun j => cayleyCoordinate (θ j)) / 2
  rw [logDeriv_fun_prod (fun j _ => hf j) (fun j _ => (hd j).differentiableAt)]
  simp only [logDeriv_apply, trace, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hd j).deriv]
  simp only [d, f, zero_sub, neg_div, Real.sin_neg, cayleyCoordinate]
  field_simp [hsin j]

end

end CircJacMoments
