module

public import CBetaE.CircularCauchyAverage
public import CircJacMoments.JackNormalizedLowering
public import CircJacMoments.JackSquarefree
public import CircJacMoments.Proposition22
public import Mathlib.Algebra.MvPolynomial.Funext

/-! The finite circular average that produces the translated rectangular Jack
polynomial used in Forrester v1 (2.49). The common half-turn of the angular
variables puts the insertion at `1` in the Jack variables. The scalar
Jacobians and angular density factors cancel by evaluating the constant term. -/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped BigOperators ENNReal

namespace CircJacMoments

noncomputable section

/-- The monic Jack polynomial for the rectangle `(N^s)` in `2s` variables,
expanded around the all-ones tuple. Here `θ = β / 2`. -/
def translatedRectangularJack (N s : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    MvPolynomial (Fin (2 * s)) ℂ :=
  eval₂Hom (C.comp Complex.ofRealHom) (fun j => 1 + X j)
    (CBetaE.jackPolynomial θ⁻¹ (inv_pos.mpr hθ) (CBetaE.rectangularSignature N s))

theorem eval_translatedRectangularJack (N s : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (y : Fin (2 * s) → ℂ) :
    eval y (translatedRectangularJack N s hθ) =
      CBetaE.jackEvaluation θ⁻¹ (inv_pos.mpr hθ)
        (CBetaE.rectangularSignature N s) (fun j => 1 + y j) := by
  unfold translatedRectangularJack
  rw [coe_eval₂Hom, eval_eval₂]
  have hcast : (eval y).comp (C.comp Complex.ofRealHom) = Complex.ofRealHom := by
    apply RingHom.ext
    intro x
    simp
  simp only [hcast, map_add, map_one, eval_X]
  exact CBetaE.eval₂_jackPolynomial _ _ _ _

private def evalContinuous {T : Type*} [TopologicalSpace T] (t : T) : C(T, ℂ) →+* ℂ :=
  (Pi.evalRingHom (fun _ : T => ℂ) t).comp ContinuousMap.coeFnRingHom

/-- Integrate the finitely many continuous coefficients before evaluating the polynomial. -/
private def integratePolynomial {ι T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    (μ : Measure T) (p : MvPolynomial ι C(T, ℂ)) : MvPolynomial ι ℂ :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.mapRange (fun c : C(T, ℂ) => ∫ t, c t ∂μ) (by simp) (AddMonoidAlgebra.coeff p)

private theorem coeff_integratePolynomial {ι T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    (μ : Measure T) (p : MvPolynomial ι C(T, ℂ)) (a : ι →₀ ℕ) :
    (integratePolynomial μ p).coeff a = ∫ t, (p.coeff a) t ∂μ := by
  rfl

private theorem eval_integratePolynomial {ι T : Type*} [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    (p : MvPolynomial ι C(T, ℂ)) (y : ι → ℂ) :
    eval y (integratePolynomial μ p) = ∫ t, eval₂ (evalContinuous t) y p ∂μ := by
  classical
  have hsupport : (integratePolynomial μ p).support ⊆ p.support := by
    intro a ha
    by_contra hna
    have hzero := notMem_support_iff.mp hna
    exact (mem_support_iff.mp ha) (by rw [coeff_integratePolynomial, hzero]; simp)
  rw [show eval y (integratePolynomial μ p) = eval₂ (RingHom.id ℂ) y (integratePolynomial μ p) from rfl,
    eval₂_eq]
  rw [Finset.sum_subset hsupport (fun a _ ha => by simp [notMem_support_iff.mp ha])]
  simp_rw [coeff_integratePolynomial, RingHom.id_apply, eval₂_eq (evalContinuous _), evalContinuous]
  rw [integral_finsetSum]
  · simp only [RingHom.comp_apply, ContinuousMap.coeFnRingHom_apply, Pi.evalRingHom_apply,
      integral_mul_const]
  · intro a _
    apply Integrable.mul_const
    exact (p.coeff a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private abbrev CircularTuple (N : ℕ) := Fin N → CBetaE.Angle

private def unitPointMap {N : ℕ} (i : Fin N) : C(CircularTuple N, ℂ) :=
  ⟨fun t => CBetaE.unitPoint (t i), CBetaE.continuous_unitPoint.comp (continuous_apply i)⟩

private def densityMap (N : ℕ) {θ : ℝ} (hθ : 0 < θ) : C(CircularTuple N, ℂ) :=
  ⟨fun t => (CBetaE.cbetaDensity (2 * θ) (by positivity) t : ℂ),
    Complex.continuous_ofReal.comp (CBetaE.continuous_cbetaDensity (by positivity))⟩

private def circularProbe (N s : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    MvPolynomial (Fin (2 * s)) C(CircularTuple N, ℂ) :=
  C (densityMap N hθ * (∏ i : Fin N, unitPointMap i) ^ s) *
    ∏ i : Fin N, ∏ j : Fin (2 * s), (1 + C (star (unitPointMap i)) * (1 + X j))

private theorem integrate_circularProbe (N s : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    integratePolynomial (CBetaE.torusMeasure N) (circularProbe N s hθ) =
      translatedRectangularJack N s hθ := by
  apply MvPolynomial.funext
  intro y
  rw [eval_integratePolynomial, eval_translatedRectangularJack]
  convert CBetaE.integral_dualCauchy_circular hθ s (fun j => 1 + y j) using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [circularProbe, eval₂_mul, eval₂_C, eval₂_prod, eval₂_add,
      eval₂_one, eval₂_X, evalContinuous, RingHom.comp_apply, ContinuousMap.coeFnRingHom_apply,
      Pi.evalRingHom_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ContinuousMap.prod_apply, ContinuousMap.star_apply, unitPointMap, densityMap,
      ContinuousMap.coe_mk]

private def turns (u : ℝ) : ℝ := u / (2 * Real.pi)

private def shiftedAngle (u : ℝ) : CBetaE.Angle :=
  (turns u : CBetaE.Angle) + ((1 / 2 : ℝ) : CBetaE.Angle)

private def shiftedTorus {N : ℕ} (u : Tuple N) : CircularTuple N :=
  fun j => shiftedAngle (u j)

private theorem measurable_shiftedAngle : Measurable shiftedAngle := by
  unfold shiftedAngle turns
  fun_prop

private theorem measurable_shiftedTorus (N : ℕ) : Measurable (shiftedTorus (N := N)) :=
  Measurable.of_eval fun j => measurable_shiftedAngle.comp (measurable_pi_apply j)

private theorem map_turns :
    Measure.map turns (volume.restrict (Set.Ioo 0 (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Set.Ioo 0 1) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpre : turns ⁻¹' Set.Ioo 0 1 = Set.Ioo 0 (2 * Real.pi) := by
    ext u
    simp [turns, div_pos_iff_of_pos_right hpi, div_lt_iff₀ hpi]
  have hmeas : Measurable turns := by unfold turns; fun_prop
  rw [← hpre, ← Measure.restrict_map hmeas measurableSet_Ioo]
  have hmap : Measure.map turns volume = ENNReal.ofReal (2 * Real.pi) • volume := by
    unfold turns
    simpa [div_eq_mul_inv, abs_of_pos hpi] using
      (Real.map_volume_mul_right (inv_ne_zero hpi.ne'))
  rw [hmap, Measure.restrict_smul]

private theorem map_shiftedAngle :
    Measure.map shiftedAngle (volume.restrict (Set.Ioo 0 (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) • CBetaE.angleMeasure := by
  have ht : Measurable turns := by unfold turns; fun_prop
  have hcoe : Measurable ((↑) : ℝ → CBetaE.Angle) := by fun_prop
  have hcoemap : Measure.map ((↑) : ℝ → CBetaE.Angle)
      (volume.restrict (Set.Ioo 0 1)) = CBetaE.angleMeasure := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    simpa [AddCircle.volume_eq_smul_haarAddCircle, CBetaE.angleMeasure] using
      (AddCircle.measurePreserving_mk 1 (0 : ℝ)).map_eq
  let a : CBetaE.Angle := ((1 / 2 : ℝ) : CBetaE.Angle)
  have hshift : MeasurePreserving (fun t : CBetaE.Angle => t + a)
      CBetaE.angleMeasure CBetaE.angleMeasure := measurePreserving_add_right CBetaE.angleMeasure a
  change Measure.map ((fun t : CBetaE.Angle => t + a) ∘ ((↑) : ℝ → CBetaE.Angle) ∘ turns) _ = _
  rw [← Measure.map_map hshift.measurable (hcoe.comp ht), ← Measure.map_map hcoe ht,
    map_turns, Measure.map_smul _ hcoe.aemeasurable, hcoemap,
    Measure.map_smul _ hshift.measurable.aemeasurable, hshift.map_eq]

private theorem map_shiftedTorus (N : ℕ) :
    Measure.map (shiftedTorus (N := N)) (volume.restrict (circleBox N)) =
      ENNReal.ofReal (2 * Real.pi) ^ N • CBetaE.torusMeasure N := by
  have hbox : circleBox N = Set.univ.pi (fun _ : Fin N => Set.Ioo 0 (2 * Real.pi)) := by
    ext u
    simp [circleBox]
  have : ∀ i : Fin N, IsFiniteMeasure
      (Measure.map shiftedAngle (volume.restrict (Set.Ioo 0 (2 * Real.pi)))) := fun _ =>
    ⟨by rw [map_shiftedAngle, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact ENNReal.ofReal_lt_top⟩
  change Measure.map (shiftedTorus (N := N)) ((Measure.pi fun _ : Fin N => volume).restrict _) = _
  rw [hbox, Measure.restrict_pi_pi]
  unfold shiftedTorus
  rw [Measure.pi_map_pi (fun _ => measurable_shiftedAngle.aemeasurable)]
  simp only [map_shiftedAngle]
  have : ∀ i : Fin N, IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi) • CBetaE.angleMeasure) :=
    fun _ => ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
                 exact ENNReal.ofReal_lt_top⟩
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, CBetaE.torusMeasure, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem unitPoint_shiftedAngle (u : ℝ) :
    CBetaE.unitPoint (shiftedAngle u) = -anglePoint u := by
  unfold CBetaE.unitPoint shiftedAngle
  rw [← AddCircle.coe_add, fourier_coe_apply]
  have hphase : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) *
      ((turns u + 1 / 2 : ℝ) : ℂ) / (1 : ℝ) =
      Complex.I * (u : ℂ) + (Real.pi : ℂ) * Complex.I := by
    push_cast
    unfold turns
    push_cast
    field_simp [Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hphase, Complex.exp_add, Complex.exp_pi_mul_I]
  simp [anglePoint]

private theorem shiftedAngle_probe (u : ℝ) (hu : u ∈ Set.Ioo 0 (2 * Real.pi)) :
    let z := CBetaE.unitPoint (shiftedAngle u)
    1 + star z ≠ 0 ∧
      z * (1 + star z) ^ 2 = ((2 * Real.sin (u / 2)) ^ (2 : ℕ) : ℝ) ∧
      star z / (1 + star z) = (1 - Complex.I * (cayleyCoordinate u : ℂ)) / 2 := by
  let z := CBetaE.unitPoint (shiftedAngle u)
  let c : ℝ := 2 * Real.sin (u / 2)
  have hs : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hz : z = -anglePoint u := unitPoint_shiftedAngle u
  have hnorm : ‖1 + z‖ = c := by
    rw [hz, ← sub_eq_add_neg, norm_sub_rev]
    unfold anglePoint c
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hs)]
  have hnormStar : ‖1 + star z‖ = c := by
    calc
      _ = ‖star (1 + z)‖ := by rw [star_add, star_one]
      _ = ‖1 + z‖ := norm_star _
      _ = c := hnorm
  have hden : 1 + star z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnormStar
    exact hc.ne' hnormStar.symm
  have hden' : 1 + z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact hc.ne' hnorm.symm
  have hunit : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, CBetaE.norm_unitPoint]
    norm_num
  have hfactor : z * (1 + star z) ^ 2 = ((c ^ 2 : ℝ) : ℂ) := by
    have hconj := Complex.mul_conj (1 + star z)
    rw [Complex.normSq_eq_norm_sq, hnormStar] at hconj
    change (1 + star z) * star (1 + star z) = ((c ^ 2 : ℝ) : ℂ) at hconj
    rw [star_add, star_one, star_star] at hconj
    have hza : z * (1 + star z) = 1 + z := by rw [mul_add, mul_one, hunit, add_comm]
    calc
      _ = (z * (1 + star z)) * (1 + star z) := by ring
      _ = (1 + z) * (1 + star z) := by rw [hza]
      _ = _ := by rw [mul_comm]; exact hconj
  have halgebra : star z / (1 + star z) = 1 / (1 + z) := by
    apply (div_eq_div_iff hden hden').2
    rw [mul_add, mul_one, mul_comm (star z) z, hunit, one_mul, add_comm]
  have hphase : anglePoint ((Real.pi - u) / 2) =
      (Real.sin (u / 2) : ℂ) + Complex.I * (Real.cos (u / 2) : ℂ) := by
    rw [show (Real.pi - u) / 2 = Real.pi / 2 + -(u / 2) by ring, anglePoint_add]
    have hI : anglePoint (Real.pi / 2) = Complex.I := by
      unfold anglePoint
      push_cast
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    rw [hI, anglePoint, mul_comm Complex.I (((-(u / 2) : ℝ) : ℂ)),
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    calc
      _ = (Complex.I * Complex.I) * (-(Real.sin (u / 2) : ℂ)) +
          Complex.I * (Real.cos (u / 2) : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  refine ⟨hden, hfactor, ?_⟩
  rw [halgebra]
  calc
    _ = anglePoint ((Real.pi - u) / 2) / (c : ℂ) := by
      apply (div_eq_div_iff hden' hcC).2
      simpa [hz, c, sub_eq_add_neg] using (realPhase_one u).symm
    _ = _ := by
      rw [hphase, cayleyCoordinate]
      unfold c
      push_cast
      have hsC : Complex.sin ((u : ℂ) / 2) ≠ 0 := by exact_mod_cast hs.ne'
      field_simp [hsC]
      ring

private theorem coeff_mul_disjoint_variables {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {U V : Finset ι} (hUV : Disjoint U V) {p q : MvPolynomial ι R}
    (hp : p.vars ⊆ U) (hq : q.vars ⊆ V) {a b : ι →₀ ℕ}
    (ha : a.support ⊆ U) (hb : b.support ⊆ V) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single_of_mem (a, b) (by simp) ?_
  intro d hd hne
  by_cases hd₁ : d.1 ∈ p.support
  · by_cases hd₂ : d.2 ∈ q.support
    · exfalso
      have hsum := Finset.mem_antidiagonal.mp hd
      have hde : d.1 = a := by
        ext i
        by_cases hi : i ∈ U
        · have hi' : i ∉ V := fun hs => (Finset.disjoint_left.mp hUV) hi hs
          have hzeroB : b i = 0 := Finsupp.notMem_support_iff.mp (fun hj => hi' (hb hj))
          have hzeroD : d.2 i = 0 := Finsupp.notMem_support_iff.mp fun hj =>
            hi' (hq ((mem_vars_iff_mem_support i).mpr ⟨d.2, hd₂, hj⟩))
          have he := DFunLike.congr_fun hsum i
          simpa [Finsupp.add_apply, hzeroB, hzeroD] using he
        · have hzeroA : a i = 0 := Finsupp.notMem_support_iff.mp (fun hj => hi (ha hj))
          have hzeroD : d.1 i = 0 := Finsupp.notMem_support_iff.mp fun hj =>
            hi (hp ((mem_vars_iff_mem_support i).mpr ⟨d.1, hd₁, hj⟩))
          exact hzeroD.trans hzeroA.symm
      rw [hde] at hsum
      exact hne (Prod.ext hde (add_left_cancel hsum))
    · simp [notMem_support_iff.mp hd₂]
  · simp [notMem_support_iff.mp hd₁]

private theorem coeff_prod_separate_variables {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (T : Finset ι) (P : ι → MvPolynomial ι R) (hP : ∀ i, (P i).vars ⊆ {i}) (d : ι → ℕ) :
    (∏ i ∈ T, P i).coeff (∑ i ∈ T, Finsupp.single i (d i)) =
      ∏ i ∈ T, (P i).coeff (Finsupp.single i (d i)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hVars : (∏ i ∈ T, P i).vars ⊆ T := by
      refine (vars_prod P).trans ?_
      intro x hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      have hxi := Finset.mem_singleton.mp (hP i hx)
      simpa [hxi] using hi
    have hSupp : (∑ i ∈ T, Finsupp.single i (d i)).support ⊆ T := by
      intro i hi
      by_contra hni
      exact (Finsupp.mem_support_iff.mp hi) (by
        simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hni])
    rw [coeff_mul_disjoint_variables (Finset.disjoint_singleton_left.mpr hj) (hP j) hVars
      Finsupp.support_single_subset hSupp, ih]

private theorem coeff_prod_one_add_X {ι J R : Type*} [CommSemiring R]
    (T : Finset J) (r : J → R) (j : ι) :
    (∏ i ∈ T, (1 + C (r i) * X j)).coeff (Finsupp.single j 1) = ∑ i ∈ T, r i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [MvPolynomial.coeff_one, eq_comm]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_mul, one_mul]
    change coeffAddMonoidHom (Finsupp.single j 1) (_ + _) = _
    rw [map_add]
    change (∏ k ∈ T, (1 + C (r k) * X j)).coeff (Finsupp.single j 1) +
      ((C (r i) * X j) * ∏ k ∈ T, (1 + C (r k) * X j)).coeff (Finsupp.single j 1) = _
    rw [ih, mul_assoc, coeff_C_mul, mul_comm (X j),
      show (Finsupp.single j 1 : ι →₀ ℕ) = 0 + Finsupp.single j 1 by simp, coeff_mul_X,
      ← constantCoeff_eq]
    simp [map_prod, add_comm]

private theorem cbetaDensity_shiftedTorus {N : ℕ} (u : Tuple N) {β : ℝ} (hβ : 0 < β) :
    CBetaE.cbetaDensity β hβ (shiftedTorus u) = CBetaE.cbetaNormalization N β *
      ∏ p ∈ pairs N, ‖anglePoint (u p.1) - anglePoint (u p.2)‖ ^ β := by
  unfold CBetaE.cbetaDensity pairs shiftedTorus
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij, unitPoint_shiftedAngle, unitPoint_shiftedAngle,
      neg_sub_neg, norm_sub_rev]
  · simp [hij]

private theorem circularProbe_shiftedTorus_coeff {N s : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (A : Finset (Fin (2 * s))) (u : Tuple N) (hu : u ∈ circleBox N) :
    ((circularProbe N s hθ).coeff (jackSquarefreeExponent A)) (shiftedTorus u) =
      ((CBetaE.cbetaNormalization N (2 * θ) * circularJacobiWeight (2 * θ) (s : ℂ) u : ℝ) : ℂ) *
        (((N : ℂ) - Complex.I * (trace (cayleyCoordinates u) : ℂ)) / 2) ^ A.card := by
  classical
  let z (i : Fin N) := CBetaE.unitPoint (shiftedAngle (u i))
  let a (i : Fin N) := 1 + star (z i)
  let b (i : Fin N) := star (z i) / a i
  let P (j : Fin (2 * s)) : MvPolynomial (Fin (2 * s)) ℂ := ∏ i : Fin N, (1 + C (b i) * X j)
  have hlocal (i : Fin N) := shiftedAngle_probe (u i) (hu i)
  have hfactor (i : Fin N) (j : Fin (2 * s)) :
      (1 + C (star (z i)) * (1 + X j) : MvPolynomial (Fin (2 * s)) ℂ) =
        C (a i) * (1 + C (b i) * X j) := by
    have hab : a i * b i = star (z i) := by
      dsimp only [b]
      field_simp [show a i ≠ 0 from (hlocal i).1]
    calc
      _ = C (a i) + C (star (z i)) * X j := by
        dsimp only [a]
        rw [mul_add, mul_one, map_add, map_one, add_assoc]
      _ = _ := by rw [mul_add, mul_one, ← mul_assoc, ← map_mul, hab]
  have hprod : (∏ i : Fin N, ∏ j : Fin (2 * s),
        (1 + C (star (z i)) * (1 + X j) : MvPolynomial (Fin (2 * s)) ℂ)) =
      C ((∏ i : Fin N, a i) ^ (2 * s)) * ∏ j : Fin (2 * s), P j := by
    rw [Finset.prod_comm]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    simp only [← map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, P]
  have hphase : (∏ i : Fin N, z i) ^ s * (∏ i : Fin N, a i) ^ (2 * s) =
      ((∏ i : Fin N, (2 * Real.sin (u i / 2)) ^ (2 * s) : ℝ) : ℂ) := by
    have hz (i : Fin N) : z i * a i ^ 2 = (((2 * Real.sin (u i / 2)) ^ 2 : ℝ) : ℂ) := (hlocal i).2.1
    have hpa : (∏ i : Fin N, a i) ^ 2 = ∏ i : Fin N, a i ^ 2 :=
      (Finset.prod_pow _ _ _).symm
    calc
      _ = ((∏ i : Fin N, z i) * (∏ i : Fin N, a i) ^ 2) ^ s := by rw [mul_pow, ← pow_mul]
      _ = ∏ i : Fin N, (z i * a i ^ 2) ^ s := by rw [hpa, ← Finset.prod_mul_distrib, Finset.prod_pow]
      _ = _ := by
        change _ = Complex.ofRealHom (∏ i : Fin N, (2 * Real.sin (u i / 2)) ^ (2 * s))
        rw [map_prod]
        apply Finset.prod_congr rfl
        intro i _
        rw [hz i, ← Complex.ofReal_pow, ← pow_mul]
        rfl
  have hPoint : map (evalContinuous (shiftedTorus u)) (circularProbe N s hθ) =
      C (((CBetaE.cbetaNormalization N (2 * θ) * circularJacobiWeight (2 * θ) (s : ℂ) u : ℝ) : ℂ)) *
        ∏ j : Fin (2 * s), P j := by
    simp only [circularProbe, map_mul, map_C, map_prod, map_add, map_one, map_X, evalContinuous,
      RingHom.comp_apply, ContinuousMap.coeFnRingHom_apply, Pi.evalRingHom_apply,
      ContinuousMap.pow_apply, ContinuousMap.prod_apply,
      ContinuousMap.star_apply, unitPointMap, densityMap, ContinuousMap.coe_mk]
    rw [← map_mul C]
    change C ((CBetaE.cbetaDensity (2 * θ) (by positivity) (shiftedTorus u) : ℂ) *
      (∏ i : Fin N, z i) ^ s) *
      (∏ i : Fin N, ∏ j : Fin (2 * s), (1 + C (star (z i)) * (1 + X j))) = _
    rw [hprod, ← mul_assoc, ← map_mul, mul_assoc, hphase, cbetaDensity_shiftedTorus]
    unfold circularJacobiWeight
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, Real.exp_zero, mul_one]
    have hrpow (i : Fin N) : (2 * Real.sin (u i / 2)) ^ (2 * (s : ℝ)) =
        (2 * Real.sin (u i / 2)) ^ (2 * s) := by
      rw [show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    simp_rw [hrpow, Complex.ofReal_mul, mul_assoc]
  have hVars (j : Fin (2 * s)) : (P j).vars ⊆ {j} := by
    refine (vars_prod _).trans ?_
    intro k hk
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hk
    have hm : (C (b i) * X j : MvPolynomial (Fin (2 * s)) ℂ).vars ⊆ {j} := by
      simpa [vars_C, vars_X] using vars_mul (C (b i)) (X j)
    have ha : (1 + C (b i) * X j : MvPolynomial (Fin (2 * s)) ℂ).vars ⊆ (C (b i) * X j).vars := by
      simpa using vars_add_subset (1 : MvPolynomial (Fin (2 * s)) ℂ) (C (b i) * X j)
    exact hm (ha hi)
  have hEx : jackSquarefreeExponent A =
      ∑ j : Fin (2 * s), Finsupp.single j (if j ∈ A then 1 else 0) := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hConst (j : Fin (2 * s)) : (P j).coeff 0 = 1 := by
    rw [← constantCoeff_eq]
    simp [P, map_prod]
  have hcoeff : (∏ j : Fin (2 * s), P j).coeff (jackSquarefreeExponent A) =
      (∑ i : Fin N, b i) ^ A.card := by
    rw [hEx, coeff_prod_separate_variables Finset.univ P hVars]
    have hterm (j : Fin (2 * s)) : (P j).coeff (Finsupp.single j (if j ∈ A then 1 else 0)) =
        if j ∈ A then ∑ i : Fin N, b i else 1 := by
      by_cases hj : j ∈ A
      · simpa [hj, P] using coeff_prod_one_add_X Finset.univ b j
      · simp [hj, hConst]
    simp_rw [hterm]
    rw [← Finset.prod_filter]
    simp
  have htrace : ∑ i : Fin N, b i = ((N : ℂ) - Complex.I * (trace (cayleyCoordinates u) : ℂ)) / 2 := by
    have hb (i : Fin N) : b i = (1 - Complex.I * (cayleyCoordinate (u i) : ℂ)) / 2 := (hlocal i).2.2
    simp_rw [hb, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [trace, cayleyCoordinates, Complex.ofReal_sum]
  change (evalContinuous (shiftedTorus u)) ((circularProbe N s hθ).coeff (jackSquarefreeExponent A)) = _
  rw [← coeff_map, hPoint, coeff_C_mul, hcoeff, htrace]

private theorem integral_mul_circularJacobiWeight {N : ℕ} {β : ℝ} {τ : ℂ}
    (hfin : circularJacobiMass N β τ < ∞) (f : Tuple N → ℂ) :
    (∫ u, (circularJacobiWeight β τ u : ℂ) * f u ∂volume.restrict (circleBox N)) =
      (circularJacobiMass N β τ).toReal * (∫ u, f u ∂circularJacobiLaw N β τ) := by
  have hraw : circularJacobiMass N β τ • circularJacobiLaw N β τ = rawCircularJacobiLaw N β τ :=
    smul_normalize _ (circularJacobiMass_pos N β τ).ne' hfin.ne
  calc
    _ = ∫ u, f u ∂rawCircularJacobiLaw N β τ := by
      unfold rawCircularJacobiLaw weightedLaw
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_circularJacobiWeight β τ).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_circleBox N)] with u hu
      have hpos : 0 ≤ circularJacobiWeight β τ u := by
        unfold circularJacobiWeight
        refine mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
        exact Finset.prod_nonneg fun i _ => mul_nonneg
          (Real.rpow_nonneg (mul_nonneg zero_le_two (sin_half_pos u hu i).le) _) (Real.exp_nonneg _)
      rw [ENNReal.toReal_ofReal hpos]
      rfl
    _ = _ := by rw [← hraw, integral_smul_measure]; rfl

private theorem integerJackParameter_admissible (s : ℕ) : -(1 / 2 : ℝ) < (s : ℂ).re := by
  rw [Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) s]

private theorem coeff_translatedRectangularJack_scaled (N s : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (A : Finset (Fin (2 * s))) :
    (((2 * Real.pi) ^ N : ℝ) : ℂ) * (translatedRectangularJack N s hθ).coeff (jackSquarefreeExponent A) =
      ((CBetaE.cbetaNormalization N (2 * θ) * (circularJacobiMass N (2 * θ) (s : ℂ)).toReal : ℝ) : ℂ) *
        (∫ x, (((N : ℂ) - Complex.I * (trace x : ℂ)) / 2) ^ A.card ∂huaPickrellLaw N (2 * θ) (s : ℂ)) := by
  let f : C(CircularTuple N, ℂ) := (circularProbe N s hθ).coeff (jackSquarefreeExponent A)
  let g (x : Tuple N) : ℂ := (((N : ℂ) - Complex.I * (trace x : ℂ)) / 2) ^ A.card
  have hgm : Measurable g := by dsimp only [g]; unfold trace; fun_prop
  have hmap := integral_map (measurable_shiftedTorus N).aemeasurable
    (f.continuous.aestronglyMeasurable (μ := Measure.map (shiftedTorus (N := N))
      (volume.restrict (circleBox N))))
  rw [map_shiftedTorus, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)] at hmap
  have hCJ : (∫ u, g (cayleyCoordinates u) ∂circularJacobiLaw N (2 * θ) (s : ℂ)) =
      ∫ x, g x ∂huaPickrellLaw N (2 * θ) (s : ℂ) := by
    rw [← map_circularJacobiLaw_cayley]
    exact (integral_map (measurable_cayleyCoordinates N).aemeasurable hgm.aestronglyMeasurable).symm
  have hfin := circularJacobiMass_lt_top N (by positivity : 0 ≤ 2 * θ) (integerJackParameter_admissible s)
  calc
    _ = ∫ u, f (shiftedTorus u) ∂volume.restrict (circleBox N) := by
      rw [← integrate_circularProbe, coeff_integratePolynomial]
      exact hmap
    _ = ∫ u, ((CBetaE.cbetaNormalization N (2 * θ) *
        circularJacobiWeight (2 * θ) (s : ℂ) u : ℝ) : ℂ) * g (cayleyCoordinates u) ∂volume.restrict (circleBox N) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_circleBox N)] with u hu
      exact circularProbe_shiftedTorus_coeff hθ A u hu
    _ = _ := by
      simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul, integral_mul_circularJacobiWeight hfin, hCJ]
      rfl

/-- The finite Cayley trace moment is the squarefree coefficient on any
selected set of variables of the normalized translated rectangular Jack polynomial. -/
theorem integral_huaPickrell_affineTrace_pow_eq_rectangularJack (N s : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (A : Finset (Fin (2 * s))) :
    (∫ x, (((N : ℂ) - Complex.I * (trace x : ℂ)) / 2) ^ A.card ∂huaPickrellLaw N (2 * θ) (s : ℂ)) =
      (translatedRectangularJack N s hθ).coeff (jackSquarefreeExponent A) /
        CBetaE.jackEvaluation θ⁻¹ (inv_pos.mpr hθ) (CBetaE.rectangularSignature N s) (fun _ => 1) := by
  have hprob := isProbabilityMeasure_huaPickrellLaw N (by positivity : 0 ≤ 2 * θ)
    (integerJackParameter_admissible s)
  let D := CBetaE.jackEvaluation θ⁻¹ (inv_pos.mpr hθ) (CBetaE.rectangularSignature N s) (fun _ => 1)
  let R : ℂ := (((2 * Real.pi) ^ N : ℝ) : ℂ)
  let M := circularJacobiMass N (2 * θ) (s : ℂ)
  let K : ℂ := ((CBetaE.cbetaNormalization N (2 * θ) * M.toReal : ℝ) : ℂ)
  have hbase : (translatedRectangularJack N s hθ).coeff (jackSquarefreeExponent ∅) = D := by
    simp only [jackSquarefreeExponent, Finset.sum_empty]
    rw [← constantCoeff_eq, ← eval_zero, eval_translatedRectangularJack]
    simp [D]
  have hD : R * D = K := by
    have h := coeff_translatedRectangularJack_scaled N s hθ ∅
    rw [hbase] at h
    simpa [R, K, M] using h
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < (2 * Real.pi) ^ N).ne'
  have hK : K ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (CBetaE.cbetaNormalization_pos N (by positivity))
      (ENNReal.toReal_pos (circularJacobiMass_pos N (2 * θ) (s : ℂ)).ne'
        (circularJacobiMass_lt_top N (by positivity) (integerJackParameter_admissible s)).ne)).ne'
  have hDne : D ≠ 0 := fun hz => hK (by rw [← hD, hz, mul_zero])
  apply (eq_div_iff hDne).2
  apply mul_left_cancel₀ hR
  rw [coeff_translatedRectangularJack_scaled N s hθ A]
  change R * (_ * D) = K * _
  rw [← hD]
  ring

/-- The same finite moment, using the real Jack polynomial normalized at one. -/
theorem integral_huaPickrell_affineTrace_pow_eq_normalizedJackCoeff (N s : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (A : Finset (Fin (2 * s))) :
    (∫ x, (((N : ℂ) - Complex.I * (trace x : ℂ)) / 2) ^ A.card ∂huaPickrellLaw N (2 * θ) (s : ℂ)) =
      (((eval₂Hom C (fun j => 1 + X j)
        (normalizedJackPolynomial θ⁻¹ (inv_pos.mpr hθ) (CBetaE.rectangularSignature N s))).coeff
          (jackSquarefreeExponent A) : ℝ) : ℂ) := by
  let δ := θ⁻¹
  have hδ : 0 < δ := inv_pos.mpr hθ
  let top := CBetaE.rectangularSignature N s
  let translate : MvPolynomial (Fin (2 * s)) ℝ →+* MvPolynomial (Fin (2 * s)) ℝ :=
    eval₂Hom C (fun j => 1 + X j)
  let extend : MvPolynomial (Fin (2 * s)) ℝ →+* MvPolynomial (Fin (2 * s)) ℂ :=
    map Complex.ofRealHom
  have hEval : CBetaE.jackEvaluation δ hδ top (fun _ => 1) = (jackPrincipalSignature δ top : ℂ) := by
    rw [← CBetaE.eval₂_jackPolynomial δ hδ top]
    have h := map_eval Complex.ofRealHom (fun _ : Fin (2 * s) => (1 : ℝ)) (CBetaE.jackPolynomial δ hδ top)
    rw [eval_ones_jackPolynomial_eq_principal hδ top, ← eval₂_eq_eval_map] at h
    simpa [Function.comp_def] using h.symm
  have hMapC : extend.comp C = C.comp Complex.ofRealHom := by
    apply RingHom.ext
    intro x
    simp [extend]
  have hTranslate : extend (translate (CBetaE.jackPolynomial δ hδ top)) = translatedRectangularJack N s hθ := by
    unfold translate translatedRectangularJack
    rw [map_eval₂Hom, hMapC]
    simp [extend, δ, top]
  rw [integral_huaPickrell_affineTrace_pow_eq_rectangularJack N s hθ A]
  change (translatedRectangularJack N s hθ).coeff (jackSquarefreeExponent A) /
      CBetaE.jackEvaluation δ hδ top (fun _ => 1) =
    Complex.ofRealHom ((translate (normalizedJackPolynomial δ hδ top)).coeff (jackSquarefreeExponent A))
  rw [hEval, ← coeff_map]
  change _ = (extend (translate (normalizedJackPolynomial δ hδ top))).coeff (jackSquarefreeExponent A)
  have hscaled : extend (translate (normalizedJackPolynomial δ hδ top)) =
      C ((jackPrincipalSignature δ top : ℂ)⁻¹) * translatedRectangularJack N s hθ := by
    rw [normalizedJackPolynomial, map_mul, map_mul, hTranslate]
    simp [translate, extend]
  rw [hscaled, coeff_C_mul, div_eq_mul_inv, mul_comm]

end
end CircJacMoments
