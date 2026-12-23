module

public import Bost.Amenable.HigsonKasparovStinespring

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "V" => E.hilbert.V
local notation "M" => stinespring F hD

local instance operatorsOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance operatorsStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def matrixForm (y : V) (g : G) (x : V) : A →ₗ[ℂ] B :=
  (((E.hilbert.innerCLM y).comp ((ContinuousLinearMap.apply ℂ V (E.act g x)).comp
    (operatorCLM E))).comp (F.map g)).toLinearMap

omit [IsTopologicalGroup G] in
theorem matrixForm_apply (y : V) (g : G) (x : V) (a : A) :
    matrixForm F y g x a = E.hilbert.inner y ((crossedValue F hD ⟨g, a⟩).val x) := rfl

def actionLinear (g : G) : A →ₗ[ℂ] A :=
  { toFun := P.obj.alg.action g
    map_add' := map_add (P.obj.alg.action g)
    map_smul' := P.obj.alg.action.map_smul g }

def singleForm (q : V × Algebraic (E := E) P) (g : G) (x : V) : A →ₗ[ℂ] B :=
  matrixForm F q.1 g x + q.2.support.sum fun l =>
    (matrixForm F (q.2 l) (l.group⁻¹ * g) x).comp
      ((LinearMap.mulLeft ℂ (P.obj.alg.action l.group⁻¹ (star l.value))).comp
        (actionLinear l.group⁻¹))

omit [IsTopologicalGroup G] in
theorem formPairing_single (q : V × Algebraic (E := E) P) (g : G) (x : V) (a : A) :
    formPairing F hD q (0, Finsupp.single ⟨g, a⟩ x) = singleForm F q g x a := by
  rw [formPairing_zero_right, evaluation_single, pairingFixed_single_right, singleForm,
    LinearMap.add_apply, LinearMap.sum_apply, matrixForm_apply F hD]
  congr 1
  have h : evaluation F hD (Finsupp.mapDomain (⟨g, a⟩ : CrossedElement P).star.mul q.2) =
      q.2.sum fun l y =>
        (crossedValue F hD ((⟨g, a⟩ : CrossedElement P).star.mul l)).val y := by
    rw [evaluation, Finsupp.lsum_apply,
      Finsupp.sum_mapDomain_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
    rfl
  rw [h]
  have h1 : E.hilbert.inner (q.2.sum fun l y =>
        (crossedValue F hD ((⟨g, a⟩ : CrossedElement P).star.mul l)).val y) x =
      q.2.support.sum fun l => E.hilbert.inner
        ((crossedValue F hD ((⟨g, a⟩ : CrossedElement P).star.mul l)).val (q.2 l)) x := by
    have h2 (s : Finset (CrossedElement P)) (f : CrossedElement P → V) :
        E.hilbert.inner (∑ l ∈ s, f l) x = ∑ l ∈ s, E.hilbert.inner (f l) x := by
      rw [← E.hilbert.inner_star]
      have h3 : E.hilbert.inner x (∑ l ∈ s, f l) = ∑ l ∈ s, E.hilbert.inner x (f l) :=
        map_sum (E.hilbert.innerLinear x) f s
      rw [h3, star_sum]
      exact Finset.sum_congr rfl fun l _ => E.hilbert.inner_star _ _
    exact h2 _ _
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h4 : ((⟨g, a⟩ : CrossedElement P).star.mul l).star =
      l.star.mul ⟨g, a⟩ := by
    rw [CrossedElement.star_mul, CrossedElement.star_star]
  rw [crossedValue_adjoint, h4]
  rfl

def kernelForm (q p : V × Algebraic (E := E) P) (g : G) : A →ₗ[ℂ] B :=
  singleForm F q g p.1 + p.2.support.sum fun k =>
    (singleForm F q (g * k.group) (p.2 k)).comp
      (LinearMap.mulRight ℂ (P.obj.alg.action g k.value))

omit [IsTopologicalGroup G] in
theorem formPairing_leftMap_eq (q p : V × Algebraic (E := E) P) (g : G) (a : A) :
    formPairing F hD q (leftMap ⟨g, a⟩ p) = kernelForm F q p g a := by
  have h : ((0 : V), Finsupp.single (⟨g, a⟩ : CrossedElement P) p.1 +
        Finsupp.mapDomain (⟨g, a⟩ : CrossedElement P).mul p.2) =
      ((0 : V), Finsupp.single (⟨g, a⟩ : CrossedElement P) p.1) +
        ∑ k ∈ p.2.support,
          ((0 : V), Finsupp.single ((⟨g, a⟩ : CrossedElement P).mul k) (p.2 k)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      exact (add_zero _).symm.trans (congrArg _ Finset.sum_const_zero.symm)
    · rw [Prod.snd_add, Prod.snd_sum]
      rfl
  rw [leftMap_apply, h, map_add, map_sum, kernelForm, LinearMap.add_apply, LinearMap.sum_apply,
    formPairing_single]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  exact formPairing_single F hD q (g * k.group) (p.2 k) (a * P.obj.alg.action g k.value)

omit [IsTopologicalGroup G] in
theorem state_eq_of_pairing {p p' : V × Algebraic (E := E) P}
    (h : ∀ q, formPairing F hD q p = formPairing F hD q p') : state F hD p = state F hD p' := by
  refine (M).eq_of_inner_eq fun m => ?_
  refine state_closed F hD (C := fun m => (M).inner m (state F hD p) =
    (M).inner m (state F hD p')) ?_ (fun q => ?_) m
  · exact isClosed_eq ((M).continuous_inner_left _) ((M).continuous_inner_left _)
  · rw [state_inner, state_inner]
    exact h q

omit [IsTopologicalGroup G] in
theorem state_left_add (g : G) (a b : A) (p : V × Algebraic (E := E) P) :
    state F hD (leftMap ⟨g, a + b⟩ p) =
      state F hD (leftMap ⟨g, a⟩ p) + state F hD (leftMap ⟨g, b⟩ p) := by
  rw [← state_add]
  refine state_eq_of_pairing F hD fun q => ?_
  rw [map_add, formPairing_leftMap_eq, formPairing_leftMap_eq, formPairing_leftMap_eq, map_add]

omit [IsTopologicalGroup G] in
theorem state_left_smul (g : G) (r : ℂ) (a : A) (p : V × Algebraic (E := E) P) :
    state F hD (leftMap ⟨g, r • a⟩ p) = r • state F hD (leftMap ⟨g, a⟩ p) := by
  rw [← state_smul]
  refine state_eq_of_pairing F hD fun q => ?_
  rw [map_smul, formPairing_leftMap_eq, formPairing_leftMap_eq, map_smul]

omit [IsTopologicalGroup G] in
theorem unit_mul (a b : A) :
    (⟨1, a⟩ : CrossedElement P).mul ⟨1, b⟩ = ⟨1, a * b⟩ := by
  unfold CrossedElement.mul
  rw [P.obj.alg.action.one_apply, one_mul]

omit [IsTopologicalGroup G] in
theorem unit_star (a : A) : (⟨1, a⟩ : CrossedElement P).star = ⟨1, star a⟩ := by
  unfold CrossedElement.star
  rw [inv_one, P.obj.alg.action.one_apply]

omit [IsTopologicalGroup G] in
theorem star_mul_self (h : CrossedElement P) : h.star.mul h =
    ⟨1, star (P.obj.alg.action h.group⁻¹ h.value) * P.obj.alg.action h.group⁻¹ h.value⟩ := by
  unfold CrossedElement.mul CrossedElement.star
  rw [inv_mul_cancel, action_star_apply]

omit [IsTopologicalGroup G] in
theorem norm_state_left (h : CrossedElement P) (p : V × Algebraic (E := E) P) :
    ‖state F hD (leftMap h p)‖ ≤ ‖h.value‖ * ‖state F hD p‖ := by
  set c : A := P.obj.alg.action h.group⁻¹ h.value with hc
  have hcn : ‖c‖ = ‖h.value‖ := P.obj.alg.action.norm_apply _ _
  obtain ⟨e, hes, hee⟩ := exists_norm_complement c
  have hstar : (⟨1, e⟩ : CrossedElement P).star = ⟨1, e⟩ := by rw [unit_star, hes]
  have hself (x y : V × Algebraic (E := E) P) :
      (M).inner (state F hD (leftMap ⟨1, e⟩ x)) (state F hD y) =
        (M).inner (state F hD x) (state F hD (leftMap ⟨1, e⟩ y)) := by
    rw [state_inner, state_inner, formPairing_leftMap, hstar]
  set x := state F hD p with hx
  set y := state F hD (leftMap ⟨1, e⟩ p) with hy
  set r : ℂ := ((‖c‖ : ℝ) : ℂ) with hr
  have hyy : (M).inner y y = (M).inner x (state F hD (leftMap ⟨1, e * e⟩ p)) := by
    rw [hy, hself, leftMap_leftMap, unit_mul]
  have hsplit : state F hD (leftMap ⟨1, e * e⟩ p) =
      (((2 * ‖c‖ : ℝ)) : ℂ) • y - state F hD (leftMap ⟨1, star c * c⟩ p) := by
    have h1 : e * e + star c * c = (((2 * ‖c‖ : ℝ)) : ℂ) • e := by
      rw [hee, sub_add_cancel]
    have h2 := state_left_add F hD 1 (e * e) (star c * c) p
    rw [h1, state_left_smul, ← hy] at h2
    exact eq_sub_of_add_eq h2.symm
  have hzz : (M).inner (state F hD (leftMap h p)) (state F hD (leftMap h p)) =
      (M).inner x (state F hD (leftMap ⟨1, star c * c⟩ p)) := by
    rw [state_inner, formPairing_leftMap, leftMap_leftMap, star_mul_self, hx, state_inner]
  have hyx : (M).inner y x = (M).inner x y := by rw [hy, hx, hself]
  have hsq : IsHSq (((‖c‖ ^ 2 : ℝ) : ℂ) • (M).inner x x -
      (M).inner (state F hD (leftMap h p)) (state F hD (leftMap h p))) := by
    have h1 := (M).inner_positive (r • x - y)
    have h2 : (M).inner (r • x - y) (r • x - y) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) • (M).inner x x -
          (M).inner x (state F hD (leftMap ⟨1, star c * c⟩ p)) := by
      have hsub (u w z : (stinespring F hD).V) :
          (M).inner u (w - z) = (M).inner u w - (M).inner u z :=
        map_sub ((M).innerLinear u) w z
      have hsmul (u w : (stinespring F hD).V) (t : ℂ) :
          (M).inner u (t • w) = t • (M).inner u w := (M).inner_smul t u w
      have hl (u w z : (stinespring F hD).V) :
          (M).inner (u - w) z = (M).inner u z - (M).inner w z := by
        rw [← (M).inner_star, hsub, star_sub, (M).inner_star, (M).inner_star]
      have hls (u z : (stinespring F hD).V) : (M).inner (r • u) z = r • (M).inner u z := by
        rw [← (M).inner_star, hsmul, star_smul, (M).inner_star, hr, Complex.star_def,
          Complex.conj_ofReal]
      rw [hl, hsub, hsub, hls, hls, hsmul, hsmul, hyx, hyy, hsplit, hsub, hsmul, smul_smul]
      have h3 : r * r = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [hr, pow_two, Complex.ofReal_mul]
      have h4 : (((2 * ‖c‖ : ℝ)) : ℂ) = r + r := by rw [hr, two_mul, Complex.ofReal_add]
      rw [h3, h4, add_smul]
      abel
    rw [hzz, ← h2]
    exact h1
  have h3 := IsHSq.norm_le ((M).inner_positive _) hsq
  rw [(M).inner_norm, norm_smul, (M).inner_norm, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, hcn] at h3
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3

omit [IsTopologicalGroup G] in
theorem exists_leftOperator (h : CrossedElement P) :
    ∃ T : (stinespring F hD).V →L[ℂ] (stinespring F hD).V,
      ∀ p, T (state F hD p) = state F hD (leftMap h p) :=
  exists_state_extension F hD ((stinespringData F hD).embed.comp (leftMap h)) ‖h.value‖
    (norm_state_left F hD h)

def leftValue (h : CrossedElement P) :
    (stinespring F hD).V →L[ℂ] (stinespring F hD).V := (exists_leftOperator F hD h).choose

omit [IsTopologicalGroup G] in
theorem leftValue_state (h : CrossedElement P) (p : V × Algebraic (E := E) P) :
    leftValue F hD h (state F hD p) = state F hD (leftMap h p) :=
  (exists_leftOperator F hD h).choose_spec p

omit [IsTopologicalGroup G] in
theorem leftValue_adjoint (h : CrossedElement P) :
    (M).IsAdjoint (leftValue F hD h) (leftValue F hD h.star) := by
  intro m n
  refine state_closed F hD (C := fun m => (M).inner (leftValue F hD h m) n =
    (M).inner m (leftValue F hD h.star n)) ?_ (fun p => ?_) m
  · exact isClosed_eq (((M).continuous_inner_left n).comp (leftValue F hD h).continuous)
      ((M).continuous_inner_left _)
  refine state_closed F hD (C := fun n => (M).inner (leftValue F hD h (state F hD p)) n =
    (M).inner (state F hD p) (leftValue F hD h.star n)) ?_ (fun q => ?_) n
  · exact isClosed_eq ((M).innerCLM _).continuous
      (((M).innerCLM _).continuous.comp (leftValue F hD h.star).continuous)
  rw [leftValue_state, leftValue_state, state_inner, state_inner, formPairing_leftMap]

def leftAdjointable (h : CrossedElement P) : (stinespring F hD).adjointable :=
  ⟨leftValue F hD h, leftValue F hD h.star, leftValue_adjoint F hD h⟩

omit [IsTopologicalGroup G] in
theorem leftAdjointable_star (h : CrossedElement P) :
    star (leftAdjointable F hD h) = leftAdjointable F hD h.star :=
  Subtype.ext (((M).isAdjoint_star (leftAdjointable F hD h)).unique (leftValue_adjoint F hD h))

omit [IsTopologicalGroup G] in
theorem leftAdjointable_mul (h k : CrossedElement P) :
    leftAdjointable F hD h * leftAdjointable F hD k = leftAdjointable F hD (h.mul k) := by
  refine Subtype.ext (state_ext F hD fun p => ?_)
  change leftValue F hD h (leftValue F hD k (state F hD p)) =
    leftValue F hD (h.mul k) (state F hD p)
  rw [leftValue_state, leftValue_state, leftValue_state, leftMap_leftMap]

def leftLinear (g : G) : A →ₗ[ℂ] (stinespring F hD).adjointable where
  toFun a := leftAdjointable F hD ⟨g, a⟩
  map_add' a b := by
    refine Subtype.ext (state_ext F hD fun p => ?_)
    change leftValue F hD ⟨g, a + b⟩ (state F hD p) =
      leftValue F hD ⟨g, a⟩ (state F hD p) + leftValue F hD ⟨g, b⟩ (state F hD p)
    rw [leftValue_state, leftValue_state, leftValue_state, state_left_add]
  map_smul' r a := by
    refine Subtype.ext (state_ext F hD fun p => ?_)
    change leftValue F hD ⟨g, r • a⟩ (state F hD p) = r • leftValue F hD ⟨g, a⟩ (state F hD p)
    rw [leftValue_state, leftValue_state, state_left_smul]

def leftHom : A →⋆ₙₐ[ℂ] (stinespring F hD).adjointable where
  toFun a := leftAdjointable F hD ⟨1, a⟩
  map_zero' := map_zero (leftLinear F hD 1)
  map_add' := map_add (leftLinear F hD 1)
  map_smul' r a := map_smul (leftLinear F hD 1) r a
  map_mul' a b := by
    change leftAdjointable F hD ⟨1, a * b⟩ =
      leftAdjointable F hD ⟨1, a⟩ * leftAdjointable F hD ⟨1, b⟩
    rw [leftAdjointable_mul, unit_mul]
  map_star' a := by
    change leftAdjointable F hD ⟨1, star a⟩ = star (leftAdjointable F hD ⟨1, a⟩)
    rw [leftAdjointable_star, unit_star]

end Bost.Amenable.HigsonKasparov.ProperExtension
