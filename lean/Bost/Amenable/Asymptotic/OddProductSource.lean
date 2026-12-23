module

public import Bost.Amenable.Asymptotic.OddKK
public import Bost.KK.External.TensorObject

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)
  (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A)
  (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddSourceCoefficientA : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddSourceCoefficientB : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

structure SelfIdentification : Prop where
  inner (e f : x.target.module.hilbert.V) :
    x.target.module.hilbert.inner e f = star (κ e) * κ f
  right (a : A.alg.carrier) (e : x.target.module.hilbert.V) :
    κ (x.target.module.hilbert.right a e) = κ e * a
  act (g : G) (e : x.target.module.hilbert.V) :
    κ (x.target.module.act g e) = A.alg.action g (κ e)
  unital (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) (e : x.target.module.hilbert.V) :
    (x.representation a).val e = (Obj.unitDown (G := G) a : ℂ) • e

structure EssentialRepresentation : Prop where
  dense : Dense (Submodule.span ℂ (Set.range fun p : A.alg.carrier × E.module.hilbert.V =>
    (π p.1).val p.2) : Set E.module.hilbert.V)
  equivariant (g : G) (a : A.alg.carrier) :
    E.module.translate g (π a) = π (A.alg.action g a)

def Lifts (S : x.target.module.hilbert.adjointable) (S' : E.module.hilbert.adjointable) : Prop :=
  ∀ (e : x.target.module.hilbert.V) (v : E.module.hilbert.V),
    S'.val ((π (κ e)).val v) = (π (κ (S.val e))).val v

def leftElement (S : x.target.module.hilbert.adjointable) :
    A.alg.carrier →L[ℂ] A.alg.carrier :=
  (κ : x.target.module.hilbert.V →L[ℂ] A.alg.carrier).comp
    (S.val.comp (κ.symm : A.alg.carrier →L[ℂ] x.target.module.hilbert.V))

theorem leftElement_apply (S : x.target.module.hilbert.adjointable) (a : A.alg.carrier) :
    leftElement x κ S a = κ (S.val (κ.symm a)) := rfl

variable {E π x κ}

theorem Lifts.apply {S : x.target.module.hilbert.adjointable} {S' : E.module.hilbert.adjointable}
    (h : Lifts E π x κ S S') (a : A.alg.carrier) (v : E.module.hilbert.V) :
    S'.val ((π a).val v) = (π (leftElement x κ S a)).val v := by
  have e := h (κ.symm a) v
  rwa [κ.apply_symm_apply] at e

theorem Lifts.mul_eq {S : x.target.module.hilbert.adjointable} {S' : E.module.hilbert.adjointable}
    (h : Lifts E π x κ S S') (a : A.alg.carrier) : S' * π a = π (leftElement x κ S a) :=
  Subtype.ext (ContinuousLinearMap.ext fun v => h.apply a v)

theorem EssentialRepresentation.ext (hπ : EssentialRepresentation E π)
    {S S' : E.module.hilbert.V →L[ℂ] E.module.hilbert.V}
    (h : ∀ a v, S ((π a).val v) = S' ((π a).val v)) : S = S' := by
  have hle : Set.EqOn S S' (Submodule.span ℂ (Set.range fun p :
      A.alg.carrier × E.module.hilbert.V => (π p.1).val p.2) : Set E.module.hilbert.V) :=
    LinearMap.eqOn_span (f := S.toLinearMap) (g := S'.toLinearMap)
      (by
        rintro _ ⟨⟨a, v⟩, rfl⟩
        exact h a v)
  exact ContinuousLinearMap.coeFn_injective (Continuous.ext_on hπ.dense S.continuous S'.continuous hle)

theorem lifts_one : Lifts E π x κ 1 1 := fun _ _ => rfl

theorem Lifts.add {S T : x.target.module.hilbert.adjointable}
    {S' T' : E.module.hilbert.adjointable} (h : Lifts E π x κ S S') (k : Lifts E π x κ T T') :
    Lifts E π x κ (S + T) (S' + T') := fun e v => by
  change S'.val ((π (κ e)).val v) + T'.val ((π (κ e)).val v) =
    (π (κ (S.val e + T.val e))).val v
  rw [h e v, k e v, map_add κ, map_add π]
  rfl

theorem Lifts.sub {S T : x.target.module.hilbert.adjointable}
    {S' T' : E.module.hilbert.adjointable} (h : Lifts E π x κ S S') (k : Lifts E π x κ T T') :
    Lifts E π x κ (S - T) (S' - T') := fun e v => by
  change S'.val ((π (κ e)).val v) - T'.val ((π (κ e)).val v) =
    (π (κ (S.val e - T.val e))).val v
  rw [h e v, k e v, map_sub κ, map_sub π]
  rfl

theorem Lifts.mul {S T : x.target.module.hilbert.adjointable}
    {S' T' : E.module.hilbert.adjointable} (h : Lifts E π x κ S S') (k : Lifts E π x κ T T') :
    Lifts E π x κ (S * T) (S' * T') := fun e v => by
  change S'.val (T'.val ((π (κ e)).val v)) = (π (κ (S.val (T.val e)))).val v
  rw [k e v, h (T.val e) v]

theorem EssentialRepresentation.eq_of_inner (hπ : EssentialRepresentation E π)
    {y z : E.module.hilbert.V}
    (h : ∀ a w, E.module.hilbert.inner y ((π a).val w) = E.module.hilbert.inner z ((π a).val w)) :
    y = z := by
  have hc (u : E.module.hilbert.V) : Continuous fun w => E.module.hilbert.inner u w :=
    AddMonoidHomClass.continuous_of_bound (E.module.hilbert.innerLinear u) ‖u‖
      fun w => E.module.hilbert.inner_bound u w
  have hle : Set.EqOn (E.module.hilbert.innerLinear y) (E.module.hilbert.innerLinear z)
      (Submodule.span ℂ (Set.range fun p : A.alg.carrier × E.module.hilbert.V =>
        (π p.1).val p.2) : Set E.module.hilbert.V) :=
    LinearMap.eqOn_span (by
      rintro _ ⟨⟨a, w⟩, rfl⟩
      exact h a w)
  have he := Continuous.ext_on hπ.dense (hc y) (hc z) hle
  refine E.module.hilbert.eq_of_inner_eq fun w => ?_
  rw [← E.module.hilbert.inner_star y w, ← E.module.hilbert.inner_star z w]
  exact congrArg Star.star (congrFun he w)

theorem Lifts.star (hx : SelfIdentification x κ) (hπ : EssentialRepresentation E π)
    {S : x.target.module.hilbert.adjointable} {S' : E.module.hilbert.adjointable}
    (h : Lifts E π x κ S S') : Lifts E π x κ (Star.star S) (Star.star S') := by
  have hinner (a b : A.alg.carrier) (v w : E.module.hilbert.V) :
      E.module.hilbert.inner ((π a).val v) ((π b).val w) =
        E.module.hilbert.inner v ((π (Star.star a * b)).val w) := by
    rw [map_mul π]
    change _ = E.module.hilbert.inner v ((π (Star.star a)).val ((π b).val w))
    rw [map_star π]
    exact E.module.hilbert.isAdjoint_star (π a) _ _
  intro e v
  refine hπ.eq_of_inner fun b w => ?_
  have hb : Star.star (κ e) * leftElement x κ S b =
      Star.star (κ ((Star.star S).val e)) * b := by
    have hadj : x.target.module.hilbert.inner e (S.val (κ.symm b)) =
        x.target.module.hilbert.inner ((Star.star S).val e) (κ.symm b) := by
      have h := x.target.module.hilbert.isAdjoint_star (Star.star S) e (κ.symm b)
      rw [star_star] at h
      exact h.symm
    rw [hx.inner, hx.inner, κ.apply_symm_apply] at hadj
    exact hadj
  have h1 : E.module.hilbert.inner ((Star.star S').val ((π (κ e)).val v)) ((π b).val w) =
      E.module.hilbert.inner ((π (κ e)).val v) (S'.val ((π b).val w)) := by
    have h := E.module.hilbert.isAdjoint_star (Star.star S') ((π (κ e)).val v) ((π b).val w)
    rwa [star_star] at h
  rw [h1, h.apply, hinner, hinner, hb]

theorem exists_compactElement (hx : SelfIdentification x κ)
    {k : x.target.module.hilbert.adjointable}
    (hk : k.val ∈ x.target.module.hilbert.compactOperators) :
    ∃ a : A.alg.carrier, leftElement x κ k = ContinuousLinearMap.mul ℂ A.alg.carrier a := by
  let L : (x.target.module.hilbert.V →L[ℂ] x.target.module.hilbert.V) →L[ℂ]
      (A.alg.carrier →L[ℂ] A.alg.carrier) :=
    (compL ℂ A.alg.carrier x.target.module.hilbert.V A.alg.carrier
      (κ : x.target.module.hilbert.V →L[ℂ] A.alg.carrier)).comp
      ((compL ℂ A.alg.carrier x.target.module.hilbert.V x.target.module.hilbert.V).flip
        (κ.symm : A.alg.carrier →L[ℂ] x.target.module.hilbert.V))
  let R := LinearMap.range (ContinuousLinearMap.mul ℂ A.alg.carrier).toLinearMap
  have hR : IsClosed (R : Set (A.alg.carrier →L[ℂ] A.alg.carrier)) :=
    (ContinuousLinearMap.isometry_mul ℂ A.alg.carrier).isClosedEmbedding.isClosed_range
  have hle : Submodule.span ℂ (Set.range fun p :
        x.target.module.hilbert.V × x.target.module.hilbert.V =>
        x.target.module.hilbert.rankOne p.1 p.2) ≤ R.comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u, w⟩, rfl⟩
    refine ⟨κ u * Star.star (κ w), ContinuousLinearMap.ext fun a => ?_⟩
    change (κ u * Star.star (κ w)) * a =
      κ (x.target.module.hilbert.right (x.target.module.hilbert.inner w (κ.symm a)) u)
    rw [hx.right, hx.inner, κ.apply_symm_apply, mul_assoc]
  obtain ⟨a, ha⟩ := Submodule.topologicalClosure_minimal _ hle (hR.preimage L.continuous) hk
  exact ⟨a, ha.symm⟩

theorem lifts_compactElement {k : x.target.module.hilbert.adjointable} {a : A.alg.carrier}
    (ha : leftElement x κ k = ContinuousLinearMap.mul ℂ A.alg.carrier a) :
    Lifts E π x κ k (π a) := fun e v => by
  have h : κ (k.val e) = a * κ e := by
    have h := DFunLike.congr_fun ha (κ e)
    rwa [leftElement_apply, κ.symm_apply_apply] at h
  rw [h, map_mul π]
  rfl

theorem Lifts.translate (hx : SelfIdentification x κ) (hπ : EssentialRepresentation E π) (g : G)
    {S : x.target.module.hilbert.adjointable} {S' : E.module.hilbert.adjointable}
    (h : Lifts E π x κ S S') :
    Lifts E π x κ (x.target.module.translate g S) (E.module.translate g S') := fun e v => by
  have hact (g : G) (a : A.alg.carrier) (w : E.module.hilbert.V) :
      E.module.act g ((π a).val w) = (π (A.alg.action g a)).val (E.module.act g w) := by
    rw [← hπ.equivariant g a]
    change _ = E.module.act g ((π a).val (E.module.act g⁻¹ (E.module.act g w)))
    rw [← E.module.act_mul g⁻¹, inv_mul_cancel, E.module.act_one]
  change E.module.act g (S'.val (E.module.act g⁻¹ ((π (κ e)).val v))) =
    (π (κ (x.target.module.act g (S.val (x.target.module.act g⁻¹ e))))).val v
  rw [hact, ← hx.act, h, hact, ← hx.act, ← E.module.act_mul g, mul_inv_cancel, E.module.act_one]

structure SourceSymmetry (R : E.module.hilbert.adjointable) : Prop where
  adjoint : star R = R
  left : ∃ ρ : A.alg.carrier →L[ℂ] A.alg.carrier, ∀ a, R * π a = π (ρ a)
  square : ∃ a, R * R - 1 = π a
  translate (g : G) : ∃ a, E.module.translate g R - R = π a
  continuous : Continuous fun g : G => E.module.translate g R

theorem exists_sourceSymmetry [IsTopologicalGroup G] (hx : SelfIdentification x κ)
    (hπ : EssentialRepresentation E π) {P : E.module.hilbert.adjointable}
    (hP : Lifts E π x κ x.operator P) : SourceSymmetry (π := π) (P + star P - 1) := by
  let one : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier := ⟨1⟩
  have hone : x.representation one = 1 :=
    Subtype.ext (ContinuousLinearMap.ext fun e => by
      rw [hx.unital]
      exact one_smul ℂ e)
  have hR : Lifts E π x κ x.symmetry (P + star P - 1) :=
    (hP.add (hP.star hx hπ)).sub lifts_one
  have hsymm (g : G) :
      (x.target.module.translate g x.symmetry - x.symmetry).val ∈
        x.target.module.hilbert.compactOperators := by
    have h := x.symmetry_translate_mem g one
    rwa [hone, mul_one] at h
  have hcompact (T : x.target.module.hilbert.adjointable) (T' : E.module.hilbert.adjointable)
      (hT : Lifts E π x κ T T') (hk : T.val ∈ x.target.module.hilbert.compactOperators) :
      ∃ a, T' = π a := by
    obtain ⟨a, ha⟩ := exists_compactElement hx hk
    refine ⟨a, Subtype.ext (hπ.ext fun b v => ?_)⟩
    rw [hT.apply, (lifts_compactElement (E := E) (π := π) ha).apply]
  refine
    { adjoint := by rw [star_sub, star_add, star_star, star_one, add_comm]
      left := ⟨leftElement x κ x.symmetry, hR.mul_eq⟩
      square := ?_
      translate := fun g => ?_
      continuous := ?_ }
  · refine hcompact _ _ ((hR.mul hR).sub lifts_one) ?_
    have h := x.symmetry_square one
    rwa [hone, mul_one] at h
  · exact hcompact _ _ ((hR.translate hx hπ g).sub hR) (hsymm g)
  · choose a ha using fun g => exists_compactElement hx (hsymm g)
    have hc : Continuous fun g : G => x.target.module.translate g x.symmetry - x.symmetry := by
      have h := x.continuous_symmetry_translate one
      simp only [hone, mul_one] at h
      exact h
    have hac : Continuous a := by
      refine (ContinuousLinearMap.isometry_mul ℂ A.alg.carrier).comp_continuous_iff.mp ?_
      have h : (ContinuousLinearMap.mul ℂ A.alg.carrier) ∘ a = fun g =>
          (κ : x.target.module.hilbert.V →L[ℂ] A.alg.carrier).comp
            ((x.target.module.translate g x.symmetry - x.symmetry).val.comp
              (κ.symm : A.alg.carrier →L[ℂ] x.target.module.hilbert.V)) :=
        funext fun g => (ha g).symm
      rw [h]
      exact continuous_const.clm_comp ((continuous_subtype_val.comp hc).clm_comp continuous_const)
    have hπc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun b =>
      (NonUnitalStarAlgHom.norm_apply_le π b).trans_eq (one_mul _).symm
    have he : (fun g : G => E.module.translate g (P + star P - 1)) = fun g =>
        π (a g) + (P + star P - 1) := by
      refine funext fun g => eq_add_of_sub_eq (Subtype.ext (hπ.ext fun b v => ?_))
      rw [((hR.translate hx hπ g).sub hR).apply,
        (lifts_compactElement (E := E) (π := π) (ha g)).apply]
    rw [he]
    exact (hπc.comp hac).add continuous_const

end Bost.Asymptotic
