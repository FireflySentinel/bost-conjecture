module

public import Bost.KK.Orbit.FixedPoint

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Filter

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : Type) [TopologicalSpace T] [DiscreteTopology T] [Countable T]
  [MulAction G T] [ContinuousSMul G T] (X : Obj.{u} 𝕜 G)

variable [Fact (IsCStar 𝕜 X.alg.carrier)]

local notation "A" => GAlgebra.carrier (Obj.alg X)
local notation "C" => C₀(T, A)
local notation "D" => selfEquivariantModule X.alg.action
local notation "M" => fun _ : T => EquivariantHilbertModule.hilbert D
local notation "H" => Coproduct.moduleSum M
local notation "W" => onSum T D

open CategoryTheory

variable (K : Subgroup G) [LocallyCompactSpace K] (i : T)
  (hi : ∀ k : K, (k : G) • i = i)

open Coproduct

include hi in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [TopologicalSpace T] [DiscreteTopology T] [Countable T] [ContinuousSMul G T] [LocallyCompactSpace ↥K] in
theorem fixed_action (k : K) (x : (H).V) :
    proj M i ((W).act (k : G) x) = (D).act (k : G) (proj M i x) := by
  let U := ((D).act k.val).toContinuousLinearEquiv.toContinuousLinearMap
  suffices h : (proj M i).comp (permute T D k.val) = U.comp (proj M i) from DFunLike.congr_fun h x
  apply Coproduct.ext M
  intro j y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, permute_inj]
  by_cases he : i = j
  · subst j
    rw [hi k, proj_inj, proj_inj]
    rfl
  · have he' : i ≠ k.val • j := by
      intro h
      exact he ((hi k⁻¹).symm.trans (inv_smul_eq_iff.mpr h))
    rw [proj_inj_ne M he', proj_inj_ne M he, map_zero]

def creation (i : T) : A →L[𝕜] ((H).V →L[𝕜] A) := componentCreation (identities T X) i

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [TopologicalSpace T] [DiscreteTopology T] [Countable T] [MulAction G T] [ContinuousSMul G T] in
theorem creation_apply (a : A) (x : (H).V) : creation T X i a x = a * proj M i x := rfl

def restricted (hi : ∀ k : K, (k : G) • i = i) : (X.res K).Cycle (X.res K) :=
  let f := embed T X K i hi
  ((cycle T X).pullbackGroup K.subtype continuous_subtype_val).homPullback
    f.toHom f.norm_le f.equivariant

def rotation (hi : ∀ k : K, (k : G) • i = i) :
    Unit.RotationData (restricted T X K i hi) (selfHomCycle (EquivHom.id (X.res K))) where
  creation := creation T X i
  inner a b x y := by
    change A at a b
    change (H).V at x y
    change star (creation T X i a x) * creation T X i b y =
      (H).inner x (rep T X (single T X i (star a * b)) y)
    erw [creation_apply, creation_apply, rep_single, ← project_inj_inner (identities T X) i]
    change star (a * proj M i x) * (b * proj M i y) =
      star (proj M i x) * (star a * b * proj M i y)
    rw [star_mul, mul_assoc, mul_assoc]
  dense := by
    intro a
    refine closure_mono (Submodule.span_mono ?_) (dense_products X a)
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨(x,inj M i y),?_⟩
    change creation T X i x (inj M i y) = x * y
    rw [creation_apply, proj_inj]
  rep a b x := by
    change A at a b
    change (H).V at x
    change a * (b * proj M i x) = a * b * proj M i x
    exact (mul_assoc _ _ _).symm
  grading _ _ := rfl
  action k a x := by
    change A at a
    change (H).V at x
    change X.alg.action k.val (a * proj M i x) =
      X.alg.action k.val a * proj M i ((W).act k.val x)
    rw [map_mul, fixed_action T X K i hi]
    rfl
  connection a := by
    change A at a
    change (creation T X i a).comp (0 : (H).V →L[𝕜] (H).V) - (0 : A →L[𝕜] A).comp (creation T X i a) ∈
      (H).mixedCompactOperators (D).hilbert
    rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, sub_zero]
    exact Submodule.zero_mem _

variable [T2Space G] [SecondCountableTopology G]

include hi in
theorem embed_counit :
    ofHom (embed T X K i hi) ≫ (res K).map (counit T X) = 𝟙 ((res K).obj X) := by
  change ofHom (embed T X K i hi) ≫
    cls (X := (obj T X).res K) (Y := X.res K)
      ((cycle T X).pullbackGroup K.subtype continuous_subtype_val) =
    ofHom (EquivHom.id (X.res K))
  refine (Criterion.Haar.pullback_class (embed T X K i hi) _).trans (Eq.trans ?_
    (ofHom_eq_cls_selfHomCycle (EquivHom.id (X.res K))).symm)
  have hs : star (restricted T X K i hi).operator = (restricted T X K i hi).operator := star_zero _
  have ht : star (selfHomCycle (EquivHom.id (X.res K))).operator =
      (selfHomCycle (EquivHom.id (X.res K))).operator := star_zero _
  have : Fact (IsCStar 𝕜 (X.res K).alg.carrier) := ⟨X.admissible.2.1⟩
  exact (rotation T X K i hi).sameClass (dense_products (X.res K)) hs ht

include hi in
theorem split : IsSplitEpi ((res K).map (counit T X)) :=
  ⟨⟨⟨ofHom (embed T X K i hi), embed_counit T X K i hi⟩⟩⟩

end Bost.KK.Orbit
