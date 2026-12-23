module

public import Bost.Criterion.Gamma.TensorLeftMap
public import Bost.Criterion.Gamma.TensorInduction
public import Bost.KK.BottNaturalityBridge
public import Bost.KK.Descent.SourceClass

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap Set

namespace Bost.Criterion.Gamma

open Analytic Statement KK KK.External OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_tensor_push (A : Obj.{u} ℂ G) {B C D D' : Obj.{u} ℂ G} (g : EquivHom B C)
    (f : EquivHom D D') (c : (A.tensor B).Cycle D) (c' : (A.tensor C).Cycle D')
    (hc : c.operator = 0) (hc' : c'.operator = 0) (hg : c.grading = 1) (hg' : c'.grading = 1)
    (hess : Essential c) (hess' : Essential c')
    (T : c.E.hilbert.V →L[ℂ] (D'.alg.carrier →L[ℂ] c'.E.hilbert.V))
    (hinner : ∀ x y b b', c'.E.hilbert.inner (T x b) (T y b') =
      star b * (f.toHom (c.E.hilbert.inner x y) * b'))
    (hact : ∀ k x b, c'.E.act k (T x b) = T (c.E.act k x) (D'.alg.action k b))
    (hrep : ∀ a b x y,
      c'.representation (External.shrinkUp (minimalElementary a (g.toHom b))) (T x y) =
        T (c.representation (External.shrinkUp (minimalElementary a b)) x) y)
    (hmem : ∀ a b y, c'.representation (External.shrinkUp (minimalElementary a (g.toHom b))) y ∈
      (Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × D'.alg.carrier =>
        T p.1 p.2)).topologicalClosure) :
    ofHom (tensorLeftMap A g) ≫ cls c' = cls c ≫ ofHom f := by
  let t := tensorLeftMap A g
  let e := c'.homPullback t.toHom t.norm_le t.equivariant
  have : SeparableSpace A.alg.carrier := A.admissible.2.2
  have : SeparableSpace B.alg.carrier := B.admissible.2.2
  let R : External.Tensor A.alg.carrier B.alg.carrier →ₙₐ[ℂ]
      (c'.E.hilbert.V →L[ℂ] c'.E.hilbert.V) := e.representation
  let Q : External.Tensor A.alg.carrier B.alg.carrier →ₙₐ[ℂ]
      (c.E.hilbert.V →L[ℂ] c.E.hilbert.V) := c.representation
  have hec : Continuous R :=
    AddMonoidHomClass.continuous_of_bound R 1 fun a =>
      (e.representation_bound a).trans_eq (one_mul _).symm
  have hcc : Continuous Q :=
    AddMonoidHomClass.continuous_of_bound Q 1 fun a =>
      (c.representation_bound a).trans_eq (one_mul _).symm
  have he (a : A.alg.carrier) (b : B.alg.carrier) (y : c'.E.hilbert.V) :
      R (External.shrinkUp (minimalElementary a b)) y =
        c'.representation (External.shrinkUp (minimalElementary a (g.toHom b))) y :=
    congrArg (fun z => c'.representation z y) (tensorLeftMap_elementary A g a b)
  have h₁ (a : External.Tensor A.alg.carrier B.alg.carrier) (x : c.E.hilbert.V)
      (b : D'.alg.carrier) : R a (T x b) = T (Q a x) b := by
    refine Regular.tensor_closed_induction (p := fun a => R a (T x b) = T (Q a x) b)
      ?_ ?_ ?_ ?_ ?_ a
    · exact isClosed_eq (hec.clm_apply continuous_const)
        ((T.flip b).continuous.comp (hcc.clm_apply continuous_const))
    · rw [map_zero, map_zero, zero_apply, zero_apply, map_zero, zero_apply]
    · intro a a' ha ha'
      rw [map_add, map_add, add_apply, add_apply, map_add, add_apply, ha, ha']
    · intro r a ha
      rw [map_smul, map_smul, smul_apply, smul_apply, map_smul, smul_apply, ha]
    · intro a a'
      exact (he a a' (T x b)).trans (hrep a a' x b)
  let N : Submodule ℂ c'.E.hilbert.V := (Submodule.span ℂ
    (Set.range fun p : c.E.hilbert.V × D'.alg.carrier => T p.1 p.2)).topologicalClosure
  have hN : IsClosed (N : Set c'.E.hilbert.V) := Submodule.isClosed_topologicalClosure _
  have h₂ (a : External.Tensor A.alg.carrier B.alg.carrier) :
      ∀ y : c'.E.hilbert.V, R a y ∈ N := by
    refine Regular.tensor_closed_induction (p := fun a => ∀ y : c'.E.hilbert.V, R a y ∈ N)
      ?_ ?_ ?_ ?_ ?_ a
    · rw [ofPred_forall]
      exact isClosed_iInter fun y => hN.preimage (hec.clm_apply continuous_const)
    · intro y
      rw [map_zero, zero_apply]
      exact N.zero_mem
    · intro a a' ha ha' y
      rw [map_add, add_apply]
      exact N.add_mem (ha y) (ha' y)
    · intro r a ha y
      rw [map_smul, smul_apply]
      exact N.smul_mem r (ha y)
    · intro a a' y
      exact (congrArg (· ∈ N) (he a a' y)).mpr (hmem a a' y)
  have hs : star c.operator = c.operator := by rw [hc, star_zero]
  have hs' : star c'.operator = c'.operator := by rw [hc', star_zero]
  let P : PushComparison c e f :=
    { T := T
      inner := hinner
      rep := fun a x b => h₁ a x b
      grading := fun x b => by
        change c'.grading.val (T x b) = T (c.grading.val x) b
        rw [hg, hg']
        rfl
      act := hact
      operator := fun x b => by
        change c'.operator.val (T x b) = T (c.operator.val x) b
        rw [hc, hc']
        change (0 : c'.E.hilbert.V) = T 0 b
        rw [map_zero]
        rfl
      rep_mem := fun a y => h₂ a y }
  obtain ⟨d, hd, ⟨w⟩⟩ := exists_push c hs f
  have hcomm (a : External.Tensor A.alg.carrier B.alg.carrier) :
      c'.operator.val * R a = R a * c'.operator.val := by
    have h₀ : c'.operator.val = 0 := by
      rw [hc']
      rfl
    rw [h₀, zero_mul, mul_zero]
  have h₃ : cls e = cls d := P.class_eq w hess hs hs' fun a => hcomm a
  have h₄ : ofHom t ≫ cls c' = cls e := ofHom_comp_cls_pullback t c' hs' hess'
  exact h₄.trans (h₃.trans hd)

end Bost.Criterion.Gamma
