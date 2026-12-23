module

public import Bost.KK.Descent.Factorization.CycleAlgebra
public import Bost.KK.Descent.Factorization.CycleLiftAction
public import Bost.KK.Descent.Factorization.EvenStandard

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

section AbstractGraph

variable {𝕜 : Type} [RCLike 𝕜] {G L T : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing L] [NormedSpace 𝕜 L] [StarRing L]
  [NonUnitalNormedRing T] [NormedSpace 𝕜 T] [StarRing T]
  [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L]
  (α : IsometricAction 𝕜 G L) (β : IsometricAction 𝕜 G T)
  (S : NonUnitalStarSubalgebra 𝕜 (L × T)) (r : L →L[𝕜] T)
  (K : Submodule 𝕜 T)

omit [TopologicalSpace G] [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] in
private theorem preserves_difference
    (hs : ∀ a : L × T, a ∈ S ↔ a.2-r a.1 ∈ K)
    (hk : ∀ g k, k ∈ K → β g k ∈ K)
    (hr : ∀ g a, β g (r a)-r (α g a) ∈ K) :
    ∀ g a, a ∈ S.toNonUnitalSubalgebra → α.diagonalProduct β g a ∈ S.toNonUnitalSubalgebra := by
  intro g a ha
  apply (hs _).mpr
  change β g a.2-r (α g a.1) ∈ K
  have he : β g a.2-r (α g a.1)=β g (a.2-r a.1)+(β g (r a.1)-r (α g a.1)) := by
    rw [map_sub]
    abel
  rw [he]
  exact K.add_mem (hk _ _ ((hs a).mp ha)) (hr _ _)

omit [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] in
private theorem graph_orbit_continuous
    (hs : ∀ a : L × T, a ∈ S ↔ a.2-r a.1 ∈ K)
    (hk : ∀ k, k ∈ K → Continuous fun g => β g k)
    (hr : ∀ a, Continuous fun g => β g (r a))
    (ha : ∀ a, Continuous fun g => α g a)
    (h : ∀ g a, a ∈ S.toNonUnitalSubalgebra → α.diagonalProduct β g a ∈ S.toNonUnitalSubalgebra) :
    ((α.diagonalProduct β).restrictSubalgebra S.toNonUnitalSubalgebra h).StronglyContinuous := by
  constructor
  intro a
  have he : Continuous fun g => β g a.val.2 := by
    refine ((hk _ ((hs a.val).mp a.property)).add (hr a.val.1)).congr fun g => ?_
    change β g (a.val.2-r a.val.1)+β g (r a.val.1) = β g a.val.2
    rw [map_sub,sub_add_cancel]
  exact ((ha a.val.1).prodMk he).subtype_mk _

omit [TopologicalSpace G] [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] in
private theorem graph_preserves_star [α.PreservesStar] [β.PreservesStar]
    (h : ∀ g a, a ∈ S.toNonUnitalSubalgebra → α.diagonalProduct β g a ∈ S.toNonUnitalSubalgebra) :
    (show IsometricAction 𝕜 G ↥S from
      (α.diagonalProduct β).restrictSubalgebra S.toNonUnitalSubalgebra h).PreservesStar where
  map_star g a := Subtype.ext (Prod.ext
    (IsometricAction.PreservesStar.map_star (α:=α) g a.val.1)
    (IsometricAction.PreservesStar.map_star (α:=β) g a.val.2))

end AbstractGraph

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "B" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency false

local instance cycleAlgebraActionCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleAlgebraActionRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleAlgebraActionRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def cycleAmbientAction : IsometricAction 𝕜 G (cycleAmbient c) :=
  (Matrix2.obj X).alg.action.diagonalProduct (translateAction c)

private def compactSub : Submodule 𝕜 D :=
  (M).compactOperators.comap (M).adjointable.toSubmodule.subtype

private theorem compactSub_mem (T : D) : T ∈ compactSub c ↔ T.val ∈ (M).compactOperators := Iff.rfl

private theorem cycleAlgebra_mem_sub (a : cycleAmbient c) :
    a ∈ cycleAlgebra c hc ↔ a.2-liftMatrix c a.1 ∈ compactSub c :=
  cycleAlgebra_mem c hc a

private theorem translate_mem_compactSub (g : G) (k : D) (hk : k ∈ compactSub c) :
    translateAction c g k ∈ compactSub c :=
  c.E.translate_mem_compact g hk

include hc in
private theorem liftMatrix_defect_sub (g : G) (a : B) :
    translateAction c g (liftMatrix c a)-liftMatrix c ((Matrix2.obj X).alg.action g a) ∈ compactSub c :=
  liftMatrix_defect c hc g a

theorem cycleAction_stable :
    ∀ g a, a ∈ (cycleAlgebra c hc).toNonUnitalSubalgebra →
      cycleAmbientAction c g a ∈ (cycleAlgebra c hc).toNonUnitalSubalgebra :=
  preserves_difference ((Matrix2.obj X).alg.action) (translateAction c)
    (cycleAlgebra c hc) (liftMatrix c) (compactSub c)
    (cycleAlgebra_mem_sub c hc) (translate_mem_compactSub c) (liftMatrix_defect_sub c hc)

def cycleAction : IsometricAction 𝕜 G (cycleAlgebra c hc) :=
  (cycleAmbientAction c).restrictSubalgebra (cycleAlgebra c hc).toNonUnitalSubalgebra (cycleAction_stable c hc)

instance cycleAction_preservesStar : (cycleAction c hc).PreservesStar := by
  let : (Matrix2.obj X).alg.action.PreservesStar := (Matrix2.obj X).admissible.1
  exact graph_preserves_star ((Matrix2.obj X).alg.action) (translateAction c)
    (cycleAlgebra c hc) (cycleAction_stable c hc)

private theorem translate_compactSub_continuous (k : D) (hk : k ∈ compactSub c) :
    Continuous fun g => translateAction c g k := by
  let : c.E.StronglyContinuous := c.continuous_module
  exact (c.E.continuous_translate_compact (compactSub_mem c k |>.mp hk)).subtype_mk _

instance cycleAction_continuous : (cycleAction c hc).StronglyContinuous :=
  graph_orbit_continuous ((Matrix2.obj X).alg.action) (translateAction c) (cycleAlgebra c hc)
    (liftMatrix c) (compactSub c) (cycleAlgebra_mem_sub c hc) (translate_compactSub_continuous c)
    (liftMatrix_orbit_continuous c hc) ((Matrix2.obj X).continuous.continuous_orbit)
    (cycleAction_stable c hc)

instance cycleAlgebra_separable : SeparableSpace (cycleAlgebra c hc) := by
  let : SeparableSpace ↥B := (Matrix2.obj X).admissible.2.2
  let : SeparableSpace c.E.hilbert.V := moduleSeparable c
  let : SeparableSpace ↥(compact c.E) := compactSeparable c.E
  let f : ↥B × ↥(compact c.E) → ↥(cycleAlgebra c hc) := fun z =>
    ⟨(z.1,liftMatrix c z.1+z.2.val),by
      apply (cycleAlgebra_mem c hc _).2
      change (liftMatrix c z.1+z.2.val-liftMatrix c z.1).val ∈ _
      rw [add_sub_cancel_left]; exact z.2.property⟩
  have hf : Continuous f := (continuous_fst.prodMk (((liftMatrix c).continuous.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hs : Function.Surjective f := by
    intro a
    refine ⟨(a.val.1,⟨a.val.2-liftMatrix c a.val.1,(cycleAlgebra_mem c hc a.val).1 a.property⟩),Subtype.ext ?_⟩
    exact Prod.ext rfl (add_sub_cancel _ _)
  exact hs.denseRange.separableSpace hf

abbrev cycleObject : Obj.{u} 𝕜 G where
  alg := {carrier := cycleAlgebra c hc,action := cycleAction c hc}
  admissible := ⟨cycleAction_preservesStar c hc,cycleAlgebra_isCStar c hc,cycleAlgebra_separable c hc⟩
  continuous := cycleAction_continuous c hc

end Bost.KK.Factorization
