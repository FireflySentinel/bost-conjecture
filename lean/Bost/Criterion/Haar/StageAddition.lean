module

public import Bost.Criterion.Haar.StagePushAddition
public import Bost.Criterion.Haar.GeneralAssembly

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar.Stages

open KK Statement Analytic LocallyCompact

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]
  {X Y : Obj.{u} 𝕜 G}

local instance stageAdditionGroup (X : Obj.{u} 𝕜 G) : AddCommGroup (GAlgebra.KK.{u,v,u} X.alg A) :=
  KK.Group.addCommGroupOf X.alg.action A.action Fact.out

theorem Arrow.sendClass_add (f : Arrow Y A) (x y : X ⟶ Y) :
    f.sendClass X (x+y) = f.sendClass X x + f.sendClass X y := by
  obtain ⟨c,rfl⟩ := cls_surjective x
  obtain ⟨d,rfl⟩ := cls_surjective y
  change f.sendClass X (cls (KK.Group.sumCycleC c d)) =
    Quotient.mk _ (KK.Group.sumCycleC (f.cycle c) (f.cycle d))
  exact f.sendClass_push ((f.proof c).sum (f.proof d))

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] Top.group

local instance stageTotalGroup : AddCommGroup (total S A) := ktopGroupOfCStar A

theorem Arrow.top_add (f : Arrow Y A) (x y : Top.space S Y) : f.top S (x+y) = f.top S x + f.top S y := by
  refine Top.induction₂ (P := fun a b => f.top S (a+b) = f.top S a + f.top S b) ?_ x y
  intro W a b
  rw [← map_add]
  change Quot.mk (KtopRel.{u,v,u} 𝕜 S A) ⟨W,f.sendClass (spaceObj 𝕜 W) (a+b)⟩ =
    Quot.mk _ ⟨W,f.sendClass (spaceObj 𝕜 W) a⟩ + Quot.mk _ ⟨W,f.sendClass (spaceObj 𝕜 W) b⟩
  rw [f.sendClass_add]
  exact (ktopQuotient_add_sameStage (Y := W) A
    (f.sendClass (spaceObj 𝕜 W) a) (f.sendClass (spaceObj 𝕜 W) b)).symm

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  [ProperSMul G S] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem assemble_add (x y : total S A) : assemble μ (x+y) = assemble μ x + assemble μ y := by
  obtain ⟨D,a,ha⟩ := top_cover x
  obtain ⟨E,b,hb⟩ := top_cover y
  let F := D ⊔ E
  let a' := Top.map S (ofHom (step (show D ≤ F from le_sup_left))) a
  let b' := Top.map S (ofHom (step (show E ≤ F from le_sup_right))) b
  have ha' : (inclusion F).top S a' = x := (top_step le_sup_left a).trans ha
  have hb' : (inclusion F).top S b' = y := (top_step le_sup_right b).trans hb
  rw [← ha',← hb',← (inclusion F).top_add,assemble_top,assemble_top,assemble_top,map_add,map_add]

def assembleHom : total S A →+ NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0 :=
  AddMonoidHom.mk' (assemble μ) (assemble_add μ)

attribute [local instance] strongSusp factSusp

local instance stageDegreeGroup (j : ℤ) : AddCommGroup (Ktop.{u,v,u} 𝕜 S A j) :=
  Ktop.addCommGroupOfCStar A j

def allDegreesHom (j : ℤ) : Ktop.{u,v,u} 𝕜 S A j →+
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j :=
  (suspended (A := A) μ j).comp (assembleHom (A := A.susp (degreeDim 𝕜 j)) μ)

theorem allDegreesHom_apply (j : ℤ) (x : Ktop.{u,v,u} 𝕜 S A j) :
    allDegreesHom μ j x = allDegrees μ j x := rfl

end Bost.Criterion.Haar.Stages
