module

public import Bost.Criterion.Haar.StageTop
public import Bost.Criterion.Haar.StageK
public import Bost.Analytic.NonUnitalKExhaustionMap

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
   {X Y Z : Obj.{u} 𝕜 G}

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {D E : SeparableCoefficientStage A.action}

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

variable {V W : CocompactSubspace G S}


theorem equal_values {x : (spaceObj 𝕜 V).Cycle Y} {z : (spaceObj 𝕜 V).Cycle Z}
    {f : Arrow Y A} {g : Arrow Z A} {a b : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A}
    (w : Arrow.Push x f a) (w' : Arrow.Push z g b)
    (h : (Quotient.mk _ a : GAlgebra.KK.{u,v,u} (functionAlgebra 𝕜 V) A) = Quotient.mk _ b) :
    f.kmap μ (assembly μ S Y (Top.stage V Y (cls x))) =
      g.kmap μ (assembly μ S Z (Top.stage V Z (cls z))) := by
  obtain ⟨T,hT,hf,hg,he⟩ := Arrow.eventual_eq w w' h
  let D := SeparableCoefficientStage.hull A.action T hT
  have hs := SeparableCoefficientStage.subset_hull A.action hT
  have he' := he D hs (hf.trans hs) (hg.trans hs)
  rw [Arrow.assembly_factor μ f (D := D) (hf.trans hs),
    Arrow.assembly_factor μ g (D := D) (hg.trans hs),Top.map_stage,Top.map_stage,he']

structure PointValue (V : CocompactSubspace G S)
    (a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A) where
  val : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0
  spec (Y : Obj.{u} 𝕜 G) (x : (spaceObj 𝕜 V).Cycle Y) (f : Arrow Y A)
    (b : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A) : Arrow.Push x f b →
    (Quotient.mk _ a : GAlgebra.KK.{u,v,u} (functionAlgebra 𝕜 V) A) = Quotient.mk _ b →
    val = f.kmap μ (assembly μ S Y (Top.stage V Y (cls x)))

def pointValue (V : CocompactSubspace G S) (a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A) :
    PointValue μ V a := by
  apply Classical.choice
  obtain ⟨D,x,⟨w⟩⟩ := source (X := spaceObj 𝕜 V) a
  refine ⟨⟨(inclusion D).kmap μ (assembly μ S (obj D) (Top.stage V (obj D) (cls x))),?_⟩⟩
  exact fun Y z f b w' h => equal_values μ w w' h

theorem value_push {x : (spaceObj 𝕜 V).Cycle Y} {f : Arrow Y A}
    {a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A} (w : Arrow.Push x f a) :
    (pointValue μ V a).val = f.kmap μ (assembly μ S Y (Top.stage V Y (cls x))) :=
  (pointValue μ V a).spec Y x f a w rfl

theorem value_congr {a b : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A}
    (h : (Quotient.mk _ a : GAlgebra.KK.{u,v,u} (functionAlgebra 𝕜 V) A) = Quotient.mk _ b) :
    (pointValue μ V a).val = (pointValue μ V b).val := by
  obtain ⟨D,x,⟨w⟩⟩ := source (X := spaceObj 𝕜 V) b
  exact ((pointValue μ V a).spec (obj D) x (inclusion D) b w h).trans (value_push μ w).symm

theorem value_restrict (h : V ≤ W) (a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A) :
    (pointValue μ V a).val = (pointValue μ W (restrictCycle h a)).val := by
  obtain ⟨D,x,⟨w⟩⟩ := source (X := spaceObj 𝕜 V) a
  rw [value_push μ w, value_push μ (w.restrict h),Top.step h,restrict_class]

def onClass (V : CocompactSubspace G S) :
    GAlgebra.KK.{u,v,u} (functionAlgebra 𝕜 V) A → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0 :=
  Quotient.lift (fun a => (pointValue μ V a).val) (fun _ _ h => value_congr μ (Quotient.sound h))

def assemble : total S A → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0 :=
  Quot.lift (fun p => onClass μ p.1 p.2) (by
    intro p q h
    obtain ⟨hp,x,hx,hq⟩ := h
    rw [hx,hq]
    exact value_restrict μ hp x)

theorem assemble_push {x : (spaceObj 𝕜 V).Cycle Y} {f : Arrow Y A}
    {a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A} (w : Arrow.Push x f a) :
    assemble (S := S) (A := A) μ (pointClass V a) = f.kmap μ (assembly μ S Y (Top.stage V Y (cls x))) :=
  value_push μ w

theorem assemble_top (f : Arrow Y A) (x : Top.space S Y) :
    assemble (S := S) (A := A) μ (f.top S x) = f.kmap μ (assembly μ S Y x) := by
  refine Top.induction (P := fun y => assemble (S := S) (A := A) μ (f.top S y) =
    f.kmap μ (assembly μ S Y y)) ?_ x
  intro V a
  obtain ⟨z,rfl⟩ := cls_surjective a
  rw [f.top_push (f.proof z)]
  exact assemble_push μ (f.proof z)

theorem assemble_bijective
    (h : ∀ D : SeparableCoefficientStage A.action, Function.Bijective (assembly μ S (obj D))) :
    Function.Bijective (assemble (S := S) (A := A) μ) := by
  have h₀ := (exhaustion μ A).bijective_of_stages (T := fun D => Top.space S (obj D)) 0
    (fun _ _ e => Top.map S (ofHom (step e))) (fun D => (inclusion D).top S)
    (fun D => assembly μ S (obj D)) (assemble (S := S) (A := A) μ) top_cover
    (fun _ _ e => top_step e) (fun _ _ e => Arrow.assembly_transition μ e)
    (fun D x => (assemble_top μ (inclusion D) x).trans <|
      DFunLike.congr_fun (Arrow.kmap_inclusion μ D) _) h
  exact h₀

end Stages

end Bost.Criterion.Haar
