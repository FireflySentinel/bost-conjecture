module

public import Bost.KK.BottNaturalityBridge
public import Bost.KK.BottNaturalityMap
public import Bost.KK.BottNaturalityScalar
public import Bost.KK.BottCycleEssential
public import Bost.KK.SuspensionIteration

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace Set
open scoped ZeroAtInfty

namespace Bost.KK.BottCycle

open Analytic Statement Criterion.Universal BottTensor Suspension

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y)


local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)
local notation "N" => selfHilbertModule (𝕜 := 𝕜) (B := Y.alg.carrier)
local notation "K" => EquivariantHilbertModule.hilbert (tensorModule Y)
local notation "J" => openCube 8

local instance bottNatDensitySourceCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance bottNatDensityTargetCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

def pushSpan : Submodule 𝕜 (moduleE Y).hilbert.V :=
  Submodule.span 𝕜 (range fun p : (moduleE X).hilbert.V × (Y.suspN 8).alg.carrier =>
    pushMap f p.1 p.2)

theorem weighted_tmul_rep (a : X.alg.carrier) (v : H) (b : Y.alg.carrier)
    (p q : C₀(J,𝕜)) :
    representation Y (f.toHom a) (weighted (p * star q) (HilbertTensor.tmul N H v b)) =
      pushMap f (weighted p (HilbertTensor.tmul M H v a)) (weighted (star q) b) := by
  apply ZeroAtInftyContinuousMap.ext
  intro t
  change (repBase Y (f.toHom a)).val ((p t * star (q t)) • HilbertTensor.tmul N H v b) =
    (K).right (star (q t) • b) (tensorMap f (p t • HilbertTensor.tmul M H v a))
  rw [map_smul, repBase_tmul]
  exact (coeffMap_weighted_right H f.toHom f.norm_le v a b (p t) (star (q t))).symm

theorem representation_mem_pushSpan (a : X.alg.carrier) (y : (moduleE Y).hilbert.V) :
    representation Y (f.toHom a) y ∈ (pushSpan f).topologicalClosure := by
  let S := (pushSpan f).topologicalClosure
  let R := Submodule.span 𝕜 (range fun p : H × Y.alg.carrier => HilbertTensor.tmul N H p.1 p.2)
  have hR : Dense (R : Set (K).V) := HilbertTensor.dense_span_tmul N H
  have hgen (p q : C₀(J,𝕜)) : ∀ v ∈ R,
      representation Y (f.toHom a) (weighted (p * star q) v) ∈ S := by
    intro v hv
    change representation Y (f.toHom a) (weightedCLM Y (p * star q) v) ∈ S
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨v,b⟩,rfl⟩ := hz
      change representation Y (f.toHom a) (weighted (p * star q) (HilbertTensor.tmul N H v b)) ∈ S
      rw [weighted_tmul_rep f a v b p q]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _),rfl⟩)
    | zero => rw [map_zero,map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add,map_add]; exact S.add_mem hx hy
    | smul r x _ hx => rw [map_smul,map_smul]; exact S.smul_mem r hx
  have hspan : Submodule.span 𝕜
      {z : C₀(J,(K).V) | ∃ v ∈ (R : Set (K).V), ∃ p q : C₀(J,𝕜), weighted (p*star q) v = z}
      ≤ S.comap (representation Y (f.toHom a)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,p,q,rfl⟩
    exact hgen p q v hv
  exact closure_minimal (SetLike.coe_subset_coe.mpr hspan)
    ((Submodule.isClosed_topologicalClosure _).preimage (representation Y (f.toHom a)).continuous)
    (dense_weighted hR y)

def pullbackCycle : X.Cycle (Y.suspN 8) :=
  (bottCycle Y).homPullback f.toHom f.norm_le f.equivariant

def comparison : PushComparison (bottCycle X) (pullbackCycle f) (f.suspN 8) where
  T := pushMap f
  inner := pushMap_inner f
  rep := pushMap_rep f
  grading := pushMap_grading f
  act := pushMap_action f
  operator := pushMap_operator f
  rep_mem a y := by
    change representation Y (f.toHom a) y ∈ closure ((pushSpan f) : Set (moduleE Y).hilbert.V)
    rw [← Submodule.topologicalClosure_coe]
    exact representation_mem_pushSpan f a y

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem bott_natural_ofHom :
    bottClass X ≫ ofHom (f.suspN 8) = ofHom f ≫ bottClass Y := by
  have hx : star (bottCycle X).operator = (bottCycle X).operator := operator_star X
  have hy : star (bottCycle Y).operator = (bottCycle Y).operator := operator_star Y
  obtain ⟨d,hd,⟨w⟩⟩ := exists_push (bottCycle X) hx (f.suspN 8)
  change cls (bottCycle X) ≫ ofHom (f.suspN 8) = ofHom f ≫ cls (bottCycle Y)
  rw [← hd,ofHom_comp_cls_pullback f _ hy (essential Y)]
  exact ((comparison f).class_eq w (essential X) hx hy
    (fun a => operator_commute Y (f.toHom a))).symm

def beta : 𝟭 (Obj.{u} 𝕜 G) ⟶ suspensionN 8 := by
  refine ⟨fun X => bottClass X, ?_⟩
  intro A B x
  change x ≫ bottClass B = bottClass A ≫ suspClassesN 8 x
  exact KK_natural_ofHom (U := 𝟭 (Obj.{u} 𝕜 G)) (V := suspensionN 8)
    (fun C => bottClass C) (fun f => by
      change ofHom f ≫ bottClass _ = bottClass _ ≫ suspClassesN 8 (ofHom f)
      rw [suspClassesN_ofHom]
      exact (bott_natural_ofHom f).symm) x

end Bost.KK.BottCycle
