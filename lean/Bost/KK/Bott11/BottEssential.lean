module

public import Bost.KK.Bott11.PlaneTensor
public import Bost.KK.Bott11.BottCycle
public import Bost.KK.Descent.SourceClass

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap Set

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

local instance planeFact (X : Obj.{u} ℝ G) : Fact (IsCStar ℝ (planeObj X).alg.carrier) :=
  ⟨(planeObj X).admissible.2.1⟩

theorem mem_closure_planeTmul (Y : Obj.{u} ℝ G) (g : (planeObj Y).alg.carrier) :
    g ∈ closure (Submodule.span ℝ (range fun p : (unitPlane.{u}).alg.carrier × Y.alg.carrier =>
      planeTmul Y p.1 p.2) : Set (planeObj Y).alg.carrier) := by
  obtain ⟨z, rfl⟩ := planeStarHom_surjective Y g
  refine RealTensor.denseRange_tens.induction_on z
    (isClosed_closure.preimage (planeCLM Y).continuous) fun w => subset_closure ?_
  change planeCLM Y (RealTensor.tens _ _ w) ∈ _
  rw [planeCLM_tens]
  induction w with
  | tmul d a => exact Submodule.subset_span ⟨(d, a), rfl⟩
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem continuous_planeTmul_left (Y : Obj.{u} ℝ G) (a : Y.alg.carrier) :
    Continuous fun d : (unitPlane.{u}).alg.carrier => planeTmul Y d a := by
  have h : Continuous fun d : (unitPlane.{u}).alg.carrier =>
      planeCLM Y (RealTensor.tmul d a) :=
    (planeCLM Y).continuous.comp ((RealTensor.continuous_tmul (unitPlane.{u}).alg.carrier
      Y.alg.carrier).comp (continuous_id.prodMk continuous_const))
  exact h.congr fun d => planeCLM_tmul Y d a

theorem continuous_planeTmul_right (Y : Obj.{u} ℝ G) (d : (unitPlane.{u}).alg.carrier) :
    Continuous fun a : Y.alg.carrier => planeTmul Y d a := by
  have h : Continuous fun a : Y.alg.carrier => planeCLM Y (RealTensor.tmul d a) :=
    (planeCLM Y).continuous.comp ((RealTensor.continuous_tmul (unitPlane.{u}).alg.carrier
      Y.alg.carrier).comp (continuous_const.prodMk continuous_id))
  exact h.congr fun a => planeCLM_tmul Y d a

theorem constElement_planeTmul (Y : Obj.{u} ℝ G) (b c : Y.alg.carrier)
    (d : (unitPlane.{u}).alg.carrier) :
    constElement Y b (planeTmul Y d c) = planeTmul Y d (b * c) :=
  val_ext Y fun t => by
    change (form Y).ι b * (valHom d t • (form Y).ι c) = valHom d t • (form Y).ι (b * c)
    rw [map_mul, mul_smul_comm]

theorem planeTmul_mul (Y : Obj.{u} ℝ G) (d e : (unitPlane.{u}).alg.carrier)
    (a b : Y.alg.carrier) :
    planeTmul Y d a * planeTmul Y e b = planeTmul Y (d * e) (a * b) :=
  val_ext Y fun t => by
    change valHom d t • (form Y).ι a * (valHom e t • (form Y).ι b) =
      valHom (d * e) t • (form Y).ι (a * b)
    rw [map_mul, map_mul, ZeroAtInftyContinuousMap.mul_apply, smul_mul_smul_comm]

theorem mem_closure_constElement (Y : Obj.{u} ℝ G) (g : (planeObj Y).alg.carrier) :
    g ∈ closure (Submodule.span ℝ (range fun p : Y.alg.carrier × (planeObj Y).alg.carrier =>
      (show (planeObj Y).alg.carrier from constElement Y p.1 p.2)) :
        Set (planeObj Y).alg.carrier) := by
  set S := (Submodule.span ℝ (range fun p : Y.alg.carrier × (planeObj Y).alg.carrier =>
    (show (planeObj Y).alg.carrier from constElement Y p.1 p.2))).topologicalClosure with hS
  have h (d : (unitPlane.{u}).alg.carrier) (a : Y.alg.carrier) : planeTmul Y d a ∈ S := by
    refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure _).preimage
      (continuous_planeTmul_right Y d))
      (RealCStar.mem_closure_range_mul_star Y.admissible.2.1 a)
    rintro _ ⟨⟨b, c⟩, rfl⟩
    change planeTmul Y d (b * star c) ∈ S
    rw [← constElement_planeTmul]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _), rfl⟩)
  exact closure_minimal
    (show (Submodule.span ℝ (range fun p : (unitPlane.{u}).alg.carrier × Y.alg.carrier =>
      planeTmul Y p.1 p.2) : Set (planeObj Y).alg.carrier) ⊆ S from
      Submodule.span_le.2 (by rintro _ ⟨⟨d, a⟩, rfl⟩; exact h d a))
    (Submodule.isClosed_topologicalClosure _) (mem_closure_planeTmul Y g)

theorem mem_of_tmul (Y : Obj.{u} ℝ G) (S : Submodule ℝ (bottHilbert Y).V)
    (hS : IsClosed (S : Set (bottHilbert Y).V))
    (h : ∀ v g, tm Y v g ∈ S) (x : (bottHilbert Y).V) : x ∈ S := by
  have hd : Dense (Submodule.span ℝ (range fun p : Plane2 × (planeObj Y).alg.carrier =>
      HilbertTensor.tmul (planeModule Y) Plane2 p.1 p.2) : Set (bottHilbert Y).V) :=
    HilbertTensor.dense_span_tmul (planeModule Y) Plane2
  exact closure_minimal (show (Submodule.span ℝ (range fun p : Plane2 × (planeObj Y).alg.carrier =>
      HilbertTensor.tmul (planeModule Y) Plane2 p.1 p.2) : Set (bottHilbert Y).V) ⊆ S from
    Submodule.span_le.2 (by rintro _ ⟨⟨v, g⟩, rfl⟩; exact h v g)) hS (hd x)

theorem essential_bottCycle (Y : Obj.{u} ℝ G) : Essential (bottCycle Y) := by
  change Dense (Submodule.span ℝ (range fun p : Y.alg.carrier × (bottHilbert Y).V =>
    bottRepresentation Y p.1 p.2) : Set (bottHilbert Y).V)
  set S := (Submodule.span ℝ (range fun p : Y.alg.carrier × (bottHilbert Y).V =>
    bottRepresentation Y p.1 p.2)).topologicalClosure with hS
  have h (v : Plane2) (g : (planeObj Y).alg.carrier) : tm Y v g ∈ S := by
    let F : (planeObj Y).alg.carrier →L[ℝ] (bottHilbert Y).V :=
      HilbertTensor.tmul (planeModule Y) Plane2 v
    change F g ∈ S
    refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
      (mem_closure_constElement Y g)
    refine fun z hz => (Submodule.span_le (p := S.comap F.toLinearMap)).2 ?_ hz
    rintro _ ⟨⟨a, k⟩, rfl⟩
    change tm Y v (constElement Y a k) ∈ S
    have he : bottRepresentation Y a (tm Y v k) = tm Y v (constElement Y a k) :=
      lift_tm Y (aOp Y a) v k
    rw [← he]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, tm Y v k), rfl⟩)
  intro x
  have hx := mem_of_tmul Y S (Submodule.isClosed_topologicalClosure _) h x
  rwa [hS, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx

end Bost.KK.Bott11
