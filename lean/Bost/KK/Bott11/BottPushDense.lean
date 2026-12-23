module

public import Bost.KK.Bott11.BottPush
public import Bost.KK.BottTensorCovariant
public import Bost.KK.Descent.SourceClass

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap Set

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

local instance denseFact (X : Obj.{u} ℝ G) : Fact (IsCStar ℝ (planeObj X).alg.carrier) :=
  ⟨(planeObj X).admissible.2.1⟩

variable {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)

def bottPush : (bottHilbert X).V →L[ℝ] ((planeObj Y).alg.carrier →L[ℝ] (bottHilbert Y).V) :=
  (bottHilbert Y).right.flip.comp (pushTensor f)

theorem bottPush_apply (x : (bottHilbert X).V) (b : (planeObj Y).alg.carrier) :
    bottPush f x b = (bottHilbert Y).right b (pushTensor f x) := rfl

attribute [local irreducible] planeTmul planeHom pushTensor constElement

theorem bottPush_planeTmul (v : Plane2) (x y : (unitPlane.{u}).alg.carrier) (a : X.alg.carrier)
    (c : Y.alg.carrier) :
    bottPush f (tm X v (planeTmul X x a)) (planeTmul Y y c) =
      tm Y v (planeTmul Y (x * y) (f.toHom a * c)) := by
  rw [bottPush_apply, pushTensor_tm, planeHom_planeTmul, ← planeTmul_mul]
  exact HilbertTensor.right_tmul_eq (planeModule Y) Plane2 (planeTmul Y y c) v
    (planeTmul Y x (f.toHom a))

theorem tm_planeTmul_mem (S : Submodule ℝ (bottHilbert Y).V)
    (hS : IsClosed (S : Set (bottHilbert Y).V)) (h : ∀ x b, bottPush f x b ∈ S)
    (a : X.alg.carrier) (v : Plane2) (d : (unitPlane.{u}).alg.carrier) (c : Y.alg.carrier) :
    tm Y v (planeTmul Y d (f.toHom a * c)) ∈ S := by
  let L : (unitPlane.{u}).alg.carrier →ₗ[ℝ] (planeObj Y).alg.carrier :=
    (planeBilinear Y).flip (f.toHom a * c)
  have hL (d' : (unitPlane.{u}).alg.carrier) : L d' = planeTmul Y d' (f.toHom a * c) := by
    rfl
  let F : (planeObj Y).alg.carrier →L[ℝ] (bottHilbert Y).V :=
    HilbertTensor.tmul (planeModule Y) Plane2 v
  have hc : Continuous fun d' : (unitPlane.{u}).alg.carrier => F (L d') :=
    F.continuous.comp ((continuous_planeTmul_left Y (f.toHom a * c)).congr fun d' => (hL d').symm)
  have hgen : Submodule.span ℝ
      (range fun p : (unitPlane.{u}).alg.carrier × (unitPlane.{u}).alg.carrier => p.1 * star p.2) ≤
      (S.comap F.toLinearMap).comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change F (L (x * star y)) ∈ S
    rw [hL]
    exact (congrArg (· ∈ S) (bottPush_planeTmul f v x (star y) a c)).mp (h _ _)
  have hd := closure_minimal (show (Submodule.span ℝ
      (range fun p : (unitPlane.{u}).alg.carrier × (unitPlane.{u}).alg.carrier =>
        p.1 * star p.2) : Set (unitPlane.{u}).alg.carrier) ⊆ (fun d' => F (L d')) ⁻¹' S from hgen)
    (hS.preimage hc)
    (RealCStar.mem_closure_span_mul_star_rclike (unitPlane.{u}).admissible.2.1 d)
  rw [← hL]
  exact hd

theorem tm_constElement_mem (S : Submodule ℝ (bottHilbert Y).V)
    (hS : IsClosed (S : Set (bottHilbert Y).V)) (h : ∀ x b, bottPush f x b ∈ S)
    (a : X.alg.carrier) (v : Plane2) (g : (planeObj Y).alg.carrier) :
    tm Y v (constElement Y (f.toHom a) g) ∈ S := by
  let F : (planeObj Y).alg.carrier →L[ℝ] (bottHilbert Y).V :=
    (HilbertTensor.tmul (planeModule Y) Plane2 v).comp (constCLM Y (f.toHom a))
  have hF (k : (planeObj Y).alg.carrier) : F k = tm Y v (constElement Y (f.toHom a) k) := by
    rfl
  have hgen : Submodule.span ℝ
      (range fun p : (unitPlane.{u}).alg.carrier × Y.alg.carrier => planeTmul Y p.1 p.2) ≤
      S.comap F.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨d, c⟩, rfl⟩
    change F (planeTmul Y d c) ∈ S
    rw [hF, constElement_planeTmul]
    exact tm_planeTmul_mem f S hS h a v d c
  rw [← hF]
  exact closure_minimal (show (Submodule.span ℝ
      (range fun p : (unitPlane.{u}).alg.carrier × Y.alg.carrier => planeTmul Y p.1 p.2) :
        Set (planeObj Y).alg.carrier) ⊆ F ⁻¹' S from hgen)
    (hS.preimage F.continuous) (mem_closure_planeTmul Y g)

theorem rep_mem_bottPush (a : X.alg.carrier) (y : (bottHilbert Y).V) :
    bottRepresentation Y (f.toHom a) y ∈ closure (Submodule.span ℝ
      (range fun p : (bottHilbert X).V × (planeObj Y).alg.carrier => bottPush f p.1 p.2) :
        Set (bottHilbert Y).V) := by
  let S : Submodule ℝ (bottHilbert Y).V := (Submodule.span ℝ
    (range fun p : (bottHilbert X).V × (planeObj Y).alg.carrier =>
      bottPush f p.1 p.2)).topologicalClosure
  have hS : IsClosed (S : Set (bottHilbert Y).V) := Submodule.isClosed_topologicalClosure _
  have h (x : (bottHilbert X).V) (b : (planeObj Y).alg.carrier) : bottPush f x b ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, b), rfl⟩)
  have hall : ∀ z : (bottHilbert Y).V,
      z ∈ S.comap (lift Y (aOp Y (f.toHom a))).val.toLinearMap := by
    refine mem_of_tmul Y _ (hS.preimage (lift Y (aOp Y (f.toHom a))).val.continuous) fun v g => ?_
    change (lift Y (aOp Y (f.toHom a))).val (tm Y v g) ∈ S
    rw [lift_tm]
    exact tm_constElement_mem f S hS h a v g
  have hy : (lift Y (aOp Y (f.toHom a))).val y ∈ (S : Set (bottHilbert Y).V) := hall y
  rwa [Submodule.topologicalClosure_coe] at hy

end Bost.KK.Bott11
