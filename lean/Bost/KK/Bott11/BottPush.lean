module

public import Bost.KK.Bott11.BottEssential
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

local instance pushFact (X : Obj.{u} ℝ G) : Fact (IsCStar ℝ (planeObj X).alg.carrier) :=
  ⟨(planeObj X).admissible.2.1⟩

variable {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)

theorem planeHom_planeTmul (d : (unitPlane.{u}).alg.carrier) (a : X.alg.carrier) :
    (planeHom f).toHom (planeTmul X d a) = planeTmul Y d (f.toHom a) :=
  val_ext Y fun t => by
    change (complexHom f).toHom (valHom d t • (form X).ι a) = valHom d t • (form Y).ι (f.toHom a)
    rw [map_smul, complexHom_ι]

def pushTensor : (bottHilbert X).V →L[ℝ] (bottHilbert Y).V :=
  coeffMap Plane2 (planeHom f).toHom (planeHom f).norm_le

theorem pushTensor_tm (v : Plane2) (g : (planeObj X).alg.carrier) :
    pushTensor f (tm X v g) = tm Y v ((planeHom f).toHom g) :=
  coeffMap_tmul Plane2 (planeHom f).toHom (planeHom f).norm_le v g

theorem pushTensor_amp (m : Matrix (Fin 2) (Fin 2) ℝ) (x : (bottHilbert X).V) :
    (amp Y m).val (pushTensor f x) = pushTensor f ((amp X m).val x) := by
  have he : (amp Y m).val.comp (pushTensor f) = (pushTensor f).comp (amp X m).val := by
    apply ext_tmul_to Plane2
    intro v g
    change (amp Y m).val (pushTensor f (tm X v g)) = pushTensor f ((amp X m).val (tm X v g))
    rw [pushTensor_tm, amp_tm, amp_tm, pushTensor_tm]
  exact DFunLike.congr_fun he x

theorem pushTensor_lift (T : (planeModule X).adjointable) (T' : (planeModule Y).adjointable)
    (h : ∀ g : (planeObj X).alg.carrier,
      T'.val ((planeHom f).toHom g) = (planeHom f).toHom (T.val g))
    (x : (bottHilbert X).V) :
    (lift Y T').val (pushTensor f x) = pushTensor f ((lift X T).val x) := by
  have he : (lift Y T').val.comp (pushTensor f) = (pushTensor f).comp (lift X T).val := by
    apply ext_tmul_to Plane2
    intro v g
    change (lift Y T').val (pushTensor f (tm X v g)) = pushTensor f ((lift X T).val (tm X v g))
    rw [pushTensor_tm, lift_tm, lift_tm, pushTensor_tm]
    exact congrArg (tm Y v) (h g)
  exact DFunLike.congr_fun he x

theorem pushTensor_multiplier (m : Multiplier) (x : (bottHilbert X).V) :
    (lift Y (mulMultiplier Y m)).val (pushTensor f x) =
      pushTensor f ((lift X (mulMultiplier X m)).val x) :=
  pushTensor_lift f _ _ (fun g => val_ext Y fun t =>
    (map_smul (complexHom f).toHom (m.toFun t) (val X g t)).symm) x

theorem pushTensor_const (a : X.alg.carrier) (x : (bottHilbert X).V) :
    (lift Y (aOp Y (f.toHom a))).val (pushTensor f x) =
      pushTensor f ((lift X (aOp X a)).val x) :=
  pushTensor_lift f _ _ (fun g => val_ext Y fun t => by
    change (form Y).ι (f.toHom a) * (complexHom f).toHom (val X g t) =
      (complexHom f).toHom ((form X).ι a * val X g t)
    rw [map_mul, complexHom_ι]) x

theorem pushTensor_operator (x : (bottHilbert X).V) :
    (bottOperator Y).val (pushTensor f x) = pushTensor f ((bottOperator X).val x) := by
  change (amp Y upperMatrix).val ((lift Y (wOp Y)).val (pushTensor f x)) +
      (amp Y lowerMatrix).val ((lift Y (wBarOp Y)).val (pushTensor f x)) =
    pushTensor f ((amp X upperMatrix).val ((lift X (wOp X)).val x) +
      (amp X lowerMatrix).val ((lift X (wBarOp X)).val x))
  rw [map_add, show (lift Y (wOp Y)).val (pushTensor f x) =
      pushTensor f ((lift X (wOp X)).val x) from pushTensor_multiplier f bottFunction x,
    show (lift Y (wBarOp Y)).val (pushTensor f x) =
      pushTensor f ((lift X (wBarOp X)).val x) from
        pushTensor_multiplier f bottFunction.conjugate x,
    pushTensor_amp, pushTensor_amp]

theorem pushTensor_action (k : G) (x : (bottHilbert X).V) :
    (bottModule Y).act k (pushTensor f x) = pushTensor f ((bottModule X).act k x) := by
  let aX := ((bottModule X).act k).toLinearIsometry.toContinuousLinearMap
  let aY := ((bottModule Y).act k).toLinearIsometry.toContinuousLinearMap
  have he : aY.comp (pushTensor f) = (pushTensor f).comp aX := by
    apply ext_tmul_to Plane2
    intro v g
    change (bottModule Y).act k (pushTensor f (tm X v g)) =
      pushTensor f ((bottModule X).act k (tm X v g))
    have hX : (bottModule X).act k (tm X v g) = tm X v ((planeObj X).alg.action k g) :=
      tensor_act_tmul (planeObj X) Plane2 baseVector norm_baseVector k v g
    have hY (g' : (planeObj Y).alg.carrier) :
        (bottModule Y).act k (tm Y v g') = tm Y v ((planeObj Y).alg.action k g') :=
      tensor_act_tmul (planeObj Y) Plane2 baseVector norm_baseVector k v g'
    rw [pushTensor_tm, hY, hX, pushTensor_tm, (planeHom f).equivariant]
  exact DFunLike.congr_fun he x

end Bost.KK.Bott11
