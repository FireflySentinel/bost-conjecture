module

public import Bost.KK.HomomorphismHomotopy

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

namespace Obj

@[instance_reducible] def zeroStarRing : StarRing PUnit.{u + 1} where
  star _ := PUnit.unit
  star_involutive _ := rfl
  star_mul _ _ := rfl
  star_add _ _ := rfl

attribute [local instance] zeroStarRing

theorem zeroCStarRing : CStarRing PUnit.{u + 1} := ⟨fun _ => by simp⟩

@[instance_reducible] def zeroNormedSpace (𝕜 : Type) [NormedField 𝕜] : NormedSpace 𝕜 PUnit.{u + 1} where
  norm_smul_le _ _ := by simp

attribute [local instance] zeroCStarRing zeroNormedSpace

def zeroAction : IsometricAction 𝕜 G PUnit.{u + 1} where
  toMonoidHom :=
    { toFun := fun _ => RingEquiv.refl _
      map_one' := RingEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => RingEquiv.ext fun _ => rfl }
  norm_toMonoidHom _ _ := rfl
  smul_toMonoidHom _ _ _ := rfl

abbrev zeroAlg : GAlgebra.{u} 𝕜 G where
  carrier := PUnit.{u + 1}
  starModule := ⟨fun _ _ => rfl⟩
  scalarTower := ⟨fun _ _ _ => rfl⟩
  smulCommClass := ⟨fun _ _ _ => rfl⟩
  realTower := ⟨fun _ _ _ => rfl⟩
  realScalarTower := ⟨fun _ _ _ => rfl⟩
  realSMulCommClass := ⟨fun _ _ _ => rfl⟩
  action := zeroAction

omit [TopologicalSpace G] in
theorem zeroAlg_admissible : (zeroAlg : GAlgebra.{u} 𝕜 G).Admissible := by
  refine ⟨⟨fun _ _ => rfl⟩, fun a => ?_, inferInstance⟩
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  simp

def zero : Obj.{u} 𝕜 G where
  alg := zeroAlg
  admissible := zeroAlg_admissible
  continuous := ⟨fun _ => continuous_const⟩

instance zero_subsingleton : Subsingleton (zero : Obj.{u} 𝕜 G).alg.carrier :=
  inferInstanceAs (Subsingleton PUnit)

theorem subsingleton_of_zero (M : HilbertModule 𝕜 (zero : Obj.{u} 𝕜 G).alg.carrier) :
    Subsingleton M.V := by
  have h : ∀ z : M.V, z = 0 := fun z => by
    have hz := M.inner_norm z
    have h0 : ‖M.inner z z‖ = 0 := by rw [Subsingleton.elim (M.inner z z) 0, norm_zero]
    rw [h0] at hz
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz.symm)
  exact ⟨fun x y => by rw [h x, h y]⟩

def zeroTargetEquiv {X : Obj.{u} 𝕜 G} (c d : X.Cycle zero) :
    Group.CycleEquiv c.toKasparovCycle d.toKasparovCycle :=
  haveI := subsingleton_of_zero c.E.hilbert
  haveI := subsingleton_of_zero d.E.hilbert
  { map :=
      { toLinearEquiv := LinearEquiv.ofSubsingleton _ _
        continuous_toFun := continuous_of_const fun _ _ => Subsingleton.elim _ _
        continuous_invFun := continuous_of_const fun _ _ => Subsingleton.elim _ _ }
    right := fun _ _ => Subsingleton.elim _ _
    inner := fun _ _ => Subsingleton.elim _ _
    action := fun _ _ => Subsingleton.elim _ _
    grading := fun _ => Subsingleton.elim _ _
    representation := fun _ _ => Subsingleton.elim _ _
    operator := fun _ => Subsingleton.elim _ _ }

def toZero (X : Obj.{u} 𝕜 G) : EquivHom X zero := ⟨0, fun _ _ => rfl⟩

def fromZero (X : Obj.{u} 𝕜 G) : EquivHom zero X :=
  ⟨0, fun g _ => (map_zero (X.alg.action g)).symm⟩

end Obj

def EquivHom.zero (X Y : Obj.{u} 𝕜 G) : EquivHom X Y :=
  ⟨0, fun g _ => (map_zero (Y.alg.action g)).symm⟩

@[simp] theorem EquivHom.zero_apply (X Y : Obj.{u} 𝕜 G) (a : X.alg.carrier) :
    (EquivHom.zero X Y).toHom a = 0 := rfl

theorem EquivHom.zero_eq_comp (X Y : Obj.{u} 𝕜 G) :
    EquivHom.zero X Y = (Obj.toZero X).comp (Obj.fromZero Y) :=
  EquivHom.ext fun _ => rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace Obj

theorem cls_eq_of_target_zero {X : Obj.{u} 𝕜 G} (c d : X.Cycle zero) : cls c = cls d := by
  have : Fact (IsCStar 𝕜 (zero : Obj.{u} 𝕜 G).alg.carrier) := ⟨zero.admissible.2.1⟩
  exact (zeroTargetEquiv c d).mk_eq

instance subsingleton_hom_zero (X : Obj.{u} 𝕜 G) : Subsingleton (X ⟶ (zero : Obj.{u} 𝕜 G)) :=
  ⟨fun x y => by
    obtain ⟨c, rfl⟩ := cls_surjective x
    obtain ⟨d, rfl⟩ := cls_surjective y
    exact cls_eq_of_target_zero c d⟩

theorem isZero_zero : IsZero (zero : Obj.{u} 𝕜 G) :=
  (IsZero.iff_id_eq_zero _).mpr (Subsingleton.elim _ _)

end Obj

instance : HasZeroObject (Obj.{u} 𝕜 G) := ⟨⟨Obj.zero, Obj.isZero_zero⟩⟩

theorem ofHom_zero (X Y : Obj.{u} 𝕜 G) : ofHom (EquivHom.zero X Y) = 0 := by
  rw [EquivHom.zero_eq_comp, ofHom_comp, Obj.isZero_zero.eq_zero_of_tgt (ofHom (Obj.toZero X)),
    zero_comp]

end Bost.KK
