module

public import Bost.Analytic.MappingCylinderBanach
public import Bost.LocallyCompact.HaarWeightedPath

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.IsometricAction

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (α : IsometricAction 𝕜 G A)

def diagonalProduct (β : IsometricAction 𝕜 G B) : IsometricAction 𝕜 G (A × B) where
  toMonoidHom :=
    { toFun := fun g => RingEquiv.prodCongr (α g) (β g)
      map_one' := RingEquiv.ext fun x => Prod.ext (α.one_apply x.1) (β.one_apply x.2)
      map_mul' := fun g h => RingEquiv.ext fun x =>
        Prod.ext (α.mul_apply g h x.1) (β.mul_apply g h x.2) }
  norm_toMonoidHom g x := by
    change max ‖α g x.1‖ ‖β g x.2‖=max ‖x.1‖ ‖x.2‖
    rw [α.norm_apply,β.norm_apply]
  smul_toMonoidHom g r x := Prod.ext (α.map_smul g r x.1) (β.map_smul g r x.2)

def restrictSubalgebra (S : NonUnitalSubalgebra 𝕜 A)
    (hS : ∀ g a, a ∈ S → α g a ∈ S) : IsometricAction 𝕜 G S where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := fun x => ⟨α g x.val,hS g x.val x.property⟩
          invFun := fun x => ⟨α g⁻¹ x.val,hS g⁻¹ x.val x.property⟩
          left_inv x := Subtype.ext (by
            change α g⁻¹ (α g x.val)=x.val
            rw [← α.mul_apply,inv_mul_cancel,α.one_apply])
          right_inv x := Subtype.ext (by
            change α g (α g⁻¹ x.val)=x.val
            rw [← α.mul_apply,mul_inv_cancel,α.one_apply])
          map_mul' x y := Subtype.ext (map_mul (α g) x.val y.val)
          map_add' x y := Subtype.ext (map_add (α g) x.val y.val) }
      map_one' := RingEquiv.ext fun x => Subtype.ext (α.one_apply x.val)
      map_mul' g h := RingEquiv.ext fun x => Subtype.ext (α.mul_apply g h x.val) }
  norm_toMonoidHom g x := α.norm_apply g x.val
  smul_toMonoidHom g r x := Subtype.ext (α.map_smul g r x.val)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
@[simp] theorem restrictSubalgebra_apply_val (S : NonUnitalSubalgebra 𝕜 A)
    (hS : ∀ g a, a ∈ S → α g a ∈ S) (g : G) (x : S) :
    (α.restrictSubalgebra S hS g x).val=α g x.val := rfl

variable [TopologicalSpace G]

instance diagonalProduct_stronglyContinuous (β : IsometricAction 𝕜 G B) [α.StronglyContinuous]
    [β.StronglyContinuous] : (α.diagonalProduct β).StronglyContinuous where
  continuous_orbit x := (StronglyContinuous.continuous_orbit (α := α) x.1).prodMk
    (StronglyContinuous.continuous_orbit (α := β) x.2)

instance restrictSubalgebra_stronglyContinuous [α.StronglyContinuous] (S : NonUnitalSubalgebra 𝕜 A)
    (hS : ∀ g a, a ∈ S → α g a ∈ S) : (α.restrictSubalgebra S hS).StronglyContinuous where
  continuous_orbit x := (StronglyContinuous.continuous_orbit (α := α) x.val).subtype_mk _

end Bost.IsometricAction

namespace Bost.Analytic.MappingCylinder

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (f : A →ₙₐ[𝕜] B) (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
    (hCov : ∀ g a, f (α g a)=β g (f a))

def action : IsometricAction 𝕜 G (mappingCylinder f) :=
  (α.diagonalProduct (sectionAction (J := I) β)).restrictSubalgebra (mappingCylinder f)
    (fun g x hx => by
      change x.2 1=f x.1 at hx
      change β g (x.2 1)=f (α g x.1)
      rw [hx,hCov])

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
@[simp] theorem action_fst (g : G) (x : mappingCylinder f) :
    (action f α β hCov g x).val.1=α g x.val.1 := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
@[simp] theorem action_snd (g : G) (x : mappingCylinder f) (t : I) :
    (action f α β hCov g x).val.2 t=β g (x.val.2 t) := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem head_equivariant (g : G) (x : mappingCylinder f) :
    head f (action f α β hCov g x)=β g (head f x) := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem project_equivariant (g : G) (x : mappingCylinder f) :
    project f (action f α β hCov g x)=α g (project f x) := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem const_equivariant (g : G) (a : A) :
    const f (α g a)=action f α β hCov g (const f a) :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => hCov g a))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem slide_equivariant (t : I) (g : G) (x : mappingCylinder f) :
    slide f t (action f α β hCov g x)=action f α β hCov g (slide f t x) :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))

def coneAction : IsometricAction 𝕜 G (cone f) :=
  (action f α β hCov).restrictSubalgebra (cone f) (fun g x hx => by
    change head f x=0 at hx
    change head f (action f α β hCov g x)=0
    rw [head_equivariant,hx,map_zero])

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem coneInclusion_equivariant (g : G) (x : cone f) :
    coneInclusion f (coneAction f α β hCov g x)=action f α β hCov g (coneInclusion f x) := rfl

variable [TopologicalSpace G] [α.StronglyContinuous] [β.StronglyContinuous]

instance action_stronglyContinuous : (action f α β hCov).StronglyContinuous := by
  unfold action
  infer_instance

instance coneAction_stronglyContinuous : (coneAction f α β hCov).StronglyContinuous := by
  unfold coneAction
  infer_instance

end Bost.Analytic.MappingCylinder
