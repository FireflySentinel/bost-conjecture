module

public import Bost.KK.Orbit.Cosets
public import Bost.LocallyCompact.OpenInducedAction
public import Bost.LocallyCompact.InducedModuleOperators

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact TopologicalSpace CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)

instance inductionOpenSubgroupLocallyCompact : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

omit [LocallyCompactSpace G] [T2Space G] in
theorem stabilizer_origin_iff (g : G) : g ∈ MulAction.stabilizer G (origin U) ↔ g ∈ U := by
  constructor
  · intro hg
    apply (stabilizer_openCosetBase_iff U g).mp
    change g • openCosetBase U = openCosetBase U
    have h := congrArg (coordinates U) hg
    change coordinates U (g • origin U) = coordinates U (origin U) at h
    rw [coordinates_smul,origin,Equiv.apply_symm_apply] at h
    exact h
  · exact fixes_origin U g

def stabilizerOriginEquiv : MulAction.stabilizer G (origin U) ≃* U where
  toFun g := ⟨g.val,(stabilizer_origin_iff U g.val).mp g.property⟩
  invFun g := ⟨g.val,(stabilizer_origin_iff U g.val).mpr g.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

omit [LocallyCompactSpace G] [T2Space G] in
theorem continuous_stabilizerOriginEquiv : Continuous (stabilizerOriginEquiv U) :=
  continuous_subtype_val.subtype_mk _

def representatives (i : Cosets U) : G :=
  if i=origin U then 1 else openCosetRepresentative U (coordinates U i)

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem representatives_origin : representatives U (origin U)=1 := by
  simp [representatives]

omit [LocallyCompactSpace G] [T2Space G] in
theorem representatives_smul (i : Cosets U) : representatives U i • origin U=i := by
  by_cases hi : i=origin U
  · subst i
    rw [representatives_origin,one_smul]
  · apply (coordinates U).injective
    rw [coordinates_smul,show representatives U i=openCosetRepresentative U (coordinates U i) from ite_eq_right hi]
    rw [origin,Equiv.apply_symm_apply]
    change openCosetRepresentative U (coordinates U i) • openCosetBase U=coordinates U i
    exact openCosetRepresentative_smul U _

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem cocycle_origin (k : U) :
    stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U) (representatives_smul U) (k:G) (origin U))=k := by
  apply Subtype.ext
  change (inducedCocycle (origin U) (representatives U) (representatives_smul U) (k:G) (origin U)).val=k.val
  rw [inducedCocycle_val,fixes_origin U (k:G)⁻¹ (U.inv_mem k.property),representatives_origin,inv_one,one_mul,mul_one]

variable (X : Obj.{u} 𝕜 U)

def stabilizerAction : IsometricAction 𝕜 (MulAction.stabilizer G (origin U)) X.alg.carrier :=
  X.alg.action.pullbackGroup (stabilizerOriginEquiv U).toMonoidHom

def indAction : IsometricAction 𝕜 G C₀(Cosets U,X.alg.carrier) :=
  inducedAction (origin U) (representatives U) (representatives_smul U) (stabilizerAction U X)

local instance stabilizerAction_continuous : (stabilizerAction U X).StronglyContinuous :=
  X.continuous.pullbackGroup (stabilizerOriginEquiv U).toMonoidHom (continuous_stabilizerOriginEquiv U)

instance indAction_continuous : (indAction U X).StronglyContinuous :=
  inducedAction_stronglyContinuous (origin U) (representatives U) (representatives_smul U) (stabilizerAction U X)

abbrev indObj : Obj.{u} 𝕜 G where
  alg := { carrier := C₀(Cosets U,X.alg.carrier), action := indAction U X }
  admissible := by
    have := UniformSpace.secondCountable_of_separable X.alg.carrier
    refine ⟨⟨fun g a => ?_⟩,Suspension.isCStar_c0 X.admissible.2.1,
      inferInstanceAs (TopologicalSpace.SeparableSpace C₀(Cosets U,X.alg.carrier))⟩
    exact ZeroAtInftyContinuousMap.ext fun i => X.admissible.1.map_star _ _
  continuous := indAction_continuous U X

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem indAction_apply (g : G) (a : C₀(Cosets U,X.alg.carrier)) (i : Cosets U) :
    indAction U X g a i = X.alg.action (stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U) (representatives_smul U) g i)) (a (g⁻¹ • i)) := rfl

local notation "A" => X.alg.carrier

def baseIncludeHom : A →⋆ₙₐ[𝕜] (indObj U X).alg.carrier where
  toFun a := HilbertModule.singletonSection (origin U) a
  map_zero' := ZeroAtInftyContinuousMap.ext fun i => by
    change (if i=origin U then (0:A) else 0) = 0
    rw [ite_self]
  map_add' a b := ZeroAtInftyContinuousMap.ext fun i => by
    change (if i=origin U then a+b else 0) =
      (if i=origin U then a else 0)+(if i=origin U then b else 0)
    by_cases hi : i=origin U <;> simp [hi]
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun i => by
    change (if i=origin U then a*b else 0) =
      (if i=origin U then a else 0)*(if i=origin U then b else 0)
    by_cases hi : i=origin U <;> simp [hi]
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun i => by
    change (if i=origin U then r•a else 0)=r•(if i=origin U then a else 0)
    by_cases hi : i=origin U <;> simp [hi]
  map_star' a := ZeroAtInftyContinuousMap.ext fun i => by
    change (if i=origin U then star a else 0)=star (if i=origin U then a else 0)
    by_cases hi : i=origin U <;> simp [hi]


def baseInclude : EquivHom X ((indObj U X).res U.toSubgroup) where
  toHom := baseIncludeHom U X
  equivariant k a := by
    change (show C₀(Cosets U,A) from baseIncludeHom U X (X.alg.action k a)) =
      indAction U X k.val (baseIncludeHom U X a)
    apply ZeroAtInftyContinuousMap.ext
    intro i
    change baseIncludeHom U X (X.alg.action k a) i=indAction U X k.val (baseIncludeHom U X a) i
    rw [indAction_apply]
    change (if i=origin U then X.alg.action k a else 0)=
      X.alg.action (stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U)
        (representatives_smul U) k.val i)) (if k.val⁻¹ • i=origin U then a else 0)
    by_cases hi : i=origin U
    · subst i
      simp only [fixes_origin U k.val⁻¹ (U.inv_mem k.property),cocycle_origin,ite_true]
    · have hj : k.val⁻¹ • i ≠ origin U := by
        intro he
        apply hi
        calc i = k.val • (k.val⁻¹ • i) := (smul_inv_smul k.val i).symm
          _ = k.val • origin U := congrArg (k.val • ·) he
          _ = origin U := fixes_origin U k.val k.property
      rw [ite_eq_right hi,ite_eq_right hj,map_zero]

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem baseInclude_apply (a : A) (i : Cosets U) :
    (show C₀(Cosets U,A) from (baseInclude U X).toHom a) i = if i=origin U then a else 0 := rfl

variable {X₁ X₂ : Obj.{u} 𝕜 U}

def indSection (f : EquivHom X₁ X₂) (a : C₀(Cosets U,X₁.alg.carrier)) :
    C₀(Cosets U,X₂.alg.carrier) :=
  HilbertModule.sectionOfNormBound (fun i => f.toHom (a i)) a 1
    (fun i => by rw [one_mul]; exact f.norm_le (a i))

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem indSection_apply (f : EquivHom X₁ X₂) (a : C₀(Cosets U,X₁.alg.carrier)) (i : Cosets U) :
    indSection U f a i = f.toHom (a i) := rfl

def indHomRaw (f : EquivHom X₁ X₂) :
    C₀(Cosets U,X₁.alg.carrier) →⋆ₙₐ[𝕜] C₀(Cosets U,X₂.alg.carrier) where
  toFun := indSection U f
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero f.toHom
  map_add' a b := ZeroAtInftyContinuousMap.ext fun i => map_add f.toHom (a i) (b i)
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun i => map_mul f.toHom (a i) (b i)
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun i => map_smul f.toHom r (a i)
  map_star' a := ZeroAtInftyContinuousMap.ext fun i => map_star f.toHom (a i)

def indHom (f : EquivHom X₁ X₂) : EquivHom (indObj U X₁) (indObj U X₂) where
  toHom := indHomRaw U f
  equivariant g a := by
    change indSection U f (indAction U X₁ g a) = indAction U X₂ g (indSection U f a)
    apply ZeroAtInftyContinuousMap.ext
    intro i
    change f.toHom (indAction U X₁ g a i) = indAction U X₂ g (indSection U f a) i
    simp only [indAction_apply,indSection_apply]
    exact f.equivariant _ _

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem indHom_apply (f : EquivHom X₁ X₂) (a : (indObj U X₁).alg.carrier) (i : Cosets U) :
    (indHom U f).toHom a i=f.toHom (a i) := rfl

variable (Y : Obj.{u} 𝕜 G)

def twistSection (a : C₀(Cosets U,Y.alg.carrier)) : C₀(Cosets U,Y.alg.carrier) :=
  HilbertModule.sectionOfNormBound (fun i => Y.alg.action (representatives U i) (a i)) a 1
    (fun i => by rw [Y.alg.action.norm_apply,one_mul])

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem twistSection_apply (a : C₀(Cosets U,Y.alg.carrier)) (i : Cosets U) :
    twistSection U Y a i=Y.alg.action (representatives U i) (a i) := rfl

def twistHomRaw : C₀(Cosets U,Y.alg.carrier) →⋆ₙₐ[𝕜] C₀(Cosets U,Y.alg.carrier) where
  toFun := twistSection U Y
  map_zero' := ZeroAtInftyContinuousMap.ext fun i => map_zero (Y.alg.action (representatives U i))
  map_add' a b := ZeroAtInftyContinuousMap.ext fun i => map_add (Y.alg.action (representatives U i)) (a i) (b i)
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun i => map_mul (Y.alg.action (representatives U i)) (a i) (b i)
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun i => Y.alg.action.map_smul (representatives U i) r (a i)
  map_star' a := ZeroAtInftyContinuousMap.ext fun i => Y.admissible.1.map_star (representatives U i) (a i)

def twistHom : EquivHom (indObj U (Y.res U.toSubgroup)) (obj (Cosets U) Y) where
  toHom := twistHomRaw U Y
  equivariant g a := by
    change twistSection U Y (indAction U (Y.res U.toSubgroup) g a) =
      diagonalC0Action Y.alg.action g (twistSection U Y a)
    apply ZeroAtInftyContinuousMap.ext
    intro i
    let z : Y.alg.carrier := (show C₀(Cosets U,Y.alg.carrier) from a) (g⁻¹ • i)
    let k := (inducedCocycle (origin U) (representatives U) (representatives_smul U) g i).val
    change Y.alg.action (representatives U i) (Y.alg.action k z) =
      Y.alg.action g (Y.alg.action (representatives U (g⁻¹ • i)) z)
    have he : representatives U i*k=g*representatives U (g⁻¹ • i) := by
      dsimp only [k]
      rw [inducedCocycle_val]
      group
    calc
      _ = Y.alg.action (representatives U i*k) z := (Y.alg.action.mul_apply _ _ _).symm
      _ = Y.alg.action (g*representatives U (g⁻¹ • i)) z := congrArg (fun t => Y.alg.action t z) he
      _ = _ := Y.alg.action.mul_apply _ _ _

omit [T2Space G] in
@[simp] theorem twistHom_apply (a : (indObj U (Y.res U.toSubgroup)).alg.carrier) (i : Cosets U) :
    (show C₀(Cosets U,Y.alg.carrier) from (twistHom U Y).toHom a) i=Y.alg.action (representatives U i) (a i) := rfl

end Bost.KK.Orbit
