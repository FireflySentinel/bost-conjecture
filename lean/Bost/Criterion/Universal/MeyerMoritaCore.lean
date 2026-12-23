module

public import Bost.Criterion.Universal.MeyerMoritaBase
public import Bost.Criterion.Universal.HilbertTensorScalar
public import Bost.Criterion.Universal.RegularizedReverse
public import Bost.Criterion.Universal.ScalarHilbertSum
public import Bost.Criterion.Universal.ModuleCornerInverse
public import Bost.Criterion.Universal.ModuleEmbeddingNaturality

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Criterion.Universal

open KK Statement Analytic

universe u v w w'

private theorem square_isIso {D : Type*} [Category D] {A B C E : D}
    (f : A ⟶ B) (g : C ⟶ E) (a : A ⟶ C) (b : B ⟶ E)
    [IsIso g] [IsIso a] [IsIso b] (h : f≫b=a≫g) : IsIso f := by
  have e : f=a≫g≫inv b := by
    rw [← Category.assoc,← h,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rw [e]
  infer_instance

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] (F : StarObj.{u} 𝕜 G ⥤ D)

local instance stabilizedModuleCornerFact {X : Obj.{u} 𝕜 G} : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

structure StabilizedModuleCorners : Prop where
  fixed : ∀ {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
    [E.StronglyContinuous] [SeparableSpace E.hilbert.V] (V : GHilbertSpace 𝕜 G)
    (hv : ∀ g, V.U g V.unit=V.unit),
    IsIso (F.map (X:=compactObj E) (Y:=compactObj (HilbertTensor.equivariant V E))
      (HilbertTensor.scalarEmbedding E V V.unit V.norm_unit hv).corner)
  inclusion : ∀ {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
    [E.StronglyContinuous] [SeparableSpace E.hilbert.V] (V W : GHilbertSpace 𝕜 G)
    (i : V.H →ₗᵢ[𝕜] W.H) (hi : ∀ g x, i (V.U g x)=W.U g (i x)),
    IsIso (F.map (X:=compactObj (HilbertTensor.equivariant V E))
      (Y:=compactObj (HilbertTensor.equivariant W E)) (HilbertTensorScalar.tensorEmbedding E V W i hi).corner)

variable {F} (hH : HomotopyInvariant F) (hS : StabilizedModuleCorners F)
  {X : Obj.{u} 𝕜 G} {E N : EquivariantHilbertModule.{u} X.alg.action}
  [E.StronglyContinuous] [N.StronglyContinuous] [SeparableSpace E.hilbert.V] [SeparableSpace N.hilbert.V]

local instance meyerMoritaFunctorCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local notation "T" => infiniteTrivial (𝕜:=𝕜) G
local notation "K" => compactObj E
local notation "L" => compactObj N

set_option backward.isDefEq.respectTransparency false

include hH hS in
theorem endo_corner_map_id (i : ModuleEmbedding E E) :
    F.map (X:=K) (Y:=K) i.corner=𝟙 _ := by
  have hfix : ∀ g, (T).U g (T).unit=(T).unit := by intro g; rfl
  let w : (T).H := infiniteBasis (𝕜:=𝕜) (0,1)
  have hw : ‖w‖=1 := (infiniteBasis (𝕜:=𝕜)).orthonormal.1 (0,1)
  have hwfix : ∀ g, (T).U g w=w := by intro g; rfl
  have horth : inner 𝕜 (T).unit w=0 := by
    change inner 𝕜 (infiniteBasis (𝕜:=𝕜) (0,0)) (infiniteBasis (𝕜:=𝕜) (0,1))=0
    exact (infiniteBasis (𝕜:=𝕜)).orthonormal.2 (by decide)
  have h := ModuleEmbedding.corner_eq_of_stabilized_iso hH i (ModuleEmbedding.refl E)
    (T) (T).unit w (T).norm_unit hw hfix hwfix horth (hS.fixed E (T) hfix)
  rw [ModuleEmbedding.refl_corner] at h
  exact h.trans (F.map_id K)

include hH hS in
theorem corner_map_isIso_of_reverse (i : ModuleEmbedding E N) (j : ModuleEmbedding N E) :
    IsIso (F.map (X:=K) (Y:=L) i.corner) :=
  ModuleEmbedding.corner_isIso_of_reverse i j (endo_corner_map_id hH hS) (endo_corner_map_id hH hS)

include hS in
theorem unstabilizeFixed (i : ModuleEmbedding E N) (V : GHilbertSpace 𝕜 G)
    (hv : ∀ g, V.U g V.unit=V.unit)
    (h : IsIso (F.map (X:=compactObj (HilbertTensor.equivariant V E)) (Y:=compactObj (HilbertTensor.equivariant V N)) (i.tensorEmbedding V).corner)) :
    IsIso (F.map (X:=K) (Y:=L) i.corner) := by
  let K' := compactObj (HilbertTensor.equivariant V E)
  let L' := compactObj (HilbertTensor.equivariant V N)
  let a := (HilbertTensor.scalarEmbedding E V V.unit V.norm_unit hv).corner
  let b := (HilbertTensor.scalarEmbedding N V V.unit V.norm_unit hv).corner
  let f := i.corner
  let g := (i.tensorEmbedding V).corner
  have : IsIso (F.map (X:=K) (Y:=K') a) := hS.fixed E V hv
  have : IsIso (F.map (X:=L) (Y:=L') b) := hS.fixed N V hv
  let := h
  have hs : a.comp g=f.comp b := ModuleEmbedding.tensorEmbedding_fixed_comm i V V.unit V.norm_unit hv
  have hs' : F.map (X:=K) (Y:=L) f≫F.map (X:=L) (Y:=L') b =
      F.map (X:=K) (Y:=K') a≫F.map (X:=K') (Y:=L') g :=
    (F.map_comp (X:=K) (Y:=L) (Z:=L') f b).symm.trans
      ((congrArg (fun q : EquivHom K L' => F.map (X:=K) (Y:=L') q) hs.symm).trans
        (F.map_comp (X:=K) (Y:=K') (Z:=L') a g))
  exact square_isIso _ _ _ _ hs'

include hS in
theorem enlargeScalar (i : ModuleEmbedding E N) (V W : GHilbertSpace 𝕜 G)
    (j : V.H →ₗᵢ[𝕜] W.H) (hj : ∀ g x, j (V.U g x)=W.U g (j x))
    (h : IsIso (F.map (X:=compactObj (HilbertTensor.equivariant V E)) (Y:=compactObj (HilbertTensor.equivariant V N)) (i.tensorEmbedding V).corner)) :
    IsIso (F.map (X:=compactObj (HilbertTensor.equivariant W E)) (Y:=compactObj (HilbertTensor.equivariant W N)) (i.tensorEmbedding W).corner) := by
  let K₁ := compactObj (HilbertTensor.equivariant V E)
  let L₁ := compactObj (HilbertTensor.equivariant V N)
  let K₂ := compactObj (HilbertTensor.equivariant W E)
  let L₂ := compactObj (HilbertTensor.equivariant W N)
  let a : EquivHom K₁ K₂ := (HilbertTensorScalar.tensorEmbedding E V W j hj).corner
  let b : EquivHom L₁ L₂ := (HilbertTensorScalar.tensorEmbedding N V W j hj).corner
  let f : EquivHom K₁ L₁ := (i.tensorEmbedding V).corner
  let g : EquivHom K₂ L₂ := (i.tensorEmbedding W).corner
  have : IsIso (F.map (X:=K₁) (Y:=K₂) a) := hS.inclusion E V W j hj
  have : IsIso (F.map (X:=L₁) (Y:=L₂) b) := hS.inclusion N V W j hj
  let := h
  have hs : f.comp b=a.comp g := ModuleEmbedding.tensorEmbedding_scalar_comm i V W j hj
  have hs' : F.map (X:=K₁) (Y:=L₁) f≫F.map (X:=L₁) (Y:=L₂) b =
      F.map (X:=K₁) (Y:=K₂) a≫F.map (X:=K₂) (Y:=L₂) g :=
    (F.map_comp (X:=K₁) (Y:=L₁) (Z:=L₂) f b).symm.trans
      ((congrArg (fun q : EquivHom K₁ L₂ => F.map (X:=K₁) (Y:=L₂) q) hs).trans
        (F.map_comp (X:=K₁) (Y:=K₂) (Z:=L₂) a g))
  have e : F.map (X:=K₂) (Y:=L₂) g =
      inv (F.map (X:=K₁) (Y:=K₂) a)≫F.map (X:=K₁) (Y:=L₁) f≫F.map (X:=L₁) (Y:=L₂) b := by
    rw [← Category.assoc _ (F.map (X:=K₁) (Y:=L₁) f),Category.assoc,hs',IsIso.inv_hom_id_assoc]
  rw [e]
  infer_instance

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [Preadditive D]

include hH hS in
omit [Preadditive D] in
theorem stabilized_module_moritaStable : MoritaStable F := by
  intro X C
  let E := selfEquivariantModule X.alg.action
  let N := C.E
  let : E.StronglyContinuous := selfEquivariantContinuous X
  let : N.StronglyContinuous := C.strong
  let : SeparableSpace E.hilbert.V := inferInstanceAs (SeparableSpace X.alg.carrier)
  let : SeparableSpace N.hilbert.V := C.separable
  let i := selfEmbedding C
  let R := regularAny (𝕜:=𝕜) G
  let W := adjoinTrivial R
  let : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  let : (HilbertTensor.equivariant (T) (selfEquivariantModule X.alg.action)).StronglyContinuous :=
    HilbertTensor.moduleContinuous (T) (selfEquivariantModule X.alg.action)
  let : (HilbertTensor.equivariant (T) C.E).StronglyContinuous :=
    HilbertTensor.moduleContinuous (T) C.E
  let : (HilbertTensor.equivariant R (HilbertTensor.equivariant (T) (selfEquivariantModule X.alg.action))).StronglyContinuous :=
    HilbertTensor.moduleContinuous R (HilbertTensor.equivariant (T) (selfEquivariantModule X.alg.action))
  let : (HilbertTensor.equivariant R (HilbertTensor.equivariant (T) C.E)).StronglyContinuous :=
    HilbertTensor.moduleContinuous R (HilbertTensor.equivariant (T) C.E)
  let : SeparableSpace (HilbertTensor.equivariant (T) (selfEquivariantModule X.alg.action)).hilbert.V :=
    HilbertTensor.moduleSeparable (T) (selfEquivariantModule X.alg.action)
  let : SeparableSpace (HilbertTensor.equivariant (T) C.E).hilbert.V :=
    HilbertTensor.moduleSeparable (T) C.E
  let : SeparableSpace (HilbertTensor.equivariant R (HilbertTensor.equivariant (T) (selfEquivariantModule X.alg.action))).hilbert.V :=
    HilbertTensor.moduleSeparable R (HilbertTensor.equivariant (T) (selfEquivariantModule X.alg.action))
  let : SeparableSpace (HilbertTensor.equivariant R (HilbertTensor.equivariant (T) C.E)).hilbert.V :=
    HilbertTensor.moduleSeparable R (HilbertTensor.equivariant (T) C.E)
  have hw : ∀ g, W.U g W.unit=W.unit := by
    intro g
    change WithLp.toLp 2 (R.U g 0,(1:𝕜))=WithLp.toLp 2 (0,(1:𝕜))
    rw [map_zero]
  obtain ⟨j⟩ := exists_regularizedReverse C.E
  have h₀ := corner_map_isIso_of_reverse hH hS ((i.tensorEmbedding (T)).tensorEmbedding R) j
  have h₁ := enlargeScalar hS (i.tensorEmbedding (T)) R W (adjoinTrivialInl R) (adjoinTrivialInl_equivariant R) h₀
  have h₂ := unstabilizeFixed hS (i.tensorEmbedding (T)) W hw h₁
  have h₃ := unstabilizeFixed hS i (T) (by intro g; rfl) h₂
  let := h₃
  have : IsIso (F.map (X:=X) (Y:=compactObj E) (selfCompactHom X)) := (F.mapIso (selfCompactIso X)).isIso_hom
  have he : F.map (X:=X) (Y:=compactObj N) C.corner =
      F.map (X:=X) (Y:=compactObj E) (selfCompactHom X)≫ F.map (X:=compactObj E) (Y:=compactObj N) i.corner :=
     (congrArg (fun f : EquivHom X (compactObj N) => F.map (X:=X) (Y:=compactObj N) f) (selfEmbedding_corner C)).symm.trans
      (F.map_comp (X:=X) (Y:=compactObj E) (Z:=compactObj N) (selfCompactHom X) i.corner)
  rw [he]
  infer_instance

end Bost.Criterion.Universal
