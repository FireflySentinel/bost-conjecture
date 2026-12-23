module

public import Bost.Criterion.Universal.Stabilization
public import Bost.MeyerNest.KKCone.Projection
public import Bost.KK.Descent.Factorization.Kernel
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Topology.UnitInterval

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.Criterion
open KK Statement
universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

def starHom {X Y : StarObj.{u} 𝕜 G} (f : X ⟶ Y) :
    (X : Obj.{u} 𝕜 G).alg.carrier →⋆ₙₐ[𝕜] (Y : Obj.{u} 𝕜 G).alg.carrier :=
  EquivHom.toHom f

variable {D : Type w'} [Category.{w} D]

def HomotopyInvariant (F : StarObj.{u} 𝕜 G ⥤ D) : Prop :=
  ∀ ⦃X Y : StarObj.{u} 𝕜 G⦄
    (H : unitInterval → ((X : Obj.{u} 𝕜 G).alg.carrier →⋆ₙₐ[𝕜] (Y : Obj.{u} 𝕜 G).alg.carrier)),
    Continuous (fun p : unitInterval × (X : Obj.{u} 𝕜 G).alg.carrier => H p.1 p.2) →
    ∀ (hE : ∀ t g a, H t ((X : Obj.{u} 𝕜 G).alg.action g a) =
      (Y : Obj.{u} 𝕜 G).alg.action g (H t a)),
    F.map (X := X) (Y := Y) (EquivHom.mk (H 0) (hE 0)) = F.map (X := X) (Y := Y) (EquivHom.mk (H 1) (hE 1))

def Stable (F : StarObj.{u} 𝕜 G ⥤ D) : Prop :=
  (∀ (V : GHilbertSpace 𝕜 G) (X : StarObj.{u} 𝕜 G) (hV : ∀ g, V.U g V.unit = V.unit),
    IsIso (F.map (stabilizationCorner V X hV))) ∧
  ∀ (V W : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)
    (f : EquivHom (stabilization V X) (stabilization W X)),
    IsCorner V W X f → IsIso (F.map (X := stabilization V X) (Y := stabilization W X) f)

def SplitExact [Preadditive D] (F : StarObj.{u} 𝕜 G ⥤ D) : Prop :=
  ∀ ⦃I E Q : StarObj.{u} 𝕜 G⦄ (i : I ⟶ E) (p : E ⟶ Q) (s : Q ⟶ E),
    Function.Injective (starHom i) →
    (∀ e, starHom p e = 0 ↔ ∃ a, starHom i a = e) →
    (∀ q, starHom p (starHom s q) = q) →
    ∃ r : F.obj E ⟶ F.obj I, F.map i ≫ r = 𝟙 _ ∧ F.map s ≫ r = 0 ∧
      F.map i ≫ F.map p = 0 ∧ r ≫ F.map i + F.map p ≫ F.map s = 𝟙 _

variable [Preadditive D]

namespace SplitExact
open KK.Factorization
variable {F : StarObj.{u} 𝕜 G ⥤ D} (hF : SplitExact F)

structure Retract {I E Q : StarObj.{u} 𝕜 G}
    (i : I ⟶ E) (p : E ⟶ Q) (s : Q ⟶ E) where
  map : F.obj E ⟶ F.obj I
  incl_map : F.map i ≫ map = 𝟙 _
  sect_map : F.map s ≫ map = 0
  map_incl_add : map ≫ F.map i + F.map p ≫ F.map s = 𝟙 _

variable {X Y : Obj.{u} 𝕜 G} (p : EquivHom X Y) (s : EquivHom Y X)

def retract (hs : ∀ y, p.toHom (s.toHom y)=y) : Retract (F:=F) (Kernel.incl p) p s := by
  have he := hF (Kernel.incl p) p s
    (fun _ _ h => Subtype.ext h)
    (fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.property⟩) hs
  exact ⟨Classical.choose he,(Classical.choose_spec he).1,(Classical.choose_spec he).2.1,
    (Classical.choose_spec he).2.2.2⟩

theorem Retract.naturality {I E Q I' E' Q' : StarObj.{u} 𝕜 G}
    {i : I ⟶ E} {p : E ⟶ Q} {s : Q ⟶ E} {i' : I' ⟶ E'} {p' : E' ⟶ Q'} {s' : Q' ⟶ E'}
    (r : Retract (F:=F) i p s) (r' : Retract (F:=F) i' p' s')
    (k : I ⟶ I') (f : E ⟶ E') (l : Q ⟶ Q')
    (h₁ : i ≫ f=k ≫ i') (h₂ : s ≫ f=l ≫ s') : r.map ≫ F.map k=F.map f ≫ r'.map := by
  have hi : F.map i ≫ F.map f=F.map k ≫ F.map i' := by rw [← F.map_comp,← F.map_comp,h₁]
  have hs : F.map s ≫ F.map f=F.map l ≫ F.map s' := by rw [← F.map_comp,← F.map_comp,h₂]
  calc
    r.map ≫ F.map k = (r.map ≫ F.map i + F.map p ≫ F.map s) ≫ F.map f ≫ r'.map := by
      rw [Preadditive.add_comp,Category.assoc,Category.assoc,← Category.assoc (F.map i),hi,
        Category.assoc (F.map k),r'.incl_map,Category.comp_id,
        ← Category.assoc (F.map s),hs,Category.assoc (F.map l),r'.sect_map,comp_zero,comp_zero,add_zero]
    _ = F.map f ≫ r'.map := by rw [r.map_incl_add,Category.id_comp]

end SplitExact

end Bost.Criterion
