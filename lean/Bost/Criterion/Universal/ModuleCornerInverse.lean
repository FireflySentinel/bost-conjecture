module

public import Bost.Criterion.Universal.ModuleCornerFunctor

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.ModuleEmbedding

open KK Statement Analytic

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] {F : StarObj.{u} 𝕜 G ⥤ D}
  {X : Obj.{u} 𝕜 G} {E N : EquivariantHilbertModule.{u} X.alg.action}
  [E.StronglyContinuous] [N.StronglyContinuous] [SeparableSpace E.hilbert.V] [SeparableSpace N.hilbert.V]

def refl (E : EquivariantHilbertModule.{u} X.alg.action) : ModuleEmbedding E E where
  map := ContinuousLinearMap.id 𝕜 E.hilbert.V
  adjoint := ContinuousLinearMap.id 𝕜 E.hilbert.V
  adjoint_inner _ _ := rfl
  left_inverse _ := rfl
  equivariant _ _ := rfl

theorem refl_corner : (refl E).corner=EquivHom.id (compactObj E) := by
  apply EquivHom.ext
  intro T
  apply Subtype.ext
  apply Subtype.ext
  ext x
  rfl

theorem corner_isIso_of_reverse (i : ModuleEmbedding E N) (j : ModuleEmbedding N E)
    (hEE : ∀ (k : ModuleEmbedding E E), F.map (X:=compactObj E) (Y:=compactObj E) k.corner=𝟙 _)
    (hNN : ∀ (k : ModuleEmbedding N N), F.map (X:=compactObj N) (Y:=compactObj N) k.corner=𝟙 _) :
    IsIso (F.map (X:=compactObj E) (Y:=compactObj N) i.corner) where
  out := ⟨F.map j.corner, by
    have h := hEE (i.comp j)
    rw [corner_comp] at h
    change F.map (X:=compactObj E) (Y:=compactObj E) (i.corner ≫ j.corner)=_ at h
    exact (F.map_comp (X:=compactObj E) (Y:=compactObj N) (Z:=compactObj E) i.corner j.corner).symm.trans h, by
    have h := hNN (j.comp i)
    rw [corner_comp] at h
    change F.map (X:=compactObj N) (Y:=compactObj N) (j.corner ≫ i.corner)=_ at h
    exact (F.map_comp (X:=compactObj N) (Y:=compactObj E) (Z:=compactObj N) j.corner i.corner).symm.trans h⟩

end Bost.Criterion.Universal.ModuleEmbedding
