module

public import Bost.Criterion.Haar.Top

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

universe w'

variable {V : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w'}}
    {F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}}
    (η : ∀ A, V.obj A →+ F.obj A)
    (hn : ∀ {A B : Obj.{u} 𝕜 G} (f : A ⟶ B) (x : V.obj A), η B (V.map f x) = F.map f (η A x))

include hn in
theorem bijective_iso (e : X ≅ Y) (hX : Function.Bijective (η X)) :
    Function.Bijective (η Y) := by
  have hv := (ConcreteCategory.isIso_iff_bijective _).mp (inferInstance : IsIso (V.map e.hom))
  have hf := (ConcreteCategory.isIso_iff_bijective _).mp (inferInstance : IsIso (F.map e.hom))
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := hv.2 x
    obtain ⟨b,rfl⟩ := hv.2 y
    rw [hn,hn] at hxy
    exact congrArg (V.map e.hom) (hX.1 (hf.1 hxy))
  · intro y
    obtain ⟨x,rfl⟩ := hf.2 y
    obtain ⟨a,rfl⟩ := hX.2 x
    exact ⟨_,hn _ a⟩

variable [V.Additive] [F.Additive]

theorem map_pair {D : Obj.{u} 𝕜 G} (a : D ⟶ X) (b : D ⟶ Y)
    (u : X ⟶ D) (v : Y ⟶ D) (h : a ≫ u + b ≫ v = 𝟙 D) (x : V.obj D) :
    V.map u (V.map a x) + V.map v (V.map b x) = x := by
  have he := congrArg V.map h
  rw [V.map_add,V.map_comp,V.map_comp,V.map_id] at he
  exact ConcreteCategory.congr_hom he x

include hn in
theorem bijective_pair {D : Obj.{u} 𝕜 G} (a : D ⟶ X) (b : D ⟶ Y)
    (u : X ⟶ D) (v : Y ⟶ D) (h : a ≫ u + b ≫ v = 𝟙 D)
    (hX : Function.Bijective (η X)) (hY : Function.Bijective (η Y)) :
    Function.Bijective (η D) := by
  constructor
  · intro x y hxy
    have h₁ : V.map a x = V.map a y := hX.1 (by rw [hn,hn,hxy])
    have h₂ : V.map b x = V.map b y := hY.1 (by rw [hn,hn,hxy])
    exact (map_pair a b u v h x).symm.trans (by rw [h₁,h₂,map_pair a b u v h])
  · intro z
    obtain ⟨x,hx⟩ := hX.2 (F.map a z)
    obtain ⟨y,hy⟩ := hY.2 (F.map b z)
    refine ⟨V.map u x + V.map v y,?_⟩
    rw [map_add,hn,hn,hx,hy]
    exact map_pair a b u v h z

end Bost.Criterion.Haar
