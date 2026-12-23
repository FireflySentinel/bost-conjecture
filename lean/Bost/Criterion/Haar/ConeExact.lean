module

public import Bost.Criterion.Haar.ConeRotation

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open KKCone

def ConeExact (F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) : Prop :=
  ∀ {A B : Obj.{u} 𝕜 G} (g : EquivHom A B), Exact (F.map (ofHom (proj g))) (F.map (ofHom g))

variable (F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) [F.Additive]
    (hF : ConeExact F) (f : EquivHom X Y)

include hF in
theorem fiber_exact : Exact (F.map (ofHom (incl f))) (F.map (ofHom (proj f))) := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (hF (proj f) x).mp hx
    rw [← retract_proj,F.map_comp] at ha
    exact ⟨_,ha⟩
  · rintro ⟨y,rfl⟩
    rw [← ConcreteCategory.comp_apply,← F.map_comp,incl_proj,F.map_zero]
    rfl

include hF in
theorem fiber_surjective (hi : Function.Injective (F.map (ofHom f))) :
    Function.Surjective (F.map (ofHom (incl f))) := by
  intro y
  apply (fiber_exact F hF f y).mp
  apply hi
  rw [map_zero]
  exact (hF f _).mpr ⟨y,rfl⟩

include hF in
theorem susp_exact : Exact (F.map (ofHom f.susp)) (F.map (ofHom (incl f))) := by
  intro y
  constructor
  · intro hy
    let x := F.map (ofHom (embed f)) y
    have hx : F.map (ofHom (proj (proj f))) x = 0 := by
      change (F.map (ofHom (embed f)) ≫ F.map (ofHom (proj (proj f)))) y = 0
      rw [← F.map_comp,← retract_proj,← Category.assoc,embed_retract,Category.id_comp,hy]
    obtain ⟨z,hz⟩ := (hF (proj (proj f)) x).mp hx
    refine ⟨-F.map (ofHom (retract (proj f))) z, ?_⟩
    have hz' := congrArg (fun a => F.map (ofHom (retract f)) a) hz
    change (F.map (ofHom (proj (proj (proj f)))) ≫ F.map (ofHom (retract f))) z =
      (F.map (ofHom (embed f)) ≫ F.map (ofHom (retract f))) y at hz'
    rw [rotation_formula, ← F.map_comp (ofHom (embed f)), embed_retract, F.map_id] at hz'
    rw [map_neg]
    exact hz'
  · rintro ⟨x,rfl⟩
    rw [← ConcreteCategory.comp_apply,← F.map_comp,susp_incl,F.map_zero]
    rfl

end Bost.Criterion.Haar
