module

public import Bost.Criterion.Haar.Linear
public import Bost.MeyerNest.WeakMap

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

section Rotation

open KKCone

variable (F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) [F.Additive]
    (hF : ∀ {A B : Obj.{u} 𝕜 G} (g : EquivHom A B),
      Exact (F.map (ofHom (proj g))) (F.map (ofHom g)))
    (f : EquivHom X Y) (h : Subsingleton (F.obj (obj f)))

include hF h in
omit [F.Additive] in
theorem injective_of_cone : Function.Injective (F.map (ofHom f)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x, rfl⟩ := (hF f y).mp hy
  rw [h.elim x 0, map_zero]

theorem rotation_formula :
    F.map (ofHom (proj (proj (proj f)))) ≫ F.map (ofHom (retract f)) =
      -(F.map (ofHom (retract (proj f))) ≫ F.map (ofHom f.susp)) := by
  rw [← F.map_comp, ← retract_proj (proj f), Category.assoc, incl_retract,
    Preadditive.comp_neg, F.map_neg, F.map_comp]

include hF h in
theorem surjective_susp_of_cone : Function.Surjective (F.map (ofHom f.susp)) := by
  intro y
  let x := F.map (ofHom (embed f)) y
  obtain ⟨z, hz⟩ := (hF (proj (proj f)) x).mp (h.elim _ _)
  refine ⟨-F.map (ofHom (retract (proj f))) z, ?_⟩
  have hz' := congrArg (fun a => F.map (ofHom (retract f)) a) hz
  change (F.map (ofHom (proj (proj (proj f)))) ≫ F.map (ofHom (retract f))) z =
    (F.map (ofHom (embed f)) ≫ F.map (ofHom (retract f))) y at hz'
  rw [rotation_formula, ← F.map_comp (ofHom (embed f)), embed_retract, F.map_id] at hz'
  rw [map_neg]
  exact hz'

end Rotation

end Bost.Criterion.Haar
