module

public import Bost.Criterion.Haar.ConeExact
public import Mathlib.Algebra.FiveLemma

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

universe w'

open KKCone

variable {V : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w'}}
    {F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}}
    (η : ∀ A, V.obj A →+ F.obj A)
    (hn : ∀ {A B : Obj.{u} 𝕜 G} (f : A ⟶ B) (x : V.obj A), η B (V.map f x) = F.map f (η A x))

variable [V.Additive] [F.Additive]

include hn in
theorem bijective_cone (hV : ConeExact V) (hF : ConeExact F)
    (f : EquivHom X Y) (hX : Function.Bijective (η X)) (hY : Function.Bijective (η Y))
    (hSX : Function.Bijective (η X.susp)) (hSY : Function.Bijective (η Y.susp)) :
    Function.Bijective (η (obj f)) := by
  have hc {A B : Obj.{u} 𝕜 G} (a : A ⟶ B) :
      (F.map a).hom.comp (η A) = (η B).comp (V.map a).hom :=
    AddMonoidHom.ext fun x => (hn a x).symm
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (hc (ofHom f.susp)) (hc (ofHom (incl f))) (hc (ofHom (proj f))) (hc (ofHom f))
    (susp_exact V hV f) (fiber_exact V hV f) (hV f)
    (susp_exact F hF f) (fiber_exact F hF f) (hF f)
    hSX.2 hSY hX hY.1

theorem ConeExact.suspension (hV : ConeExact V) : ConeExact (S ⋙ V) := by
  intro A B f x
  change V.map (S.map (ofHom f)) x = 0 ↔ ∃ t, V.map (S.map (ofHom (proj f))) t = x
  erw [suspension_map_ofHom,suspension_map_ofHom]
  have hh : IsIso (ofHom (retract f)) := ⟨⟨ofHom (embed f),retract_embed f,embed_retract f⟩⟩
  have hi := ((ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstance : IsIso (V.map (ofHom (retract f))))).1
  have hz : V.map (ofHom (incl (proj f))) x = 0 ↔ V.map (ofHom f.susp) x = 0 := by
    erw [← map_eq_zero_iff _ hi,← ConcreteCategory.comp_apply,← V.map_comp,incl_retract,
      V.map_neg]
    exact neg_eq_zero
  exact hz.symm.trans (susp_exact V hV (proj f) x)

end Bost.Criterion.Haar
