module

public import Bost.Criterion.Haar.ConeExact
public import Bost.KK.SuspensionFullyFaithful
public import Bost.MeyerNest.KKCone
public import Bost.MeyerNest.StableLocalizing
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Algebra.Homology.ShortComplex.Ab

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Criterion.Haar

open KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "K" => Obj.{u} 𝕜 G
local notation "S" => (KK.suspension : K ⥤ K)
local notation "C" => Stable.Stab S
local notation "D" => (KKCone.coneClass : Stable.ConeClass S)
local notation "E" => CategoryTheory.Functor.asEquivalence (Stable.incl S 0)

local instance haarActualKKPretriangulated : Pretriangulated C := (D).pretriangulated

def stabilizedFunctor (F : K ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} :=
  (E).inverse ⋙ F

def stabilizedFunctor_restriction (F : K ⥤ AddCommGrpCat.{w}) :
    Stable.incl S 0 ⋙ stabilizedFunctor F ≅ F :=
  (Functor.associator (E).functor (E).inverse F).symm ≪≫
    Functor.isoWhiskerRight (E).unitIso.symm F ≪≫ Functor.leftUnitor F

theorem stabilizedFunctor_preservesCoproduct (F : K ⥤ AddCommGrpCat.{w}) {I : Type*} (X : I → C)
    (hF : PreservesColimit (Discrete.functor ((E).inverse.obj ∘ X)) F) :
    PreservesColimit (Discrete.functor X) (stabilizedFunctor F) := by
  let : PreservesColimit (Discrete.functor X ⋙ (E).inverse) F :=
    preservesColimit_of_iso_diagram F (Discrete.compNatIsoDiscrete X (E).inverse).symm
  change PreservesColimit (Discrete.functor X) ((E).inverse ⋙ F)
  infer_instance

private def basicThirdArrowIso {K₀ : Type*} [Category K₀] [Preadditive K₀]
    (σ : K₀ ⥤ K₀) [σ.Additive] (d : Stable.CTri σ) :
    Arrow.mk ((Stable.incl σ 0).map d.w) ≅ Arrow.mk (Stable.basicTri σ d 0).mor₃ := by
  refine Arrow.isoMk' _ _ (Iso.refl _) (Stable.suspIso σ d.B 0 (0 - 1) (by simp)) ?_
  change 𝟙 (Stable.mk σ d.A 0) ≫
      Stable.homOf (A := d.A) (B := σ.obj d.B) (n := 0) (m := 0 - 1) σ (1, 0)
        (σ.map d.w) (by simp) =
    Stable.homOf (A := d.A) (B := d.B) (n := 0) (m := 0) σ (0, 0) d.w (by simp) ≫
      Stable.homOf (A := d.B) (B := σ.obj d.B) (n := 0) (m := 0 - 1) σ (1, 0)
        (𝟙 (σ.obj d.B)) (by simp)
  rw [Category.id_comp, Stable.homOf₀_comp_homOf₁]
  refine Stable.homOf_congr σ rfl (heq_of_eq ?_) _ _
  exact (Category.comp_id _).symm

private theorem basicDistinguished {X Y : K} (f : EquivHom X Y) :
    Stable.basicTri S (KKCone.tri f) 0 ∈ distTriang C :=
  (D).mem_distTriang (KKCone.tri f)
    ⟨_,⟨X,Y,f,rfl⟩,⟨Stable.CTri.Iso.refl (KKCone.tri f)⟩⟩ 0

private theorem exists_basicIso (T : Triangle C) (hT : T ∈ distTriang C) :
    ∃ (X Y : K) (f : EquivHom X Y), Nonempty (T ≅ Stable.basicTri S (KKCone.tri f) 0) := by
  let w := (E).inverse.map T.mor₃
  let a : Arrow.mk ((E).functor.map w) ≅ Arrow.mk T.mor₃ :=
    Arrow.isoMk' _ _ ((E).counitIso.app T.obj₃) ((E).counitIso.app (T.obj₁⟦(1 : ℤ)⟧))
      ((E).counitIso.hom.naturality T.mor₃).symm
  obtain ⟨d,⟨X,Y,f,rfl⟩,⟨hd⟩⟩ := KKCone.cocone_gen w
  let T' := Stable.basicTri S (KKCone.tri f) 0
  let e : Arrow.mk T.mor₃ ≅ Arrow.mk T'.mor₃ :=
    a.symm ≪≫ (E).functor.mapArrow.mapIso hd ≪≫ basicThirdArrowIso S (KKCone.tri f)
  let e₁ := (shiftFunctor C (1 : ℤ)).preimageIso (Arrow.rightFunc.mapIso e)
  let e₃ := Arrow.leftFunc.mapIso e
  refine ⟨X,Y,f,⟨isoTriangleOfIso₁₃ T T' hT (basicDistinguished f) e₁ e₃ ?_⟩⟩
  change T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map
      ((shiftFunctor C (1 : ℤ)).preimage (Arrow.rightFunc.mapIso e).hom) =
    e.hom.left ≫ T'.mor₃
  rw [Functor.map_preimage]
  exact e.hom.w.symm

theorem stabilizedFunctor_isHomological (F : K ⥤ AddCommGrpCat.{w}) [F.Additive]
    (hF : ConeExact F) : (stabilizedFunctor F).IsHomological := by
  let U := stabilizedFunctor F
  let : U.PreservesZeroMorphisms := by
    change ((E).inverse ⋙ F).PreservesZeroMorphisms
    infer_instance
  apply Functor.IsHomological.mk'
  intro T hT
  obtain ⟨X,Y,f,⟨e⟩⟩ := exists_basicIso T hT
  refine ⟨_,e,?_⟩
  let A := ShortComplex.mk (ofHom (KKCone.incl f)) (ofHom (KKCone.proj f)) (KKCone.incl_proj f)
  have he : (A.map F).Exact := (ShortComplex.ab_exact_iff _).2 (fun x => (fiber_exact F hF f x).1)
  have hU : (A.map (Stable.incl S 0 ⋙ U)).Exact :=
    ShortComplex.exact_of_iso (A.mapNatIso (stabilizedFunctor_restriction F)).symm he
  exact hU

end Bost.Criterion.Haar
