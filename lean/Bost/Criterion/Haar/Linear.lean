module

public import Bost.Criterion.Haar.SplitExact

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Topology

def Exact {X Y Z : AddCommGrpCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ y : Y, g y = 0 ↔ ∃ x : X, f x = y

theorem Exact.retract {X Y Y' Z : AddCommGrpCat.{w}}
    {i : X ⟶ Y} {q : Y ⟶ Z} (h : Exact i q)
    (p : Y ⟶ Y') (s : Y' ⟶ Y) (f : Y' ⟶ Z) (hs : s ≫ p = 𝟙 _) (hp : p ≫ f = q) :
    Exact (i ≫ p) f := by
  intro y
  constructor
  · intro hy
    have hq : q (s y) = 0 := by
      have h₁ : s ≫ q = f := by rw [← hp,← Category.assoc,hs,Category.id_comp]
      exact (ConcreteCategory.congr_hom h₁ y).trans hy
    obtain ⟨x,hx⟩ := (h (s y)).mp hq
    exact ⟨x,(congrArg p hx).trans (ConcreteCategory.congr_hom hs y)⟩
  · rintro ⟨x,rfl⟩
    exact (ConcreteCategory.congr_hom hp (i x)).trans ((h _).mpr ⟨x,rfl⟩)

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

omit [NeZero (BottData.c 𝕜)] in
theorem exact_algebra {X Y Z : BanachAlgebraObject.{w} 𝕜} (i : X ⟶ Y) (q : Y ⟶ Z)
    (hi : IsEmbedding i.hom) (hz : ∀ x, q.hom (i.hom x) = 0)
    (hlift : ∀ y, q.hom y = 0 → ∃ x, i.hom x = y)
    (s : Z.A →L[𝕜] Y.A) (hs : ∀ z, q.hom (s z) = z) (j : ℤ) :
    Exact ((BanachAlgebraObject.kFunctor j).map i) ((BanachAlgebraObject.kFunctor j).map q) := by
  intro y
  constructor
  · exact exists_nonUnitalK_preimage_of_linearSplit i.hom q.hom hi q.continuous hz hlift
      s s.continuous (map_zero _) hs j
  · rintro ⟨x,rfl⟩
    have h₀ : i ≫ q = ⟨0,continuous_const⟩ :=
      BanachAlgebraObject.Hom.ext (NonUnitalAlgHom.ext hz)
    let F := BanachAlgebraObject.kFunctor (𝕜 := 𝕜) j
    have h₂ : F.map i ≫ F.map q = 0 := by rw [← F.map_comp,h₀]; exact kFunctor_zero j
    exact ConcreteCategory.congr_hom h₂ x

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

omit [NeZero (BottData.c 𝕜)] in
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem exact_linear {X Y Z : StarObj.{u} 𝕜 G} (i : X ⟶ Y) (q : Y ⟶ Z)
    (hi : Function.Injective (starHom i))
    (hk : ∀ y, starHom q y = 0 ↔ ∃ x, starHom i x = y)
    (s : (Z : Obj.{u} 𝕜 G).alg.carrier →L[𝕜] (Y : Obj.{u} 𝕜 G).alg.carrier)
    (hs : ∀ z, starHom q (s z) = z) (j : ℤ) :
    Exact ((functor μ j).map i) ((functor μ j).map q) := by
  let l : EquivHom (X : Obj.{u} 𝕜 G) Y := i
  let p : EquivHom (Y : Obj.{u} 𝕜 G) Z := q
  let a := l.toHom.toNonUnitalAlgHom
  let b := p.toHom.toNonUnitalAlgHom
  have h : ∀ x, ‖a x‖ = ‖x‖ :=
    KK.RealCStar.norm_map_eq_of_injective (X : Obj.{u} 𝕜 G).admissible.2.1
      (Y : Obj.{u} 𝕜 G).admissible.2.1 l.toHom hi
  have hz : ∀ x, b (a x) = 0 := fun x => (hk _).mpr ⟨x,rfl⟩
  have h₁ := isometry_mapCoefficients_of_isometry (μ := μ) a h l.equivariant
  have h₂ := mapCoefficients_split_zero (μ := μ) a b h (continuous p)
    l.equivariant p.equivariant hz
  have h₃ := mapCoefficients_split_linear (μ := μ) b (continuous p) p.equivariant s hs
  have h₄ := exists_mapCoefficients_preimage_of_split (μ := μ) a b h (continuous p)
    l.equivariant p.equivariant s hs hz (fun y => (hk y).mp)
  have k := exact_algebra (Haar.algebraMap μ l) (Haar.algebraMap μ p)
    h₁.isEmbedding h₂ h₄ (s.compLpL 1 μ) h₃ j
  exact k

end Bost.Criterion.Haar
