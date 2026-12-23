module

public import Bost.Criterion.Haar.ReducedFunctorBase
public import Bost.Criterion.Haar.ReducedExactCore
public import Bost.Criterion.Haar.Splitting
public import Bost.Criterion.Universal.Properties

@[expose] public noncomputable section
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]


omit [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem splitExact_comp_kFunctor.{w} {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (H : StarObj.{u} 𝕜 Γ ⥤ BanachAlgebraObject.{w} 𝕜) (j : ℤ)
    (h : ∀ ⦃I E Q : StarObj.{u} 𝕜 Γ⦄ (i : I ⟶ E) (p : E ⟶ Q) (s : Q ⟶ E),
      Function.Injective (Bost.Criterion.starHom i) →
      (∀ e, Bost.Criterion.starHom p e = 0 ↔ ∃ a, Bost.Criterion.starHom i a = e) →
      (∀ q, Bost.Criterion.starHom p (Bost.Criterion.starHom s q) = q) →
      Topology.IsEmbedding (H.map i).hom ∧ (∀ x, (H.map p).hom ((H.map i).hom x) = 0) ∧
        (∀ z, (H.map p).hom ((H.map s).hom z) = z) ∧
        (∀ y, (H.map p).hom y = 0 → ∃ x, (H.map i).hom x = y)) :
    Bost.Criterion.SplitExact (H ⋙ BanachAlgebraObject.kFunctor j) := by
  intro X Y Z i p s hi hk hs
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h i p s hi hk hs
  exact split_algebra (H.map i) (H.map p) (H.map s) h₀ h₁ h₂ h₃ j

local instance reducedSplitCoeffOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance reducedSplitCoeffStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance reducedSplitCarrierCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

theorem reducedSplitExact (j : ℤ) : SplitExact (reducedFunctor.{u,v} μ j) := by
  refine splitExact_comp_kFunctor (reducedCrossedFunctor μ) j ?_
  intro X Y Z i q s hi hker hs
  let _ : PartialOrder (X : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (X : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Y : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Y : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Z : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Z : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrderedRing _
  let l : EquivHom (X : Obj.{u} ℂ G) Y := i
  let p : EquivHom (Y : Obj.{u} ℂ G) Z := q
  let t : EquivHom (Z : Obj.{u} ℂ G) Y := s
  have hZero : ∀ x, p.toHom (l.toHom x) = 0 := fun x => (hker _).mpr ⟨x,rfl⟩
  have hLift : ∀ y, p.toHom y = 0 → ∃ x, l.toHom x = y := fun y => (hker y).mp
  have hiIso : Isometry (reducedCrossed μ l) :=
    AddMonoidHomClass.isometry_of_norm _ (norm_universalReducedHaarMap_of_injective μ l.toHom l.equivariant hi)
  have h₁ := reduced_split_zero μ l.toHom p.toHom l.equivariant p.equivariant hi hZero
  have h₂ := reduced_split_section μ p.toHom t.toHom p.equivariant t.equivariant hs
  have h₃ := reduced_split_lift μ l.toHom p.toHom t.toHom l.equivariant p.equivariant t.equivariant
    hi hZero hs hLift
  exact ⟨hiIso.isEmbedding, h₁, h₂, h₃⟩

end Bost.Criterion.Haar
