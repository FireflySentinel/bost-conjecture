module

public import Bost.Criterion.Haar.BasisDensity
public import Bost.Criterion.Haar.FixedCorner
public import Bost.Criterion.Haar.Functor
public import Bost.Criterion.Haar.Inclusion
public import Bost.Criterion.Haar.RankInclusion
public import Bost.Criterion.Universal
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  [LocallyCompactSpace G] [T2Space G]


open Universal


omit [LocallyCompactSpace G] [T2Space G] in
theorem corner_iso {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y)
    (γ : IsometricAction 𝕜 G Y.alg.carrier) [γ.StronglyContinuous]
    (U : CoefficientUntwisting Y.alg.action γ)
    {ι : Type*} (F : MatrixFamily 𝕜 X.alg.carrier Y.alg.carrier ι) (p : ι)
    (he : ∀ i k g a, F.includeEntry i k (X.alg.action g a) = γ g (F.includeEntry i k a))
    (hu : ∀ g a, U.transform g (f.toHom a) = F.includeEntry p p a)
    (hd : F.Spans) (j : ℤ) : IsIso ((functor μ j).map (X := X) (Y := Y) f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h := bijective_untwisted_corner X.alg.action Y.alg.action μ γ U F p
    he f.toHom.toNonUnitalAlgHom (continuous f) f.equivariant hu hd j
  exact h

omit [LocallyCompactSpace G] [T2Space G] in
theorem fixed_iso (j : ℤ) (V : GHilbertSpace 𝕜 G) (X : StarObj.{u} 𝕜 G)
    (hV : ∀ g, V.U g V.unit = V.unit) :
    IsIso ((functor μ j).map (stabilizationCorner V X hV)) := by
  let A := (X : Obj.{u} 𝕜 G)
  obtain ⟨s,b,p,hp⟩ := exists_pointed_basis V
  have hs : (plainAction V A).StronglyContinuous := by
    constructor
    intro a
    let := moduleContinuous (trivialV V) A
    exact (((stabilizationModule (trivialV V) A).continuous_translate_compact a.property).subtype_mk _).subtype_mk _
  have h := @corner_iso 𝕜 _ _ _ G _ _ _ _ _ _ μ _ _ A _ (cornerHom V A hV)
    (plainAction V A) hs (innerUntwisting V A) _
    (basisFamily V A b) p (basisFamily_equivariant V A b) (basis_corner V A b hV p hp)
    (basisFamily_spans V A b) j
  exact h


omit [LocallyCompactSpace G] [T2Space G] in
theorem inclusion_iso {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom Y Z)
    (β : IsometricAction 𝕜 G Y.alg.carrier) [β.StronglyContinuous]
    (γ : IsometricAction 𝕜 G Z.alg.carrier) [γ.StronglyContinuous]
    (U : CoefficientUntwisting Y.alg.action β) (V : CoefficientUntwisting Z.alg.action γ)
    {ι κ : Type*} (F : MatrixFamily 𝕜 X.alg.carrier Y.alg.carrier ι) (p : ι)
    (D : MatrixFamily 𝕜 X.alg.carrier Z.alg.carrier κ) (q : κ)
    (he : ∀ i k g a, F.includeEntry i k (X.alg.action g a) = β g (F.includeEntry i k a))
    (hd : ∀ i k g a, D.includeEntry i k (X.alg.action g a) = γ g (D.includeEntry i k a))
    (hF : F.Spans) (hD : D.Spans)
    (h : ∀ g a, f.toHom (U.symm.transform g (F.includeEntry p p a)) =
      V.symm.transform g (D.includeEntry q q a)) (j : ℤ) :
    IsIso ((functor μ j).map (X := Y) (Y := Z) f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hs := bijective_inclusion X.alg.action Y.alg.action μ β U F p he Z.alg.action γ V D q hd
    f.toHom.toNonUnitalAlgHom (continuous f) f.equivariant hF hD h j
  exact hs

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
theorem plainContinuous (V : GHilbertSpace 𝕜 G) (A : Obj.{u} 𝕜 G) :
    (plainAction V A).StronglyContinuous := by
  constructor
  intro a
  let := moduleContinuous (trivialV V) A
  exact (((stabilizationModule (trivialV V) A).continuous_translate_compact a.property).subtype_mk _).subtype_mk _

omit [LocallyCompactSpace G] [T2Space G] in
theorem stable (j : ℤ) : Stable (functor.{u,v} (𝕜 := 𝕜) μ j) := by
  refine ⟨fixed_iso μ j, ?_⟩
  intro V W X f hf
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨s,b,p,hp⟩ := exists_pointed_basis V
  let W' : GHilbertSpace 𝕜 G :=
    { W with unit := i (b p), norm_unit := by rw [i.norm_map,b.orthonormal.1 p] }
  obtain ⟨t,c,q,hq⟩ := exists_pointed_basis W'
  have h := @inclusion_iso 𝕜 _ _ _ G _ _ _ _ _ _ μ _ _ X
    (stabilization V X) (stabilization W X) f
    (plainAction V X) (plainContinuous V X) (plainAction W X) (plainContinuous W X)
    (innerUntwisting V X) (innerUntwisting W X) _ _
    (basisFamily V X b) p (basisFamily W X c) q
    (basisFamily_equivariant V X b) (basisFamily_equivariant W X c)
    (basisFamily_spans V X b) (basisFamily_spans W X c)
    (intertwine_entry V W X b p c q f i hi hf hq.symm) j
  exact h

end Bost.Criterion.Haar
