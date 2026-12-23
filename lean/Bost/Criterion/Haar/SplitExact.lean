module

public import Bost.Criterion.Haar.Homotopy
public import Bost.Criterion.Haar.Splitting
public import Bost.KK.RealCStar.IsometricHom

@[expose] public noncomputable section
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor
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


variable [NeZero (BottData.c 𝕜)]

omit [LocallyCompactSpace G] [T2Space G] in
theorem splitExact (j : ℤ) : SplitExact (functor.{u,v} (𝕜 := 𝕜) μ j) := by
  intro X Y Z i q s hi hker hs
  let l : EquivHom (X : Obj.{u} 𝕜 G) Y := i
  let p : EquivHom (Y : Obj.{u} 𝕜 G) Z := q
  let t : EquivHom (Z : Obj.{u} 𝕜 G) Y := s
  let a := l.toHom.toNonUnitalAlgHom
  let b := p.toHom.toNonUnitalAlgHom
  let c := t.toHom.toNonUnitalAlgHom
  have h : ∀ x, ‖a x‖ = ‖x‖ :=
    KK.RealCStar.norm_map_eq_of_injective (X : Obj.{u} 𝕜 G).admissible.2.1
      (Y : Obj.{u} 𝕜 G).admissible.2.1 l.toHom hi
  have hz : ∀ x, b (a x) = 0 := fun x => (hker _).mpr ⟨x,rfl⟩
  let u : (Z : Obj.{u} 𝕜 G).alg.carrier →L[𝕜] (Y : Obj.{u} 𝕜 G).alg.carrier :=
    { toFun := c, map_add' := map_add c, map_smul' := map_smul c, cont := continuous t }
  have h₁ := isometry_mapCoefficients_of_isometry (μ := μ) a h l.equivariant
  have h₂ := mapCoefficients_split_zero (μ := μ) a b h (continuous p)
    l.equivariant p.equivariant hz
  have h₃ := mapCoefficients_split (μ := μ) b c (continuous p) (continuous t)
    p.equivariant t.equivariant hs
  have h₄ := exists_mapCoefficients_preimage_of_split (μ := μ) a b h (continuous p)
    l.equivariant p.equivariant u hs hz (fun y => (hker y).mp)
  have k := split_algebra (Haar.algebraMap μ l) (Haar.algebraMap μ p) (Haar.algebraMap μ t)
    h₁.isEmbedding h₂ h₃ h₄ j
  exact k

end Bost.Criterion.Haar
