module

public import Bost.Criterion.Haar.StageFactor
public import Bost.Criterion.Haar.Assembly

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
   {X Y Z : Obj.{u} 𝕜 G}

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {D E : SeparableCoefficientStage A.action}

namespace Arrow

variable (f : Arrow Y A)

def crossed : GAlgebra.Crossed μ Y.alg →ₙₐ[𝕜] GAlgebra.Crossed μ A :=
  mapCoefficients (μ := μ) f.hom.toNonUnitalAlgHom f.continuous f.eqv

omit [A.action.PreservesStar] [T2Space G] in
theorem continuous_crossed : Continuous (f.crossed μ) :=
  continuous_mapCoefficients _ _ _

omit [T2Space G] in
theorem crossed_factor (h : range f.hom ⊆ (D.algebra : Set A.carrier)) :
    ((inclusion D).crossed μ).comp (Haar.crossed μ (f.factor D h)) = f.crossed μ := by
  let g := f.factor D h
  have h₁ := mapCoefficients_comp (μ := μ) g.toHom.toNonUnitalAlgHom
    (inclusion D).hom.toNonUnitalAlgHom (Haar.continuous g)
    (inclusion D).continuous g.equivariant (inclusion D).eqv
  refine h₁.symm.trans ?_
  exact mapCoefficients_congr (NonUnitalAlgHom.ext fun _ => rfl) _ _ _ _

omit [T2Space G] in
theorem crossed_inclusion (D : SeparableCoefficientStage A.action) :
    (inclusion D).crossed μ = includeCoefficientHaar A.action D.invariant μ := by
  exact mapCoefficients_congr (NonUnitalAlgHom.ext fun _ => rfl) _ _ _ _

omit [T2Space G] in
theorem crossed_step (h : D ≤ E) :
    (separableCoefficientHaarExhaustion A.action μ).transition h = Haar.crossed μ (step h) := by
  let L := separableCoefficientHaarExhaustion A.action μ
  have hf : L.embed D = (inclusion D).crossed μ := (crossed_inclusion μ D).symm
  have hg : L.embed E = (inclusion E).crossed μ := (crossed_inclusion μ E).symm
  have h₁ : (L.embed E).comp (Haar.crossed μ (step h)) = L.embed D := by
    rw [hf,hg]
    exact crossed_factor μ (inclusion D) (by rintro _ ⟨x,rfl⟩; exact h x.property)
  exact NonUnitalAlgHom.ext fun x => (L.isEmbedding E).injective <|
    DFunLike.congr_fun ((L.embed_comp_transition h).trans h₁.symm) x

end Arrow

end Stages
end Bost.Criterion.Haar
