module

public import Definitions.Analytic.RelativeK

public import Bost.TopK.Map
public import Bost.Analytic.Kernel
public import Bost.Analytic.FiniteComparison
public import Bost.Analytic.Unitization

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy

namespace Bost.Analytic

section TopK

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {E Q : Type*} [NormedRing E] [NormedRing Q] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 Q]

def splitK (q : E →A[𝕜] Q) (s : Q →A[𝕜] E) (h : q.comp s = ContinuousAlgHom.id 𝕜 Q)
    (j : ℤ) : TopK.K 𝕜 E j ≃+ RelativeK q j × TopK.K 𝕜 Q j :=
  splitAddEquiv (TopK.map q j) (TopK.map s j) (by rw [← TopK.map_comp, h, TopK.map_id])

def kEquivOfAlgEquiv (e : E ≃ₐ[𝕜] Q) (he : Continuous e) (he' : Continuous e.symm)
    (j : ℤ) : TopK.K 𝕜 E j ≃+ TopK.K 𝕜 Q j := by
  let f : E →A[𝕜] Q := ⟨e.toAlgHom, he⟩
  let g : Q →A[𝕜] E := ⟨e.symm.toAlgHom, he'⟩
  have hgf : g.comp f = ContinuousAlgHom.id 𝕜 E :=
    ContinuousAlgHom.ext (fun x => e.symm_apply_apply x)
  have hfg : f.comp g = ContinuousAlgHom.id 𝕜 Q :=
    ContinuousAlgHom.ext (fun x => e.apply_symm_apply x)
  exact AddMonoidHom.toAddEquiv (TopK.map f j) (TopK.map g j)
    (by rw [← TopK.map_comp, hgf, TopK.map_id])
    (by rw [← TopK.map_comp, hfg, TopK.map_id])

def finiteGroupKEquiv {G : Type*} [Group G] [Fintype G] [CompleteSpace E]
    {α : IsometricAction 𝕜 G E} (compare : CrossedProduct α →A[𝕜] Q)
    (hcoef : ∀ (a : CrossedProduct α) (g : G), ‖a g‖ ≤ ‖compare a‖)
    (hd : DenseRange compare) (j : ℤ) : TopK.K 𝕜 (CrossedProduct α) j ≃+ TopK.K 𝕜 Q j :=
  kEquivOfAlgEquiv (finiteGroupComparison compare hcoef hd) compare.continuous
    (finiteGroupComparison_continuous_symm compare hcoef hd) j

end TopK

open WithLp

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {I : Type*} [NonUnitalNormedRing I] [NormedSpace 𝕜 I]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]

end Bost.Analytic
