module

public import Bost.KK.ScalarIndex.BaseProjection
public import Bost.KK.ScalarIndex.PullbackClass

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace WithLp Bost.TopK Bost.Spec
open scoped Classical ZeroAtInfty unitInterval Matrix.Norms.Operator

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]
  {ι : Type} [Fintype ι] [DecidableEq ι]

variable (p : I → Proj (BanachUnitization 𝕜 B) ι)
  (hp : ∀ t, onProj (scalarQuotient 𝕜 («I» := B)) (p t) = reference 𝕜 ι)
  (hsnd : ∀ i j, Continuous (fun t => (ofLp ((p t).val i j)).snd))

include hsnd in
theorem normalizedProjectionKK_path : normalizedProjectionKK (𝕜 := 𝕜) (G := G) B (p 0) (hp 0) =
    normalizedProjectionKK (𝕜 := 𝕜) (G := G) B (p 1) (hp 1) := by
  let a : I → Matrix (ι⊕ι) (ι⊕ι) (Unitization 𝕜 B) := fun t => rawProjection B (p t)
  let q : Proj (BanachUnitization 𝕜 B) ι := reference _ _
  let b : I → Matrix (ι⊕ι) (ι⊕ι) (Unitization 𝕜 B) := fun _ => rawProjection B q
  have he (t : I) : ∀ i j,(a t i j).fst=(b t i j).fst := rawProjection_same B (p t) q ((hp t).trans (onProj_ref _).symm)
  have ha := continuous_matrixProjection B (ι⊕ι) a (fun t => rawProjection_idem B (p t))
    (fun i j => (continuous_const : Continuous (fun _ : I => (b 0 i j).fst)).congr (fun t => (he t i j).symm)) hsnd
  have hb : Continuous (fun t => matrixProjection B (ι⊕ι) (b t)) :=
    (continuous_const : Continuous (fun _ : I => matrixProjection B (ι⊕ι) (b 0))).congr fun _ => rfl
  have h := projectionClass_path B (ι⊕ι) G a b (fun t => rawProjection_idem B (p t)) (fun _ => rawProjection_idem B q) he ha hb
  exact congrArg (scalarPullbackClasses (𝕜 := 𝕜) (G := G) B) h

end Bost.KK.ScalarIndex
