module

public import Bost.KK.ScalarIndex.Object
public import Bost.KK.ScalarIndex.ProjectionCycle
public import Bost.Analytic.Unitization
public import Bost.TopK.MatrixMap

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Bost.TopK WithLp
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]


variable (ι : Type) [Fintype ι]

def relativeProjectionKK (p q : Matrix ι ι (Unitization 𝕜 B)) (hp : p*p=p) (hq : q*q=q)
    (he : ∀ i j,(p i j).fst=(q i j).fst) : scalarObj.{u,v} 𝕜 G ⟶ trivialCoeffObj (𝕜 := 𝕜) (G := G) B :=
  cls ((relativeProjectionCycle B ι G p q hp hq he).homPullback
    (scalarDown.{u,v} 𝕜 G) (fun _ => le_rfl) (fun _ _ => rfl))

variable {ι} [DecidableEq ι]

def rawProjection (p : Proj (BanachUnitization 𝕜 B) ι) : Matrix (ι⊕ι) (ι⊕ι) (Unitization 𝕜 B) :=
  p.val.map (unitizationAlgEquiv 𝕜 : BanachUnitization 𝕜 B ≃ₐ[𝕜] Unitization 𝕜 B)

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SeparableSpace B] in
theorem rawProjection_idem (p : Proj (BanachUnitization 𝕜 B) ι) : rawProjection B p*rawProjection B p=rawProjection B p := by
  let e : BanachUnitization 𝕜 B ≃ₐ[𝕜] Unitization 𝕜 B := unitizationAlgEquiv 𝕜
  exact (map_mul (e.toRingHom.mapMatrix) p.val p.val).symm.trans (congrArg (e.toRingHom.mapMatrix) p.property)

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SeparableSpace B] in
theorem rawProjection_same (p q : Proj (BanachUnitization 𝕜 B) ι)
    (h : onProj (scalarQuotient 𝕜 («I» := B)) p=onProj (scalarQuotient 𝕜 («I» := B)) q) :
    ∀ i j,(rawProjection B p i j).fst=(rawProjection B q i j).fst :=
  fun i j => congrArg (fun p : Proj 𝕜 ι => p.val i j) h

def normalizedProjectionKK (p : Proj (BanachUnitization 𝕜 B) ι)
    (hp : onProj (scalarQuotient 𝕜 («I» := B)) p=reference 𝕜 ι) :
    scalarObj.{u,v} 𝕜 G ⟶ trivialCoeffObj (𝕜 := 𝕜) (G := G) B :=
  relativeProjectionKK (𝕜 := 𝕜) (G := G) B (ι⊕ι) (rawProjection B p)
    (rawProjection B (reference (BanachUnitization 𝕜 B) ι))
    (rawProjection_idem B p) (rawProjection_idem B _)
    (rawProjection_same B p _ (hp.trans (onProj_ref _).symm))

end Bost.KK.ScalarIndex
