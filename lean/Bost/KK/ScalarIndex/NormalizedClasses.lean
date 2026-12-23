module

public import Bost.KK.ScalarIndex.BaseProjection
public import Bost.KK.ScalarIndex.PullbackClass

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace WithLp Bost.TopK Bost.Spec Bost.Telescope
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "U" => BanachUnitization 𝕜 B
local notation "q" => scalarQuotient 𝕜 (I := B)
local notation "P" => Proj U ι
local notation "Q" => Proj U κ

local instance normalizedClassesAddCommGroup : AddCommGroup
    (ContinuousKasparovHomotopyClasses.{0,v,0,u,u}
      (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜) (IsometricAction.trivial : IsometricAction 𝕜 G B)) :=
  _root_.Bost.KK.Group.instAddCommGroup _ _

omit [Fintype κ] [DecidableEq κ] in
theorem normalizedProjectionKK_ref (hp : onProj q (reference U ι)=reference 𝕜 ι) :
    normalizedProjectionKK (𝕜 := 𝕜) (G := G) B (reference U ι) hp=0 := by
  let p := rawProjection B (reference U ι)
  let F := scalarPullbackClasses (𝕜 := 𝕜) (G := G) B
  change F (projectionClass B (ι⊕ι) G p p (rawProjection_idem B _) (rawProjection_idem B _) (fun _ _ => rfl))=0
  rw [projectionClass_self,map_zero]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem projectionClass_congr (a b a' b' : Matrix κ κ (Unitization 𝕜 B))
    (ha : a*a=a) (hb : b*b=b) (ha' : a'*a'=a') (hb' : b'*b'=b')
    (h : ∀ i j,(a i j).fst=(b i j).fst) (h' : ∀ i j,(a' i j).fst=(b' i j).fst)
    (e₁ : a=a') (e₂ : b=b') : projectionClass B κ G a b ha hb h = projectionClass B κ G a' b' ha' hb' h' := by
  subst a'
  subst b'
  rfl

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SeparableSpace B]
  [DecidableEq ι] [DecidableEq κ] in
theorem rawProjection_block (p : P) (r : Q) :
    rawProjection B (blockSum p r) = matrixReindex B ((ι⊕ι)⊕(κ⊕κ)) ((ι⊕κ)⊕(ι⊕κ))
      (interleave ι κ).symm (matrixBlock B (ι⊕ι) (κ⊕κ) (rawProjection B p) (rawProjection B r)) := by
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

theorem normalizedProjectionKK_block (p : P) (r : Q)
    (hp : onProj q p=reference 𝕜 ι) (hr : onProj q r=reference 𝕜 κ)
    (hs : onProj q (blockSum p r)=reference 𝕜 (ι⊕κ)) :
    normalizedProjectionKK (𝕜 := 𝕜) (G := G) B (blockSum p r) hs =
      normalizedProjectionKK B p hp + normalizedProjectionKK B r hr := by
  let F := scalarPullbackClasses (𝕜 := 𝕜) (G := G) B
  let a := rawProjection B p
  let b := rawProjection B (reference U ι)
  let c := rawProjection B r
  let d := rawProjection B (reference U κ)
  have ha := rawProjection_idem B p
  have hb := rawProjection_idem B (reference U ι)
  have hc := rawProjection_idem B r
  have hd := rawProjection_idem B (reference U κ)
  have hab := rawProjection_same B p (reference U ι) (hp.trans (onProj_ref q).symm)
  have hcd := rawProjection_same B r (reference U κ) (hr.trans (onProj_ref q).symm)
  let P₀ := matrixBlock B (ι⊕ι) (κ⊕κ) a c
  let Q₀ := matrixBlock B (ι⊕ι) (κ⊕κ) b d
  have hP₀ := matrixBlock_idem B (ι⊕ι) (κ⊕κ) a c ha hc
  have hQ₀ := matrixBlock_idem B (ι⊕ι) (κ⊕κ) b d hb hd
  have hPQ := scalarBlock_same B (ι⊕ι) (κ⊕κ) a b c d hab hcd
  let e := (interleave ι κ).symm
  have h₁ := projectionClass_reindex B ((ι⊕ι)⊕(κ⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) G e P₀ Q₀ hP₀ hQ₀ hPQ
  have h₂ := projectionClass_block B (ι⊕ι) (κ⊕κ) G a b c d ha hb hc hd hab hcd
  have e₁ := rawProjection_block B p r
  have e₂ : rawProjection B (reference U (ι⊕κ)) =
      matrixReindex B ((ι⊕ι)⊕(κ⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) e Q₀ := by
    rw [← blockSum_ref]
    exact rawProjection_block B (reference U ι) (reference U κ)
  change F (projectionClass B ((ι⊕κ)⊕(ι⊕κ)) G
    (rawProjection B (blockSum p r)) (rawProjection B (reference U (ι⊕κ)))
    (rawProjection_idem B _) (rawProjection_idem B _) (rawProjection_same B _ _ (hs.trans (onProj_ref q).symm))) =
    F (projectionClass B (ι⊕ι) G a b ha hb hab) + F (projectionClass B (κ⊕κ) G c d hc hd hcd)
  rw [← map_add,← h₂,h₁]
  exact congrArg F (projectionClass_congr (G := G) (κ := (ι⊕κ)⊕(ι⊕κ)) B _ _ _ _ _ _ _ _ _ _ e₁ e₂)


end Bost.KK.ScalarIndex
