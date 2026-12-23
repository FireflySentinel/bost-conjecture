module

public import Bost.Criterion.Haar.Top
public import Bost.MeyerNest.KKCone.Exact

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Top

open CategoryTheory KK Statement Analytic LocallyCompact MeyerNest

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B : Obj.{u} 𝕜 G}
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] group

local instance coeffStage (D : Obj.{u} 𝕜 G) : Fact (IsCStar 𝕜 D.alg.carrier) :=
  ⟨D.admissible.2.1⟩

variable {Y W : CocompactSubspace G S}

theorem stageMap_eq (h : Y ≤ W) (x : spaceObj 𝕜 Y ⟶ A) :
    ktopStageMap A.alg h x = ofHom (restrict h) ≫ x := by
  obtain ⟨c,rfl⟩ := cls_surjective x
  rw [restrict_class]
  rfl

theorem stage_zero (x : spaceObj 𝕜 Y ⟶ A) (hx : stage Y A x = 0) :
    ∃ (W : CocompactSubspace G S) (h : Y ≤ W), ofHom (restrict h) ≫ x = 0 := by
  have h : stage Y A x = stage Y A 0 := hx.trans (map_zero _).symm
  obtain ⟨W,h₁,h₂,he⟩ := (ktopQuotient_eq_iff.{u,v,u} A.alg ⟨Y,x⟩ ⟨Y,(0 : spaceObj 𝕜 Y ⟶ A)⟩).mp h
  refine ⟨W,h₁,?_⟩
  change ktopStageMap A.alg h₁ x = ktopStageMap A.alg h₂ (0 : spaceObj 𝕜 Y ⟶ A) at he
  erw [stageMap_eq,stageMap_eq,Limits.comp_zero] at he
  exact he



open KKCone

variable (S) in
theorem factor_zero (f : EquivHom A B) (x : space S A) (hx : map S (ofHom f) x = 0) :
    ∃ y, map S (ofHom (proj f)) y = x := by
  revert hx
  refine induction (P := fun a => map S (ofHom f) a = 0 →
    ∃ y, map S (ofHom (proj f)) y = a) ?_ x
  intro Y t ht
  rw [map_stage] at ht
  obtain ⟨W,h,hz⟩ := stage_zero _ ht
  rw [← Category.assoc] at hz
  obtain ⟨y,hy⟩ := KKCone.cone_exact f _ hz
  exact ⟨stage W _ y,by rw [map_stage,hy,← step h]⟩

end Bost.Criterion.Haar.Top
