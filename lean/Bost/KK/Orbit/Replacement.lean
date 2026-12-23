module

public import Bost.KK.Orbit.OpenSubgroupInducedCoefficientAssembly
public import Bost.KK.Coproduct.Universal

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
namespace Bost.KK.Orbit

open CategoryTheory CategoryTheory.Limits Analytic Statement TopologicalSpace

universe u v

set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {𝕜 : Type} [RCLike 𝕜] (X : Obj.{u} 𝕜 G)

local instance inputCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

def stage (U : CompactOpenStage G) : Obj.{u} 𝕜 G :=
  obj (Cosets (liftOpenSubgroup G U.val)) X

def stageMap (U : CompactOpenStage G) : stage X U ⟶ X :=
  counit (Cosets (liftOpenSubgroup G U.val)) X

def stageInducedIso (U : CompactOpenStage G) :
    indObj (liftOpenSubgroup G U.val) (X.res (liftOpenSubgroup G U.val).toSubgroup) ≅ stage X U :=
  twistIso (liftOpenSubgroup G U.val) X

omit [T2Space G] in
theorem twist_baseInclude (W : OpenSubgroup G) :
    (baseInclude W (X.res W.toSubgroup)).comp
      ((twistHom W X).pullback W.toSubgroup.subtype continuous_subtype_val) =
    embed (Cosets W) X W.toSubgroup (origin W) (fun k => fixes_origin W k.val k.property) := by
  apply EquivHom.ext
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro i
  change X.alg.action (representatives W i) ((baseInclude W (X.res W.toSubgroup)).toHom a i) =
    single (Cosets W) X (origin W) a i
  rw [baseInclude_apply,single_apply]
  by_cases hi : i=origin W
  · subst i; rw [ite_eq_left rfl,representatives_origin,X.alg.action.one_apply]
  · rw [ite_eq_right hi,map_zero]

theorem stageMap_induction (U : CompactOpenStage G) :
    (stageInducedIso X U).hom ≫ stageMap X U =
      induction (liftOpenSubgroup G U.val) (X.res (liftOpenSubgroup G U.val).toSubgroup) X (𝟙 _) := by
  let W := liftOpenSubgroup G U.val
  apply (adjunction W (X.res W.toSubgroup) X).injective
  change restriction W (X.res W.toSubgroup) X (ofHom (twistHom W X) ≫ counit (Cosets W) X) =
    restriction W (X.res W.toSubgroup) X (induction W (X.res W.toSubgroup) X (𝟙 _))
  rw [restriction_induction,restriction,Functor.map_comp]
  change ofHom (baseInclude W (X.res W.toSubgroup)) ≫
    (pullback W.toSubgroup.subtype continuous_subtype_val).map (ofHom (twistHom W X)) ≫
      (res W.toSubgroup).map (counit (Cosets W) X) = _
  rw [← Category.assoc,pullback_map_ofHom,← ofHom_comp,twist_baseInclude]
  exact embed_counit (Cosets W) X W.toSubgroup (origin W) (fun k => fixes_origin W k.val k.property)

abbrev replacement : Obj.{u} 𝕜 G := ∐ (stage X)

def toTarget : replacement X ⟶ X := Sigma.desc (stageMap X)

theorem split_stage (U : CompactOpenStage G) {K : Subgroup G} [LocallyCompactSpace K]
    (hK : K ≤ (liftOpenSubgroup G U.val).toSubgroup) :
    IsSplitEpi ((res K).map (toTarget X)) := by
  have hs : IsSplitEpi ((res K).map (stageMap X U)) := split_subgroup _ X hK
  refine ⟨⟨⟨section_ ((res K).map (stageMap X U)) ≫ (res K).map (Sigma.ι (stage X) U), ?_⟩⟩⟩
  erw [Category.assoc, ← Functor.map_comp, toTarget, Sigma.ι_comp_desc, IsSplitEpi.id]

theorem split_compact (K : Subgroup G) [LocallyCompactSpace K] (hK : IsCompact (K : Set G)) :
    IsSplitEpi ((res K).map (toTarget X)) := by
  obtain ⟨U,hU⟩ := exists_compactOpenStage_containing K hK
  exact split_stage X U hU

end Bost.KK.Orbit
