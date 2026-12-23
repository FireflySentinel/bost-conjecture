module

public import Bost.KK.Orbit.CompactInductionStages
public import Bost.Criterion.Haar.CompactInducedData
public import Bost.KK.Induction
public import Bost.KK.Pullback
public import Bost.MeyerNest.KKCone

@[expose] public noncomputable section

open Set Topology CategoryTheory
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Orbit

open Analytic Statement Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (K : Subgroup G) (hKU : K ≤ U.toSubgroup)
  (hK : IsCompact (K : Set G)) (B : Obj.{max u v} ℂ K)

include hK in
omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
theorem innerSubgroup_compact : IsCompact (innerSubgroup U K : Set U) :=
  U.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_innerSubgroupMap : Continuous (innerSubgroupMap U K) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

abbrev innerObj : Obj.{max u v} ℂ (innerSubgroup U K) :=
  B.pullback (innerSubgroupMap U K) (continuous_innerSubgroupMap U K)

local instance compactStagesSubgroupLocallyCompact : LocallyCompactSpace U.toSubgroup := U.isOpen.locallyCompactSpace

variable [IsClosed (K : Set G)] [IsClosed (innerSubgroup U K : Set U)]

local notation "Bᵤ" => Obj.ind (innerSubgroup U K) (innerObj U K B)
local notation "D" => Obj.ind K B
local notation "E" => indObj U Bᵤ

local notation "β" => B.alg.action
local notation "βᵤ" => (innerInducedAction U K β)
local notation "Aᵍ" => Lafforgue.Dirac.Induced K β
local notation "Aᵤ" => Lafforgue.Dirac.Induced (innerSubgroup U K) βᵤ
local notation "Aᵢ" => C₀(Cosets U,Aᵤ)

def stagesOuterMap (a : Aᵍ) : Aᵢ :=
  let v := inducedCurry U K β (inducedToCompact K hK β a)
  HilbertModule.sectionOfNormBound (fun i => compactToInduced (innerSubgroup U K)
    (innerSubgroup_compact U K hK) βᵤ (v i)) v 1 (fun i => by
      rw [one_mul]
      exact ((compactInducedEquiv (innerSubgroup U K)
        (innerSubgroup_compact U K hK) βᵤ).toLinearIsometryEquiv.symm.norm_map (v i)).le)

omit [LocallyCompactSpace G] [T2Space G] [IsClosed (K : Set G)]
  [IsClosed (innerSubgroup U K : Set U)] in
theorem stagesOuterMap_apply (a : Aᵍ) (i : Cosets U) (h : U) :
    ((stagesOuterMap U K hK B a i : Aᵤ) : U →ᵇ B.alg.carrier) h =
      (a : G →ᵇ B.alg.carrier) (representatives U i * h.val) := rfl

def stagesInnerMap (a : Aᵢ) : Aᵍ :=
  let v : C₀(Cosets U,CompactInducedCoefficients βᵤ) :=
    HilbertModule.sectionOfNormBound (fun i => inducedToCompact (innerSubgroup U K)
      (innerSubgroup_compact U K hK) βᵤ (a i)) a 1 (fun i => by
        rw [one_mul]
        exact ((compactInducedEquiv (innerSubgroup U K)
          (innerSubgroup_compact U K hK) βᵤ).toLinearIsometryEquiv.norm_map (a i)).le)
  compactToInduced K hK β (inducedUncurry U K hKU β v)

omit [LocallyCompactSpace G] [T2Space G] [IsClosed (K : Set G)]
  [IsClosed (innerSubgroup U K : Set U)] in
theorem stagesInnerMap_apply (a : Aᵢ) (g : G) :
    ((stagesInnerMap U K hKU hK B a : Aᵍ) : G →ᵇ B.alg.carrier) g =
      ((a (normalizedCosetIndex U g) : Aᵤ) : U →ᵇ B.alg.carrier)
        (normalizedCosetCoordinate U g) := rfl

include hKU in
omit [LocallyCompactSpace G] [T2Space G] [IsClosed (K : Set G)]
  [IsClosed (innerSubgroup U K : Set U)] in
theorem stagesOuterMap_bijective : Function.Bijective (stagesOuterMap U K hK B) := by
  constructor
  · apply Function.LeftInverse.injective (g := stagesInnerMap U K hKU hK B)
    intro a
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    rw [stagesInnerMap_apply,stagesOuterMap_apply,normalizedCosetRep_coordinate]
  · apply Function.RightInverse.surjective (g := stagesInnerMap U K hKU hK B)
    intro a
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro h
    rw [stagesOuterMap_apply,stagesInnerMap_apply,normalizedCosetIndex_mul,normalizedCosetCoordinate_mul]

def compactInductionStagesRawHom : Aᵍ →⋆ₙₐ[ℂ] Aᵢ where
  toFun := stagesOuterMap U K hK B
  map_zero' := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((stagesOuterMap U K hK B 0 i : Aᵤ) : U →ᵇ B.alg.carrier) h = 0
      rw [stagesOuterMap_apply]
      rfl
  map_add' a b := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((stagesOuterMap U K hK B (a+b) i : Aᵤ) : U →ᵇ B.alg.carrier) h =
        ((stagesOuterMap U K hK B a i : Aᵤ) : U →ᵇ B.alg.carrier) h +
        ((stagesOuterMap U K hK B b i : Aᵤ) : U →ᵇ B.alg.carrier) h
      simp only [stagesOuterMap_apply]
      rfl
  map_mul' a b := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((stagesOuterMap U K hK B (a*b) i : Aᵤ) : U →ᵇ B.alg.carrier) h =
        ((stagesOuterMap U K hK B a i : Aᵤ) : U →ᵇ B.alg.carrier) h *
        ((stagesOuterMap U K hK B b i : Aᵤ) : U →ᵇ B.alg.carrier) h
      simp only [stagesOuterMap_apply]
      rfl
  map_smul' t a := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((stagesOuterMap U K hK B (t • a) i : Aᵤ) : U →ᵇ B.alg.carrier) h =
        t • ((stagesOuterMap U K hK B a i : Aᵤ) : U →ᵇ B.alg.carrier) h
      simp only [stagesOuterMap_apply]
      rfl
  map_star' a := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((stagesOuterMap U K hK B (star a) i : Aᵤ) : U →ᵇ B.alg.carrier) h =
        star (((stagesOuterMap U K hK B a i : Aᵤ) : U →ᵇ B.alg.carrier) h)
      simp only [stagesOuterMap_apply]
      rfl

omit [IsClosed (K : Set G)] in
theorem compactInductionStagesRawEquivariant (g : G) (a : Aᵍ) :
    compactInductionStagesRawHom U K hK B (Lafforgue.Dirac.inducedAction K β g a) =
      indAction U Bᵤ g (compactInductionStagesRawHom U K hK B a) := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro h
    let k := stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U)
      (representatives_smul U) g i)
    change ((stagesOuterMap U K hK B (Lafforgue.Dirac.inducedAction K β g a) i : Aᵤ) : U →ᵇ B.alg.carrier) h =
      ((Lafforgue.Dirac.inducedAction (innerSubgroup U K) βᵤ k (stagesOuterMap U K hK B a (g⁻¹ • i)) : Aᵤ) : U →ᵇ B.alg.carrier) h
    rw [stagesOuterMap_apply]
    change (a : G →ᵇ B.alg.carrier) (g⁻¹*(representatives U i * h.val)) =
      ((stagesOuterMap U K hK B a (g⁻¹ • i) : Aᵤ) : U →ᵇ B.alg.carrier) (k⁻¹*h)
    rw [stagesOuterMap_apply]
    congr 1
    change g⁻¹ * (representatives U i * h.val) =
      representatives U (g⁻¹ • i) *
        (((representatives U i)⁻¹ * g * representatives U (g⁻¹ • i))⁻¹ * h.val)
    group

def compactInductionStagesHom : EquivHom D E where
  toHom := compactInductionStagesRawHom U K hK B
  equivariant := compactInductionStagesRawEquivariant U K hK B

def compactInductionStagesIsoCore : D ≅ E :=
  MeyerNest.KKCone.isoOfBijective (compactInductionStagesHom U K hK B)
    (stagesOuterMap_bijective U K hKU hK B)

omit [IsClosed (K : Set G)] [IsClosed (innerSubgroup U K : Set U)] in
def compactInductionStagesIso :
    let : IsClosed (K : Set G) := hK.isClosed
    let : IsClosed (innerSubgroup U K : Set U) := (innerSubgroup_compact U K hK).isClosed
    D ≅ E := by
  let : IsClosed (K : Set G) := hK.isClosed
  let : IsClosed (innerSubgroup U K : Set U) := (innerSubgroup_compact U K hK).isClosed
  exact compactInductionStagesIsoCore U K hKU hK B

end Bost.KK.Orbit
