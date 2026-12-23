module

public import Bost.Criterion.Haar.GreenSeparable
public import Bost.Criterion.Haar.GreenFullCorner

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance cornerCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance cornerLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

variable {D : Type (max u v)} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]
  {H : Type (max u v)} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "J₁" => leftInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "J₂" => rightInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "P₁" => leftProjection (Lp H 2 ν) (Lp H 2 μ)
local notation "P₂" => rightProjection (Lp H 2 ν) (Lp H 2 μ)

abbrev BaseSub : Type (max u v) := ClosedSub (baseAlgebra L ν β π) (isClosed_baseAlgebra L ν β π)

abbrev InducedSub : Type (max u v) :=
  ClosedSub (inducedAlgebra μ L β π) (isClosed_inducedAlgebra μ L β π)

abbrev LinkingSub : Type (max u v) :=
  ClosedSub (linkingAlgebra μ L ν β π) (isClosed_linkingAlgebra μ L ν β π)

def baseBlock (a : Lp H 2 ν →L[ℂ] Lp H 2 ν) :
    LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) :=
  (J₁).comp (a.comp P₁)

def inducedBlock (c : Lp H 2 μ →L[ℂ] Lp H 2 μ) :
    LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) :=
  (J₂).comp (c.comp P₂)

def baseSubHom : BaseSub L ν β π →⋆ₙₐ[ℂ] LinkingSub μ L ν β π :=
  subalgebraHom (linkingAlgebra μ L ν β π) (isClosed_linkingAlgebra μ L ν β π)
    (baseAlgebra L ν β π) (isClosed_baseAlgebra L ν β π) (baseBlock μ L ν)
    (base_block_mem μ L ν β π)
    (fun a b => ContinuousLinearMap.ext fun x => map_add (J₁) (a (P₁ x)) (b (P₁ x)))
    (fun c a => ContinuousLinearMap.ext fun x => map_smul (J₁) c (a (P₁ x)))
    (fun _ _ => ContinuousLinearMap.ext fun _ => rfl)
    (fun a => by
      change (J₁).comp ((star a).comp P₁) = star ((J₁).comp (a.comp P₁))
      rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftInclusion,
        adjoint_leftProjection, ContinuousLinearMap.comp_assoc])

def inducedSubHom : InducedSub μ L β π →⋆ₙₐ[ℂ] LinkingSub μ L ν β π :=
  subalgebraHom (linkingAlgebra μ L ν β π) (isClosed_linkingAlgebra μ L ν β π)
    (inducedAlgebra μ L β π) (isClosed_inducedAlgebra μ L β π) (inducedBlock μ L ν)
    (induced_block_mem μ L ν β π)
    (fun a b => ContinuousLinearMap.ext fun x => map_add (J₂) (a (P₂ x)) (b (P₂ x)))
    (fun c a => ContinuousLinearMap.ext fun x => map_smul (J₂) c (a (P₂ x)))
    (fun _ _ => ContinuousLinearMap.ext fun _ => rfl)
    (fun a => by
      change (J₂).comp ((star a).comp P₂) = star ((J₂).comp (a.comp P₂))
      rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_rightInclusion,
        adjoint_rightProjection, ContinuousLinearMap.comp_assoc])

omit [CompleteSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] hL [CompactSpace L]
  [BorelSpace L] [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] in
theorem baseBlock_injective (a b : Lp H 2 ν →L[ℂ] Lp H 2 ν)
    (h : baseBlock μ L ν a = baseBlock μ L ν b) : a = b := by
  have h' := congrArg (fun t : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) =>
    (P₁).comp (t.comp J₁)) h
  exact h'

omit [CompleteSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] hL [CompactSpace L]
  [BorelSpace L] [IsHaarMeasure ν] [IsProbabilityMeasure ν] [InnerRegular ν] in
theorem inducedBlock_injective (a b : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (h : inducedBlock μ L ν a = inducedBlock μ L ν b) : a = b := by
  have h' := congrArg (fun t : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) =>
    (P₂).comp (t.comp J₂)) h
  exact h'

omit hL in
theorem baseProjection_mul_mem (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) :
    baseProjectionOperator μ L ν (H := H) * z ∈ linkingAlgebra μ L ν β π := by
  set e := baseProjectionOperator μ L ν (H := H) with he
  have h₁ : (P₁).comp ((e * z).comp J₁) = (P₁).comp (z.comp J₁) := rfl
  have h₂ : (P₂).comp ((e * z).comp J₁) = 0 := rfl
  have h₃ : (P₁).comp ((e * z).comp J₂) = (P₁).comp (z.comp J₂) := rfl
  have h₄ : (P₂).comp ((e * z).comp J₂) = 0 := rfl
  exact ⟨h₁.symm ▸ hz.1, h₂.symm ▸ zero_mem _, h₃.symm ▸ hz.2.2.1, h₄.symm ▸ zero_mem _⟩

omit hL in
theorem mul_baseProjection_mem (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) :
    z * baseProjectionOperator μ L ν (H := H) ∈ linkingAlgebra μ L ν β π := by
  set e := baseProjectionOperator μ L ν (H := H) with he
  have h₁ : (P₁).comp ((z * e).comp J₁) = (P₁).comp (z.comp J₁) := rfl
  have h₂ : (P₂).comp ((z * e).comp J₁) = (P₂).comp (z.comp J₁) := rfl
  have h₃ : (P₁).comp ((z * e).comp J₂) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P₁ (z (J₁ 0)) = 0
    rw [map_zero, map_zero, map_zero]
  have h₄ : (P₂).comp ((z * e).comp J₂) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P₂ (z (J₁ 0)) = 0
    rw [map_zero, map_zero, map_zero]
  refine ⟨h₁.symm ▸ hz.1, h₂.symm ▸ hz.2.1, ?_, h₄.symm ▸ zero_mem _⟩
  rw [h₃, map_zero]
  exact zero_mem _

omit hL in
theorem inducedProjection_mul_mem
    (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) :
    inducedProjectionOperator μ L ν (H := H) * z ∈ linkingAlgebra μ L ν β π := by
  set e := inducedProjectionOperator μ L ν (H := H) with he
  have h₁ : (P₁).comp ((e * z).comp J₁) = 0 := rfl
  have h₂ : (P₂).comp ((e * z).comp J₁) = (P₂).comp (z.comp J₁) := rfl
  have h₃ : (P₁).comp ((e * z).comp J₂) = 0 := rfl
  have h₄ : (P₂).comp ((e * z).comp J₂) = (P₂).comp (z.comp J₂) := rfl
  refine ⟨h₁.symm ▸ zero_mem _, h₂.symm ▸ hz.2.1, ?_, h₄.symm ▸ hz.2.2.2⟩
  rw [h₃, map_zero]
  exact zero_mem _

omit hL in
theorem mul_inducedProjection_mem
    (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) :
    z * inducedProjectionOperator μ L ν (H := H) ∈ linkingAlgebra μ L ν β π := by
  set e := inducedProjectionOperator μ L ν (H := H) with he
  have h₁ : (P₁).comp ((z * e).comp J₁) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P₁ (z (J₂ 0)) = 0
    rw [map_zero, map_zero, map_zero]
  have h₂ : (P₂).comp ((z * e).comp J₁) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P₂ (z (J₂ 0)) = 0
    rw [map_zero, map_zero, map_zero]
  have h₃ : (P₁).comp ((z * e).comp J₂) = (P₁).comp (z.comp J₂) := rfl
  have h₄ : (P₂).comp ((z * e).comp J₂) = (P₂).comp (z.comp J₂) := rfl
  exact ⟨h₁.symm ▸ zero_mem _, h₂.symm ▸ zero_mem _, h₃.symm ▸ hz.2.2.1, h₄.symm ▸ hz.2.2.2⟩

omit hL in
theorem baseCorner_range (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) :
    (baseProjectionOperator μ L ν (H := H) * z = z ∧
      z * baseProjectionOperator μ L ν (H := H) = z) ↔
      ∃ a ∈ baseAlgebra L ν β π, baseBlock μ L ν a = z := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(P₁).comp (z.comp J₁), hz.1, ?_⟩
    change baseProjectionOperator μ L ν (H := H) * z * baseProjectionOperator μ L ν (H := H) = z
    rw [h₁, h₂]
  · rintro ⟨a, -, rfl⟩
    exact ⟨ContinuousLinearMap.ext fun _ => rfl, ContinuousLinearMap.ext fun _ => rfl⟩

omit hL in
theorem inducedCorner_range (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) :
    (inducedProjectionOperator μ L ν (H := H) * z = z ∧
      z * inducedProjectionOperator μ L ν (H := H) = z) ↔
      ∃ c ∈ inducedAlgebra μ L β π, inducedBlock μ L ν c = z := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(P₂).comp (z.comp J₂), hz.2.2.2, ?_⟩
    change inducedProjectionOperator μ L ν (H := H) * z *
      inducedProjectionOperator μ L ν (H := H) = z
    rw [h₁, h₂]
  · rintro ⟨c, -, rfl⟩
    exact ⟨ContinuousLinearMap.ext fun _ => rfl, ContinuousLinearMap.ext fun _ => rfl⟩

omit hL in
theorem baseColumns_right (u : Linking μ L ν β π) (hu : u ∈ baseColumns μ L ν β π) :
    u.val * baseProjectionOperator μ L ν (H := H) = u.val := by
  rcases hu with ⟨a, rfl⟩ | ⟨x, rfl⟩ <;> exact ContinuousLinearMap.ext fun _ => rfl

omit hL in
theorem inducedColumns_right (u : Linking μ L ν β π) (hu : u ∈ inducedColumns μ L ν β π) :
    u.val * inducedProjectionOperator μ L ν (H := H) = u.val := by
  rcases hu with ⟨c, rfl⟩ | ⟨x, rfl⟩
  · exact ContinuousLinearMap.ext fun _ => rfl
  · have h : (star (vectorElement μ L ν β π x)).val = (J₁).comp ((adjoint x.val).comp P₂) := by
      change star ((J₂).comp (x.val.comp P₁)) = _
      rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftProjection,
        adjoint_rightInclusion, ContinuousLinearMap.comp_assoc]
    change (star (vectorElement μ L ν β π x)).val * inducedProjectionOperator μ L ν (H := H) =
      (star (vectorElement μ L ν β π x)).val
    rw [h]
    exact ContinuousLinearMap.ext fun _ => rfl

omit hL in
theorem base_closure_full (W : Set (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)))
    (hW : IsClosed W) (h0 : (0 : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) ∈ W)
    (hadd : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) (hsmul : ∀ (c : ℂ), ∀ a ∈ W, c • a ∈ W)
    (hmul : ∀ u ∈ Subtype.val '' baseColumns μ L ν β π, ∀ v ∈ Subtype.val '' baseColumns μ L ν β π,
      u * star v ∈ W)
    (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) : z ∈ W := by
  let N : Submodule ℂ (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) :=
    { carrier := W
      zero_mem' := h0
      add_mem' := fun ha hb => hadd _ ha _ hb
      smul_mem' := fun c _ ha => hsmul c _ ha }
  have h := linking_mem_baseColumnSpan μ L ν β π ⟨z, hz⟩
  have hle : columnSpan μ L ν β π (baseColumns μ L ν β π) ≤ N := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hW
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hmul u.val ⟨u, hu, rfl⟩ v.val ⟨v, hv, rfl⟩
  exact hle h

omit hL in
theorem induced_closure_full (W : Set (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)))
    (hW : IsClosed W) (h0 : (0 : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) ∈ W)
    (hadd : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) (hsmul : ∀ (c : ℂ), ∀ a ∈ W, c • a ∈ W)
    (hmul : ∀ u ∈ Subtype.val '' inducedColumns μ L ν β π, ∀ v ∈ Subtype.val '' inducedColumns μ L ν β π,
      u * star v ∈ W)
    (z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))
    (hz : z ∈ linkingAlgebra μ L ν β π) : z ∈ W := by
  let N : Submodule ℂ (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) :=
    { carrier := W
      zero_mem' := h0
      add_mem' := fun ha hb => hadd _ ha _ hb
      smul_mem' := fun c _ ha => hsmul c _ ha }
  have h := linking_mem_inducedColumnSpan μ L ν β π ⟨z, hz⟩
  have hle : columnSpan μ L ν β π (inducedColumns μ L ν β π) ≤ N := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hW
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hmul u.val ⟨u, hu, rfl⟩ v.val ⟨v, hv, rfl⟩
  exact hle h

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem baseProjection_sq : baseProjectionOperator μ L ν (H := H) * baseProjectionOperator μ L ν (H := H) =
    baseProjectionOperator μ L ν (H := H) :=
  ContinuousLinearMap.ext fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] hL in
theorem baseProjection_star : star (baseProjectionOperator μ L ν (H := H)) = baseProjectionOperator μ L ν (H := H) := by
  change adjoint ((J₁).comp P₁) = (J₁).comp P₁
  rw [adjoint_comp, adjoint_leftInclusion, adjoint_leftProjection]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem baseBlock_add (a b : Lp H 2 ν →L[ℂ] Lp H 2 ν) : baseBlock μ L ν (a + b) = baseBlock μ L ν a + baseBlock μ L ν b :=
  ContinuousLinearMap.ext fun x => map_add (J₁) (a (P₁ x)) (b (P₁ x))

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem baseBlock_smul (c : ℂ) (a : Lp H 2 ν →L[ℂ] Lp H 2 ν) : baseBlock μ L ν (c • a) = c • baseBlock μ L ν a :=
  ContinuousLinearMap.ext fun x => map_smul (J₁) c (a (P₁ x))

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem baseBlock_mul (a b : Lp H 2 ν →L[ℂ] Lp H 2 ν) : baseBlock μ L ν (a * b) = baseBlock μ L ν a * baseBlock μ L ν b :=
  ContinuousLinearMap.ext fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] hL in
theorem baseBlock_star (a : Lp H 2 ν →L[ℂ] Lp H 2 ν) : baseBlock μ L ν (star a) = star (baseBlock μ L ν a) := by
  change (J₁).comp ((star a).comp P₁) = star ((J₁).comp (a.comp P₁))
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftInclusion,
    adjoint_leftProjection, ContinuousLinearMap.comp_assoc]

omit hL in
theorem baseColumns_mem : ∀ u ∈ Subtype.val '' baseColumns μ L ν β π,
    u ∈ linkingAlgebra μ L ν β π := by
  rintro _ ⟨u, -, rfl⟩
  exact u.property

omit hL in
theorem baseColumns_image_right : ∀ u ∈ Subtype.val '' baseColumns μ L ν β π,
    u * baseProjectionOperator μ L ν (H := H) = u := by
  rintro _ ⟨u, hu, rfl⟩
  exact baseColumns_right μ L ν β π u hu

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem inducedProjection_sq : inducedProjectionOperator μ L ν (H := H) * inducedProjectionOperator μ L ν (H := H) =
    inducedProjectionOperator μ L ν (H := H) :=
  ContinuousLinearMap.ext fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] hL in
theorem inducedProjection_star : star (inducedProjectionOperator μ L ν (H := H)) = inducedProjectionOperator μ L ν (H := H) := by
  change adjoint ((J₂).comp P₂) = (J₂).comp P₂
  rw [adjoint_comp, adjoint_rightInclusion, adjoint_rightProjection]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem inducedBlock_add (a b : Lp H 2 μ →L[ℂ] Lp H 2 μ) : inducedBlock μ L ν (a + b) = inducedBlock μ L ν a + inducedBlock μ L ν b :=
  ContinuousLinearMap.ext fun x => map_add (J₂) (a (P₂ x)) (b (P₂ x))

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem inducedBlock_smul (c : ℂ) (a : Lp H 2 μ →L[ℂ] Lp H 2 μ) : inducedBlock μ L ν (c • a) = c • inducedBlock μ L ν a :=
  ContinuousLinearMap.ext fun x => map_smul (J₂) c (a (P₂ x))

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] hL in
theorem inducedBlock_mul (a b : Lp H 2 μ →L[ℂ] Lp H 2 μ) : inducedBlock μ L ν (a * b) = inducedBlock μ L ν a * inducedBlock μ L ν b :=
  ContinuousLinearMap.ext fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] hL in
theorem inducedBlock_star (a : Lp H 2 μ →L[ℂ] Lp H 2 μ) : inducedBlock μ L ν (star a) = star (inducedBlock μ L ν a) := by
  change (J₂).comp ((star a).comp P₂) = star ((J₂).comp (a.comp P₂))
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_rightInclusion,
    adjoint_rightProjection, ContinuousLinearMap.comp_assoc]

omit hL in
theorem inducedColumns_mem : ∀ u ∈ Subtype.val '' inducedColumns μ L ν β π,
    u ∈ linkingAlgebra μ L ν β π := by
  rintro _ ⟨u, -, rfl⟩
  exact u.property

omit hL in
theorem inducedColumns_image_right : ∀ u ∈ Subtype.val '' inducedColumns μ L ν β π,
    u * inducedProjectionOperator μ L ν (H := H) = u := by
  rintro _ ⟨u, hu, rfl⟩
  exact inducedColumns_right μ L ν β π u hu

end Bost.Criterion.Haar.Green
