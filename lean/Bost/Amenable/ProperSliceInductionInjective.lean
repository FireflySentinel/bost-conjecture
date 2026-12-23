module

public import Bost.Amenable.ProperSliceInductionSection
public import Bost.Amenable.ProperSliceLocalNorm

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.SliceData

open Bost.KK Bost.Statement Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {P : ProperSupportedObject.{max u v,v} G} {K : Subgroup G}
  [IsClosed (K : Set G)] (D : SliceData P K)

local notation "A" => P.obj.alg.carrier
local notation "α₀" => P.obj.alg.action
local notation "X" => P.space
local notation "Y" => G ⧸ K
local notation "q" => D.ideal.fiberHom
local notation "B" => D.ideal.Fiber
local notation "β₀" => D.fiberAction
local notation "Ind" => Induced K β₀

theorem sectionHom_eq_zero (a : A) (ha : D.sectionHom a=0) : a=0 := by
  apply P.localSmallAt_zero a
  intro x
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (D.map x)
  have hq : q (α₀ g⁻¹ a)=0 := by
    have h := congrArg (fun f : Ind => (f : G →ᵇ B) g) ha
    exact h
  have ht := P.sliceFiber_action_kernel D.baseFiber (D.fiberAt (g:Y)) g
    (fun z hz => D.inv_smul_fiber g hz) (α₀ g⁻¹ a) hq
  rw [← (α₀).mul_apply,mul_inv_cancel,(α₀).one_apply] at ht
  rw [(P.sliceIdeal (D.fiberAt (g:Y))).fiberHom_eq_zero,P.sliceIdeal_mem] at ht
  exact P.sliceClosure_localSmallAt (D.fiberAt (g:Y)) (show x ∈ D.fiberAt (g:Y) from hg.symm) ht

theorem sectionHom_injective : Function.Injective D.sectionHom := by
  intro a b hab
  apply sub_eq_zero.mp
  apply D.sectionHom_eq_zero
  rw [map_sub,hab,sub_self]

theorem sectionHom_isometry : Isometry D.sectionHom :=
  NonUnitalStarAlgHom.isometry _ D.sectionHom_injective

theorem sectionHom_closedRange : IsClosed (range D.sectionHom) :=
  D.sectionHom_isometry.isClosedEmbedding.isClosed_range

end Bost.Amenable.HigsonKasparov.SliceData
