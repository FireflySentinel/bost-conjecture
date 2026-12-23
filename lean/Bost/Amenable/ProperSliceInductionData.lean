module

public import Bost.Amenable.ProperSliceCentralAction
public import Bost.Amenable.ProperSliceQuotientAction
public import Bost.Analytic.KasparovGroupRestriction
public import Bost.KK.Induction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.KK Bost.Statement Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : ProperSupportedObject.{max u v,v} G) (K : Subgroup G)

structure SliceData where
  map : P.space → G ⧸ K
  continuous_map : Continuous map
  equivariant (g : G) (x : P.space) : map (g • x) = g • map x

namespace SliceData

variable {P K} (D : SliceData P K)

local notation "A" => P.obj.alg.carrier
local notation "α₀" => P.obj.alg.action
local notation "X" => P.space
local notation "Y" => G ⧸ K

def fiberAt (y : Y) : Set X := D.map ⁻¹' {y}

abbrev baseFiber : Set X := D.fiberAt ((1:G):Y)

theorem fiberAt_isClosed [IsClosed (K : Set G)] [T2Space G] (y : Y) :
    IsClosed (D.fiberAt y) := isClosed_singleton.preimage D.continuous_map

omit [IsTopologicalGroup G] in
theorem smul_baseFiber (g : G) {x : X} (hx : x ∈ D.baseFiber) :
    g • x ∈ D.fiberAt (g:Y) := by
  change D.map x=((1:G):Y) at hx
  change D.map (g • x)=(g:Y)
  rw [D.equivariant,hx]
  change ((g*1:G):Y)=(g:Y)
  rw [mul_one]

omit [IsTopologicalGroup G] in
theorem inv_smul_fiber (g : G) {x : X} (hx : x ∈ D.fiberAt (g:Y)) :
    g⁻¹ • x ∈ D.baseFiber := by
  change D.map x=(g:Y) at hx
  change D.map (g⁻¹ • x)=((1:G):Y)
  rw [D.equivariant,hx]
  change ((g⁻¹*g:G):Y)=((1:G):Y)
  rw [inv_mul_cancel]

abbrev ideal := P.sliceIdeal D.baseFiber

def subgroupAction : IsometricAction ℂ K A := (α₀).pullbackGroup K.subtype

instance subgroupAction_star : (subgroupAction (P:=P) (K:=K)).PreservesStar where
  map_star k a := IsometricAction.PreservesStar.map_star (α:=α₀) k a

instance subgroupAction_continuous : (subgroupAction (P:=P) (K:=K)).StronglyContinuous where
  continuous_orbit a := (IsometricAction.StronglyContinuous.continuous_orbit (α:=α₀) a).comp continuous_subtype_val

omit [IsTopologicalGroup G] in
theorem ideal_invariant (k : K) (a : A) (ha : D.ideal.fiberHom a=0) :
    D.ideal.fiberHom (subgroupAction (P:=P) (K:=K) k a)=0 := by
  apply P.sliceFiber_action_kernel D.baseFiber D.baseFiber (k:G) ?_ a ha
  intro x hx
  change D.map x=((1:G):Y) at hx
  change D.map ((k:G)⁻¹ • x)=((1:G):Y)
  rw [D.equivariant,hx]
  change (((k:G)⁻¹*1:G):Y)=((1:G):Y)
  rw [mul_one]
  exact QuotientGroup.eq.mpr (by simpa only [inv_inv,mul_one] using k.2)

def fiberAction : IsometricAction ℂ K D.ideal.Fiber :=
  D.ideal.fiberAction (subgroupAction (P:=P) (K:=K)) D.ideal_invariant

instance fiberAction_star : D.fiberAction.PreservesStar :=
  inferInstanceAs (D.ideal.fiberAction (subgroupAction (P:=P) (K:=K)) D.ideal_invariant).PreservesStar

instance fiberAction_continuous : D.fiberAction.StronglyContinuous :=
  inferInstanceAs (D.ideal.fiberAction (subgroupAction (P:=P) (K:=K)) D.ideal_invariant).StronglyContinuous

omit [IsTopologicalGroup G] in
theorem fiberAction_mk (k : K) (a : A) :
    D.fiberAction k (D.ideal.fiberHom a)=D.ideal.fiberHom (α₀ k a) :=
  D.ideal.fiberAction_mk (subgroupAction (P:=P) (K:=K)) D.ideal_invariant k a

def fiberObj : Obj.{max u v} ℂ K where
  alg := GAlgebra.ofCStar D.ideal.Fiber D.fiberAction
  admissible := GAlgebra.ofCStar_admissible _ _
  continuous := inferInstanceAs D.fiberAction.StronglyContinuous

end SliceData
end Bost.Amenable.HigsonKasparov
