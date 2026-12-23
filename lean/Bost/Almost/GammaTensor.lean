module

public import Bost.Almost.TensorJoint
public import Bost.Almost.TensorUnit

@[expose] public section

noncomputable section
open Bost.Analytic Bost.LocallyCompact Bost.Lafforgue

namespace Bost.Almost

universe u

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
  (π : G →* Q) (hπ : Continuous π) (L : ContinuousLength Q)
  {N : Type u} [NonUnitalCStarAlgebra N] [TopologicalSpace.SeparableSpace N]
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local instance : PartialOrder N := CStarAlgebra.spectralOrder N
local instance : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N

variable (c : ContinuousKasparovCycle.{_, _, _, _, 0} (trivialComplexAction Q) (trivialComplexAction Q))

local notation "M" => L.pullback π hπ

theorem gamma_tensor_compatibility :
    BanachKK.tensorScalar ν (BanachKK.pullbackAs π hπ
      (α' := trivialComplexAction G) (β' := trivialComplexAction G)
      (fun _ _ => rfl) (fun _ _ => rfl) (iota L c).toKK) =
      (iota M ((c.pullbackGroupAs π hπ (trivialComplexAction G) (fun _ _ => rfl)).tensor ν)).toKK := by
  let d : ContinuousKasparovCycle (trivialComplexAction G) (trivialComplexAction G) :=
    c.pullbackGroupAs π hπ (trivialComplexAction G) (fun _ _ => rfl)
  have hd : (iota M d).toKK = BanachKK.pullbackAs π hπ
      (α' := trivialComplexAction G) (β' := trivialComplexAction G)
      (fun _ _ => rfl) (fun _ _ => rfl) (iota L c).toKK :=
    iota_pullbackAs_toKK L c π hπ (trivialComplexAction G) (fun _ _ => rfl)
  rw [← hd, BanachKK.tensorScalar_toKK]
  exact iota_tensorScalar M ν d

theorem gamma_tensor_unit (h : (iota L c).toKK = (scalarBanachUnit L).toKK) :
    (iota M ((c.pullbackGroupAs π hπ (trivialComplexAction G) (fun _ _ => rfl)).tensor ν)).toKK =
      (BanachCycle.unit ν M (fun b {_} => cstar_approx_left N b _) (fun b {_} => cstar_approx_right N b _)).toKK := by
  rw [← gamma_tensor_compatibility π hπ L ν c, h]
  have hu : BanachKK.pullbackAs π hπ
      (α' := trivialComplexAction G) (β' := trivialComplexAction G)
      (fun _ _ => rfl) (fun _ _ => rfl) (scalarBanachUnit L).toKK =
      (scalarBanachUnit M).toKK :=
    BanachCycle.toKK_eq_of_iso (BanachCycle.unit_pullbackAs π hπ
      (β := trivialComplexAction Q) (β' := trivialComplexAction G) (L := L)
      (fun _ _ => rfl) scalar_approx_left scalar_approx_right)
  rw [hu, BanachKK.tensorScalar_toKK]
  exact BanachCycle.toKK_eq_of_iso (BanachCycle.tensorScalar_unit M ν)

end Bost.Almost
