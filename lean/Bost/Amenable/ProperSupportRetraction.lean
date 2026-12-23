module

public import Bost.Amenable.ProperSupportDivision

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement Bost.KK.Proper
open MeyerNest.Loop MeyerNest.KKCone Factorization unitInterval

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

variable {R S T : SubMulAction G P.space} (d : Division R S T)
    (hR : IsOpen (R : Set P.space)) (hS : IsOpen (S : Set P.space)) (hT : IsOpen (T : Set P.space))

omit [SecondCountableTopology G] in
theorem supportFrom_to (a : (P.supportObject R).susp.alg.carrier) :
    (P.supportDeform d hR 1).toHom a =
      (P.supportFromCone d).toHom ((P.supportToCone d hS hT).toHom a) := by
  apply atTime_injective (P.supportObject R)
  intro t
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  refine (P.supportDeform_one_at d hR a t x).trans ?_
  rw [supportFromCone,join_eval]
  rcases le_total (2*t.val) 1 with h|h
  · rw [join_early _ _ _ _ _ h,P.supportEval_toCone]
    change _ = P.pointQuot x (P.supportSample d.time (Division.leftTime (cut (2*t.val))) hS
      (d.toLeft _) a).val
    rw [P.supportSample_fiber]
    change P.pointQuot x (P.supportValues a (cut (2*t.val-1+(d.time x).val))) =
      P.pointQuot x (P.supportValues a (cut ((cut (2*t.val)).val-1+(d.time x).val)))
    rw [Division.cut_value (by linarith [t.prop.1]) h]
  · rw [join_late _ _ _ (P.supportSame d) _ _ h,P.supportEval_toCone]
    change _ = P.pointQuot x (P.supportSample d.time (Division.rightTime (cut (2-2*t.val))) hT
      (d.toRight _) a).val
    rw [P.supportSample_fiber]
    change P.pointQuot x (P.supportValues a (cut (2*t.val-1+(d.time x).val))) =
      P.pointQuot x (P.supportValues a (cut (1-(cut (2-2*t.val)).val+(d.time x).val)))
    rw [Division.cut_value (r:=2-2*t.val) (by linarith [t.prop.2]) (by linarith),
      show 1-(2-2*t.val)=2*t.val-1 by ring]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

def topSupportIso : P.supportObject ⊤ ≅ P.obj where
  hom := ofHom (P.supportInclusion ⊤)
  inv := ofHom P.topSupportInverse
  hom_inv_id := by
    rw [← ofHom_comp,show (P.supportInclusion ⊤).comp P.topSupportInverse = EquivHom.id _ from
      EquivHom.ext (fun _ => rfl),ofHom_id]
  inv_hom_id := by
    rw [← ofHom_comp,show P.topSupportInverse.comp (P.supportInclusion ⊤) = EquivHom.id _ from
      EquivHom.ext (fun _ => rfl),ofHom_id]

include hR in
theorem supportIdentity :
    ofHom (P.supportToCone d hS hT) ≫ ofHom (P.supportFromCone d) =
      𝟙 (P.supportObject R).susp := by
  rw [← ofHom_comp,← ofHom_id]
  exact (homotopic (p := EquivHom.id (P.supportObject R).susp)
    (q := (P.supportToCone d hS hT).comp (P.supportFromCone d)) (P.supportDeform d hR)
    (P.supportDeform_continuous d hR) (P.supportDeform_zero d hR) (P.supportFrom_to d hR hS hT)).symm

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
