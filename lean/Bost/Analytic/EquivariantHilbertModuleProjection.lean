module

public import Bost.Analytic.HilbertModuleProjectionRange
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)
    (P : E.hilbert.adjointable) (hP : ∀ g, E.translate g P=P)

include hP

theorem projection_commutes_action (g : G) (x : E.hilbert.V) :
    P.val (E.act g x)=E.act g (P.val x) := by
  have h := congrArg (fun Q : E.hilbert.adjointable => Q.val (E.act g x)) (hP g)
  change E.act g (P.val (E.act g⁻¹ (E.act g x)))=P.val (E.act g x) at h
  rw [← E.act_mul,inv_mul_cancel,E.act_one] at h
  exact h.symm

def fixedAction (g : G) (x : E.hilbert.fixedVectors P) : E.hilbert.fixedVectors P :=
  ⟨E.act g x.val,(E.hilbert.mem_fixedVectors P _).2 (by
    rw [E.projection_commutes_action P hP,(E.hilbert.mem_fixedVectors P _).1 x.property])⟩

def fixedEquivariantModule : EquivariantHilbertModule β where
  hilbert := E.hilbert.fixedHilbertModule P
  act g :=
    { toLinearEquiv :=
        { toFun := E.fixedAction P hP g
          invFun := E.fixedAction P hP g⁻¹
          left_inv x := Subtype.ext (by
            change E.act g⁻¹ (E.act g x.val)=x.val
            rw [← E.act_mul,inv_mul_cancel,E.act_one])
          right_inv x := Subtype.ext (E.act_inv g x.val)
          map_add' x y := Subtype.ext ((E.act g).map_add x.val y.val)
          map_smul' r x := Subtype.ext ((E.act g).map_smul r x.val) }
      norm_map' x := (E.act g).norm_map x.val }
  act_one x := Subtype.ext (E.act_one x.val)
  act_mul g h x := Subtype.ext (E.act_mul g h x.val)
  act_right g x b := Subtype.ext (E.act_right g x.val b)
  act_inner g x y := E.act_inner g x.val y.val

theorem fixedEquivariantModule_action_val (g : G) (x : (E.fixedEquivariantModule P hP).hilbert.V) :
    ((E.fixedEquivariantModule P hP).act g x).val=E.act g x.val := rfl

instance [TopologicalSpace G] [E.StronglyContinuous] :
    (E.fixedEquivariantModule P hP).StronglyContinuous where
  continuous_orbit x := (StronglyContinuous.continuous_orbit (E := E) x.val).subtype_mk _

end Bost.Analytic.EquivariantHilbertModule
