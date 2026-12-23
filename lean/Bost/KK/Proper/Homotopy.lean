module

public import Bost.KK.Proper.Split

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open unitInterval MeyerNest.Loop MeyerNest.KKCone Factorization

variable {𝕜 : Type} [RCLike 𝕜] {R A B : SubMulAction G Y}

namespace Division

variable (d : Division R A B)

def deformTime : C(I × I,C(I,I)) :=
  (⟨fun p : (I × I) × I =>
    cut ((1 - p.1.1.val) * p.1.2.val +
      p.1.1.val * (2 * p.1.2.val - 1 + p.2.val)),
      by fun_prop⟩ : C((I × I) × I,I)).curry

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem stays (t : I × I) : Lands R R d.time (deformTime t) :=
  fun _ hy hh => (hh hy).elim

def deformPart (a t : I) : EquivHom (ideal 𝕜 R).susp (ideal 𝕜 R) :=
  evaluate d.time (deformTime (a,t)) d.invariant (d.stays (a,t))

variable (x : (ideal 𝕜 R).susp.alg.carrier)

theorem deformPart_continuous :
    Continuous fun p : I × I => (d.deformPart p.1 p.2).toHom x :=
  continuous_evaluate d.time d.invariant deformTime deformTime.continuous d.stays x

theorem deformPart_zero (a : I) : (d.deformPart a 0).toHom x = 0 := by
  apply forget_ext
  intro y
  have h : deformTime (a,0) (d.time y) = 0 := by
    change cut ((1-a.val)*0 + a.val*(2*0-1+(d.time y).val)) = 0
    apply Set.projIcc_of_le_left
    rw [mul_zero,zero_add,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos a.prop.1 (by linarith [(d.time y).prop.2])
  change values x (deformTime (a,0) (d.time y)) y = 0
  rw [h,values_zero]

theorem deformPart_one (a : I) : (d.deformPart a 1).toHom x = 0 := by
  apply forget_ext
  intro y
  have h : deformTime (a,1) (d.time y) = 1 := by
    change cut ((1-a.val)*1 + a.val*(2*1-1+(d.time y).val)) = 1
    apply Set.projIcc_of_right_le
    linarith [mul_nonneg a.prop.1 (d.time y).prop.1]
  change values x (deformTime (a,1) (d.time y)) y = 0
  rw [h,values_one]

theorem deform_curve (a : I) : Continuous fun t => (d.deformPart a t).toHom x :=
  continuous_evaluate d.time d.invariant (fun t : I => deformTime (a,t))
    (deformTime.continuous.comp (show Continuous (fun t : I => (a,t)) by fun_prop))
    (fun t => d.stays (a,t)) x

def deform (a : I) : EquivHom (ideal 𝕜 R).susp (ideal 𝕜 R).susp :=
  into (d.deformPart a)
    (fun z => d.deform_curve z a)
    (fun z => d.deformPart_zero z a) (fun z => d.deformPart_one z a)

theorem deform_continuous : Continuous fun a => (d.deform a).toHom x := by
  apply continuous_into (ideal 𝕜 R)
  simp only [deform,atTime_into]
  exact d.deformPart_continuous x

theorem deform_zero : (d.deform 0).toHom x = x := by
  apply atTime_injective (ideal 𝕜 R)
  intro t
  rw [deform,atTime_into]
  apply forget_ext
  intro y
  change values x (cut ((1 - 0)*t.val + 0*(2*t.val - 1 + (d.time y).val))) y =
    values x t y
  rw [zero_mul,add_zero,sub_zero,one_mul,cut_coe]

theorem deform_one_at (t : I) (y : Y) :
    values ((d.deform 1).toHom x) t y = values x (cut (2*t.val - 1 + (d.time y).val)) y := by
  change forget ((atTime (ideal 𝕜 R) t).toHom ((d.deform 1).toHom x)) y = _
  rw [deform,atTime_into]
  change values x (cut ((1 - 1)*t.val + 1*(2*t.val - 1 + (d.time y).val))) y = _
  rw [sub_self,zero_mul,zero_add,one_mul]

end Division

end Bost.KK.Proper
