module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open scoped Classical unitInterval

namespace Bost.KTheory.WoodExtend

def clamp (r : ℝ) : I := ⟨min 1 (max 0 r),le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem continuous_clamp : Continuous clamp := by
  apply Continuous.subtype_mk
  change Continuous fun r : ℝ => min 1 (max 0 r)
  fun_prop

theorem clamp_eq {r : ℝ} (hr₀ : 0≤r) (hr₁ : r≤1) : (clamp r : ℝ)=r := by
  change min 1 (max 0 r)=r
  rw [max_eq_right hr₀,min_eq_right hr₁]

@[simp] theorem clamp_zero : clamp 0=0 := Subtype.ext (clamp_eq (by norm_num) (by norm_num))
@[simp] theorem clamp_one : clamp 1=1 := Subtype.ext (clamp_eq (by norm_num) (by norm_num))

def leftParam (s z : I) : I := clamp (s.val-3*z.val)
def rightParam (s z : I) : I := clamp (s.val-3*(1-z.val))
def middleParam (s z : I) : I := clamp ((z.val-s.val/3)/(1-2*s.val/3))

theorem continuous_leftParam : Continuous fun w : I×I => leftParam w.1 w.2 :=
  continuous_clamp.comp (by fun_prop)
theorem continuous_rightParam : Continuous fun w : I×I => rightParam w.1 w.2 :=
  continuous_clamp.comp (by fun_prop)
theorem continuous_middleParam : Continuous fun w : I×I => middleParam w.1 w.2 := by
  apply continuous_clamp.comp
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro w; linarith [w.1.2.2]

theorem left_at_join (s z : I) (h : z.val=s.val/3) : leftParam s z=0 := by
  unfold leftParam; rw [h,show s.val-3*(s.val/3)=0 by ring,clamp_zero]

theorem right_at_join (s z : I) (h : 1-z.val=s.val/3) : rightParam s z=0 := by
  unfold rightParam; rw [h,show s.val-3*(s.val/3)=0 by ring,clamp_zero]

theorem middle_at_left (s z : I) (h : z.val=s.val/3) : middleParam s z=0 := by
  unfold middleParam; rw [h,sub_self,zero_div,clamp_zero]

theorem middle_at_right (s z : I) (h : 1-z.val=s.val/3) : middleParam s z=1 := by
  unfold middleParam
  rw [show z.val-s.val/3=1-2*s.val/3 by linarith,div_self (by linarith [s.2.2]),clamp_one]

@[simp] theorem leftParam_zero (s : I) : leftParam s 0=s := by
  apply Subtype.ext
  change (clamp (s.val-3*0):ℝ)=s.val
  simp only [mul_zero,sub_zero]
  exact (clamp_eq s.2.1 s.2.2)

@[simp] theorem rightParam_one (s : I) : rightParam s 1=s := by
  apply Subtype.ext
  change (clamp (s.val-3*(1-1)) : ℝ)=s.val
  simp only [sub_self,mul_zero,sub_zero]
  exact clamp_eq s.2.1 s.2.2

@[simp] theorem middleParam_zero (z : I) : middleParam 0 z=z := by
  apply Subtype.ext
  change (clamp ((z.val-0/3)/(1-2*0/3)) : ℝ)=z.val
  simp only [zero_div,sub_zero,mul_zero,div_one]
  exact clamp_eq z.2.1 z.2.2

section Extend
variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

def extend (L M R : I×Z→Y) (s z : I) (x : Z) : Y :=
  if z.val ≤ s.val/3 then L (leftParam s z,x)
  else if 1-z.val ≤ s.val/3 then R (rightParam s z,x)
  else M (middleParam s z,x)

theorem continuous_extend {L M R : I×Z→Y} (hL : Continuous L) (hM : Continuous M) (hR : Continuous R)
    (h₀ : ∀ x, L (0,x)=M (0,x)) (h₁ : ∀ x, R (0,x)=M (1,x)) :
    Continuous fun w : I×(I×Z) => extend L M R w.1 w.2.1 w.2.2 := by
  unfold extend
  have hp : Continuous fun w : I×(I×Z) => (w.1,w.2.1) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hx : Continuous fun w : I×(I×Z) => w.2.2 := continuous_snd.comp continuous_snd
  have hz : Continuous fun w : I×(I×Z) => w.2.1.val := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hs : Continuous fun w : I×(I×Z) => w.1.val/3 := by fun_prop
  have hmid : Continuous fun w : I×(I×Z) => M (middleParam w.1 w.2.1,w.2.2) := hM.comp ((continuous_middleParam.comp hp).prodMk hx)
  have hright : Continuous fun w : I×(I×Z) => R (rightParam w.1 w.2.1,w.2.2) := hR.comp ((continuous_rightParam.comp hp).prodMk hx)
  have hleft : Continuous fun w : I×(I×Z) => L (leftParam w.1 w.2.1,w.2.2) := hL.comp ((continuous_leftParam.comp hp).prodMk hx)
  have hrightmid : Continuous fun w : I×(I×Z) => if 1-w.2.1.val≤w.1.val/3 then R (rightParam w.1 w.2.1,w.2.2) else M (middleParam w.1 w.2.1,w.2.2) := by
    apply Continuous.if_le hright hmid (continuous_const.sub hz) hs
    intro w hw
    rw [right_at_join _ _ hw,middle_at_right _ _ hw,h₁]
  apply Continuous.if_le hleft hrightmid hz hs
  intro w hw
  rw [ite_eq_right (by linarith [w.1.2.2]),left_at_join _ _ hw,middle_at_left _ _ hw,h₀]

omit [TopologicalSpace Z] [TopologicalSpace Y] in
@[simp] theorem extend_left (L M R : I×Z→Y) (s : I) (x : Z) : extend L M R s 0 x=L (s,x) := by
  unfold extend
  rw [ite_eq_left (by change (0:ℝ) ≤ s.val/3; linarith [s.2.1]),leftParam_zero]

omit [TopologicalSpace Z] [TopologicalSpace Y] in
@[simp] theorem extend_right (L M R : I×Z→Y) (s : I) (x : Z) : extend L M R s 1 x=R (s,x) := by
  unfold extend
  rw [ite_eq_right (by change ¬(1:ℝ) ≤ s.val/3; linarith [s.2.2]),ite_eq_left (by change (1:ℝ)-1≤s.val/3; linarith [s.2.1]),rightParam_one]

omit [TopologicalSpace Z] [TopologicalSpace Y] in
theorem extend_start {L M R : I×Z→Y} (h₀ : ∀ x,L (0,x)=M (0,x)) (h₁ : ∀ x,R (0,x)=M (1,x)) (z : I) (x : Z) :
    extend L M R 0 z x=M (z,x) := by
  unfold extend
  split_ifs with hl hr
  · have hz : z=0 := Subtype.ext (by change z.val=0; change z.val≤0/3 at hl; linarith [z.2.1])
    rw [hz,leftParam_zero,h₀]
  · have hz : z=1 := Subtype.ext (by change z.val=1; change 1-z.val≤0/3 at hr; linarith [z.2.2])
    rw [hz,rightParam_one,h₁]
  · rw [middleParam_zero]

end Extend
end Bost.KTheory.WoodExtend
