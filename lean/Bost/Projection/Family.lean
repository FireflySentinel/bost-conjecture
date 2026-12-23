module

public import Bost.Regular
public import Bost.Projection.Segments

@[expose] public section

noncomputable section
open Filter Topology
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
namespace Bost.Proj
variable {H S : Type} [Group H] [Fintype S] {L : WordLen H} {a M : ℝ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {p : Ell1 H A}

structure Family (L : WordLen H) (a M : ℝ) (S : Type) [Fintype S] where
  ker : I → WordKer H S
  reg : WordKer.Regular L a M ker

namespace Family

instance : Add (Family L a M S) :=
  ⟨fun f g => ⟨fun t => f.ker t + g.ker t, f.reg.add g.reg⟩⟩
instance : Sub (Family L a M S) :=
  ⟨fun f g => ⟨fun t => f.ker t - g.ker t, f.reg.sub g.reg⟩⟩
instance : Mul (Family L a M S) :=
  ⟨fun f g => ⟨fun t => (f.ker t).mul (g.ker t), f.reg.mul g.reg⟩⟩

variable (f g : Family L a M S) (t : I)

@[simp] theorem ker_add : (f+g).ker t = f.ker t + g.ker t := rfl
@[simp] theorem ker_sub : (f-g).ker t = f.ker t - g.ker t := rfl
@[simp] theorem ker_mul : (f*g).ker t = (f.ker t).mul (g.ker t) := rfl

def freeze : Family L a M S := ⟨fun _ => f.ker t, f.reg.frozen t⟩

@[simp] theorem ker_freeze (s : I) : (f.freeze t).ker s = f.ker t := rfl

def scaleTime : Family L a M S :=
  ⟨fun s => (s:ℝ) • f.ker s, f.reg.smul continuous_subtype_val⟩
@[simp] theorem ker_scaleTime : f.scaleTime.ker t = (t:ℝ) • f.ker t := rfl

def segment := f + (g-f).scaleTime
@[simp] theorem segment_start : (f.segment g).ker 0 = f.ker 0 := by simp [segment]
@[simp] theorem segment_end : (f.segment g).ker 1 = g.ker 1 := by simp [segment]

def val (t : I) (_hp : Moment L a M (fun i => ‖p i‖ₑ)) := (f.ker t).eval p

variable (hp : Moment L a M (fun i => ‖p i‖ₑ))
@[simp] theorem val_add : (f+g).val t hp = f.val t hp + g.val t hp :=
  WordKer.eval_add (f.reg.finite hp t) (g.reg.finite hp t)
@[simp] theorem val_sub : (f-g).val t hp = f.val t hp - g.val t hp :=
  WordKer.eval_sub (f.reg.finite hp t) (g.reg.finite hp t)
@[simp] theorem val_mul [DecidableEq S] : (f*g).val t hp = f.val t hp * g.val t hp :=
  WordKer.eval_mul (f.reg.finite hp t) (g.reg.finite hp t)
omit [CompleteSpace A] in
@[simp] theorem val_freeze (s : I) : (f.freeze t).val s hp = f.val t hp := rfl
@[simp] theorem val_scaleTime : f.scaleTime.val t hp = (t:ℝ) • f.val t hp :=
  WordKer.eval_smul (f.reg.finite hp t) _
@[simp] theorem val_segment : (f.segment g).val t hp = line (f.val t hp) (g.val t hp) t := by
  simp only [segment,val_add,val_scaleTime,val_sub,line]

def changeTime (r : I → I) (hr : Continuous r) : Family L a M S :=
  ⟨fun s => f.ker (r s),by
    obtain ⟨C,hC,hb⟩ := f.reg.bound
    exact ⟨⟨C,hC,fun B hB s => hb B hB (r s)⟩,fun B hB s i =>
      (f.reg.cont B hB (r s) i).comp (hr.tendsto s)⟩⟩

def leftTime (t : I) : I := ⟨min 1 (2*(t:ℝ)),le_min zero_le_one
  (mul_nonneg (by norm_num) t.2.1),min_le_left _ _⟩
def rightTime (t : I) : I := ⟨max 0 (2*(t:ℝ)-1),le_max_left _ _,max_le zero_le_one
  (by linarith [t.2.2])⟩

theorem cont_leftTime : Continuous leftTime := by unfold leftTime; fun_prop
theorem cont_rightTime : Continuous rightTime := by unfold rightTime; fun_prop

def join := f.changeTime leftTime cont_leftTime - f.freeze 1 + g.changeTime rightTime cont_rightTime

theorem ker_join : (f.join g).ker t = f.ker (leftTime t) - f.ker 1 + g.ker (rightTime t) := rfl

theorem join_start (h : f.ker 1 = g.ker 0) : (f.join g).ker 0 = f.ker 0 := by
  rw [ker_join,show leftTime 0 = 0 by ext; simp [leftTime],
    show rightTime 0 = 0 by ext; simp [rightTime],h,sub_add_cancel]

@[simp] theorem join_end : (f.join g).ker 1 = g.ker 1 := by
  rw [ker_join,show leftTime 1 = 1 by ext; norm_num [leftTime],
    show rightTime 1 = 1 by ext; norm_num [rightTime],sub_self,zero_add]

theorem join_cases (h : f.ker 1 = g.ker 0) :
    (f.join g).ker t = f.ker (leftTime t) ∨ (f.join g).ker t = g.ker (rightTime t) := by
  rw [ker_join]
  rcases le_total (2*(t:ℝ)) 1 with hl|hr
  · left
    rw [show rightTime t = 0 from Subtype.ext (max_eq_left (sub_nonpos.mpr hl)),h,sub_add_cancel]
  · right
    rw [show leftTime t = 1 from Subtype.ext (min_eq_left hr),sub_self,zero_add]

def Valid [DecidableEq S] (c : Scale) : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (_h1 : ‖(1:A)‖ ≤ 1)
    (p : Ell1 H A) (_he : p*p=p) (hp : Moment L a M (fun i => ‖p i‖ₑ)) (t : I),
      Good c (f.val t hp)

variable {f g} {c : Scale}
theorem Valid.join [DecidableEq S] (hf : f.Valid c) (hg : g.Valid c) (h : f.ker 1 = g.ker 0) :
    (f.join g).Valid c := by
  intro A _ _ _ h1 p he hp t
  rcases f.join_cases g t h with hh|hh
  · rw [val,hh]; exact hf A h1 p he hp _
  · rw [val,hh]; exact hg A h1 p he hp _

end Family
end Bost.Proj
