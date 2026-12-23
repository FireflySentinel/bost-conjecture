module

public import Bost.KTheory.WoodProjection
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section
noncomputable section
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator
open Bost.TopK Bost.Analytic GenLoop
open Bost.KTheory.WoodProjection

namespace Bost.KTheory.WoodTwistPaths


variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {ι N : Type} [Fintype ι] [DecidableEq ι]

def halfTime (t : I) : I := ⟨|2*t.val-1|, abs_nonneg _, abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩⟩

theorem continuous_halfTime : Continuous halfTime := by
  apply Continuous.subtype_mk
  change Continuous fun t : I => |2*t.val-1|
  fun_prop

@[simp] theorem halfTime_zero : halfTime 0 = 1 := by apply Subtype.ext; norm_num [halfTime]
@[simp] theorem halfTime_one : halfTime 1 = 1 := by apply Subtype.ext; norm_num [halfTime]
theorem halfTime_middle (t : I) (ht : t.val=1/2) : halfTime t=0 := by
  apply Subtype.ext
  change |2*t.val-1|=0
  rw [ht]; norm_num

theorem onProj_conjugate_incl (p : Proj A ι) : onProj conjugateUnit (onProj inclUnit p) = onProj inclUnit p := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact conjugate_inclUnit (p.val i j)

def twist (H : I × (N→I) → Proj (Cplx A) ι) (s t : I) (x : N→I) : Proj (Cplx A) ι :=
  if t.val ≤ 1/2 then H (s*halfTime t,x) else onProj conjugateUnit (H (s*halfTime t,x))

theorem continuous_twist (p : Cubes A ι N) (H : I × (N→I) → Proj (Cplx A) ι)
    (hH : Continuous H) (hH0 : ∀ x, H (0,x)=onProj inclUnit (p x)) :
    Continuous fun w : I × (I × (N→I)) => twist H w.1 w.2.1 w.2.2 := by
  unfold twist
  have h : Continuous fun w : I × (I×(N→I)) => H (w.1*halfTime w.2.1,w.2.2) :=
    hH.comp ((continuous_fst.mul (continuous_halfTime.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  apply Continuous.if_le h ((onProj_continuous conjugateUnit).comp h)
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
  intro w hw
  change w.2.1.val=1/2 at hw
  change H (w.1*halfTime w.2.1,w.2.2) = onProj conjugateUnit (H (w.1*halfTime w.2.1,w.2.2))
  rw [halfTime_middle _ hw,mul_zero,hH0,onProj_conjugate_incl]

theorem twist_start (p : Cubes A ι N) (H : I × (N→I) → Proj (Cplx A) ι)
    (hH0 : ∀ x, H (0,x)=onProj inclUnit (p x)) (t : I) (x : N→I) :
    twist H 0 t x = onProj inclUnit (p x) := by
  unfold twist
  rw [zero_mul,hH0,onProj_conjugate_incl]
  split_ifs <;> rfl

theorem twist_zero (H : I × (N→I) → Proj (Cplx A) ι) (s : I) (x : N→I) :
    twist H s 0 x = H (s,x) := by
  simp [twist]

theorem twist_one (H : I × (N→I) → Proj (Cplx A) ι) (s : I) (x : N→I) :
    twist H s 1 x = onProj conjugateUnit (H (s,x)) := by
  norm_num [twist]

theorem twist_endpoint (H : I × (N→I) → Proj (Cplx A) ι)
    (s : I) (x : N→I) : twist H s 1 x = onProj conjugateUnit (twist H s 0 x) := by
  rw [twist_one,twist_zero]

theorem twist_reference (H : I × (N→I) → Proj (Cplx A) ι) (x : N→I)
    (hx : ∀ s, H (s,x)=reference (Cplx A) ι) (s t : I) :
    twist H s t x = reference (Cplx A) ι := by
  unfold twist
  rw [hx,onProj_ref]
  split_ifs <;> rfl

def cubeJoin (x : N→I) (t : I) : (Unit ⊕ N) → I := Sum.elim (fun _ => t) x

def cubeSplit (x : (Unit ⊕ N)→I) : I × (N→I) := (x (.inl ()),fun j => x (.inr j))

theorem continuous_cubeJoin : Continuous fun w : I × (N→I) => cubeJoin w.2 w.1 := by
  apply continuous_pi
  rintro (_|i)
  · exact continuous_fst
  · exact (continuous_apply i).comp continuous_snd

theorem continuous_cubeSplit : Continuous (cubeSplit (N:=N)) :=
  (continuous_apply (Sum.inl () : Unit ⊕ N)).prodMk (continuous_pi fun j => continuous_apply (Sum.inr j : Unit ⊕ N))

@[simp] theorem cubeSplit_join (x : N→I) (t : I) : cubeSplit (cubeJoin x t)=(t,x) := rfl

theorem cubeJoin_split (x : (Unit ⊕ N)→I) : cubeJoin (cubeSplit x).2 (cubeSplit x).1=x := by
  funext y
  rcases y with (_|i) <;> rfl

theorem cubeJoin_boundary (x : N→I) (t : I) : cubeJoin x t ∈ Cube.boundary (Unit ⊕ N) ↔
    x ∈ Cube.boundary N ∨ t=0 ∨ t=1 := by
  simp only [Cube.boundary,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨(_|i),h⟩
    · exact Or.inr h
    · exact Or.inl ⟨i,h⟩
  · rintro (⟨i,h⟩| h)
    · exact ⟨.inr i,h⟩
    · exact ⟨.inl (),h⟩

def extraCube (F : I × (N→I) → Proj A ι) (hF : Continuous F)
    (hB : ∀ x t, x∈Cube.boundary N ∨ t=0 ∨ t=1 → F (t,x)=reference A ι) :
    Cubes A ι (Unit ⊕ N) :=
  ⟨⟨fun x => F (cubeSplit x), hF.comp continuous_cubeSplit⟩, fun x hx =>
    hB _ _ ((cubeJoin_boundary (cubeSplit x).2 (cubeSplit x).1).1 (by rw [cubeJoin_split]; exact hx))⟩

omit [NormedAlgebra ℝ A] in
@[simp] theorem extraCube_join (F : I × (N→I) → Proj A ι) (hF : Continuous F)
    (hB : ∀ x t, x∈Cube.boundary N ∨ t=0 ∨ t=1 → F (t,x)=reference A ι)
    (x : N→I) (t : I) : extraCube F hF hB (cubeJoin x t)=F (t,x) := rfl

def leftTime (s : I) : I := ⟨min 1 (2*s.val), le_min zero_le_one (by nlinarith [s.2.1]),min_le_left _ _⟩
def rightTime (s : I) : I := ⟨max 0 (2*s.val-1), le_max_left _ _,max_le zero_le_one (by linarith [s.2.2])⟩

theorem continuous_leftTime : Continuous leftTime := by
  apply Continuous.subtype_mk; change Continuous fun s : I => min 1 (2*s.val); fun_prop

theorem continuous_rightTime : Continuous rightTime := by
  apply Continuous.subtype_mk; change Continuous fun s : I => max 0 (2*s.val-1); fun_prop

@[simp] theorem leftTime_zero : leftTime 0=0 := by apply Subtype.ext; norm_num [leftTime]
@[simp] theorem leftTime_one : leftTime 1=1 := by apply Subtype.ext; norm_num [leftTime]
@[simp] theorem rightTime_zero : rightTime 0=0 := by apply Subtype.ext; norm_num [rightTime]
@[simp] theorem rightTime_one : rightTime 1=1 := by apply Subtype.ext; norm_num [rightTime]

theorem leftTime_middle (s:I) (hs:s.val=1/2) : leftTime s=1 := by
  apply Subtype.ext; change min 1 (2*s.val)=1; rw [hs]; norm_num

theorem rightTime_middle (s:I) (hs:s.val=1/2) : rightTime s=0 := by
  apply Subtype.ext; change max 0 (2*s.val-1)=0; rw [hs]; norm_num

section Glue
variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

def concat (P Q : I×Z→Y) (s : I) (x : Z) : Y :=
  if s.val≤1/2 then P (leftTime s,x) else Q (rightTime s,x)

theorem continuous_concat {P Q : I×Z→Y} (hP : Continuous P) (hQ : Continuous Q)
    (h : ∀ x,P (1,x)=Q (0,x)) : Continuous fun w : I×Z => concat P Q w.1 w.2 := by
  unfold concat
  apply Continuous.if_le (hP.comp ((continuous_leftTime.comp continuous_fst).prodMk continuous_snd))
    (hQ.comp ((continuous_rightTime.comp continuous_fst).prodMk continuous_snd)) (continuous_subtype_val.comp continuous_fst) continuous_const
  intro w hw
  change w.1.val=1/2 at hw
  change P (leftTime w.1,w.2)=Q (rightTime w.1,w.2)
  rw [leftTime_middle _ hw,rightTime_middle _ hw,h]

omit [TopologicalSpace Z] [TopologicalSpace Y] in
@[simp] theorem concat_zero (P Q : I×Z→Y) (x : Z) : concat P Q 0 x=P (0,x) := by simp [concat]
omit [TopologicalSpace Z] [TopologicalSpace Y] in
@[simp] theorem concat_one (P Q : I×Z→Y) (x : Z) : concat P Q 1 x=Q (1,x) := by norm_num [concat]

end Glue

end Bost.KTheory.WoodTwistPaths
