module

public import Definitions.KDefs

@[expose] public section

noncomputable section

namespace Bost.Bott

variable {d : ℕ}

def a (v : Fin d → ℝ) := max 0 (1 - ‖v‖)

def b (v : Fin d → ℝ) := ∑ i, (v i)^2

def u (v : Fin d → ℝ) := (b v - a v ^ 2) / (b v + a v ^ 2)

def w (v : Fin d → ℝ) := 2 * a v / (b v + a v ^ 2)

def y (v : Fin d → ℝ) (i : Fin d) := w v * v i

def sphereCoordinates (d : ℕ) :
    {f : C((Fin d → ℝ), ℝ × (Fin d → ℝ)) //
      (∀ v, (f v).1 ^ 2 + ∑ i, ((f v).2 i)^2 = 1) ∧
      (∀ v, 1 ≤ ‖v‖ → f v = (1, 0))} := by
  have den (v : Fin d → ℝ) : 0 < b v + a v ^ 2 := by
    by_cases h : v = 0
    · simp [h,a,b]
    have hp : ∃ i, v i ≠ 0 := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hp
    have hb : 0 < b v := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    positivity

  have cont_a : Continuous (a (d := d)) := by unfold a; fun_prop

  have cont_b : Continuous (b (d := d)) := by unfold b; fun_prop

  have cont_u : Continuous (u (d := d)) :=
    (cont_b.sub (cont_a.pow 2)).div (cont_b.add (cont_a.pow 2)) (fun v => (den v).ne')

  have cont_w : Continuous (w (d := d)) :=
    (continuous_const.mul cont_a).div (cont_b.add (cont_a.pow 2)) (fun v => (den v).ne')

  have cont_y (i : Fin d) : Continuous fun v => y v i := cont_w.mul (continuous_apply i)

  have unit (v : Fin d → ℝ) : (u v)^2 + ∑ i, (y v i)^2 = 1 := by
    have hs : ∑ i, (y v i)^2 = w v ^ 2 * b v := by
      simp only [y,mul_pow]
      exact (Finset.mul_sum _ _ _).symm
    rw [hs]
    have h := den v
    unfold u w
    field_simp
    ring

  have at_infty (v : Fin d → ℝ) (h : 1 ≤ ‖v‖) : u v = 1 ∧ y v = 0 := by
    have ha : a v = 0 := max_eq_left (sub_nonpos.mpr h)
    have hb := den v
    rw [ha, zero_pow two_ne_zero, add_zero] at hb
    exact ⟨by simp [u,ha,hb.ne'],funext fun i => by simp [y,w,ha]⟩

  refine ⟨⟨fun v => (u v, y v), cont_u.prodMk (continuous_pi cont_y)⟩, unit, ?_⟩
  intro v hv
  exact Prod.ext (at_infty v hv).1 (at_infty v hv).2

def circle (v : Fin 1 → ℝ) : ℂ := (u v : ℂ) + (y v 0 : ℂ) * Complex.I

def circleMap : {f : C((Fin 1 → ℝ), ℂ) //
    (∀ v, f v * star (f v) = 1) ∧ ∀ v, 1 ≤ ‖v‖ → f v = 1} := by
  have hu : Continuous (u (d := 1)) := (sphereCoordinates 1).val.continuous.fst
  have hy : Continuous fun v : Fin 1 → ℝ => y v 0 :=
    (continuous_apply 0).comp (sphereCoordinates 1).val.continuous.snd
  refine ⟨⟨circle, by unfold circle; fun_prop⟩, ?_, ?_⟩
  · intro v
    change circle v * star (circle v) = 1
    have h : u v ^ 2 + ∑ i, (y v i)^2 = 1 := (sphereCoordinates 1).property.1 v
    simp only [Fin.sum_univ_one] at h
    apply Complex.ext <;> simp [circle,Complex.mul_re, Complex.mul_im] <;> nlinarith
  · intro v hv
    have h : (u v, y v) = (1, 0) := (sphereCoordinates 1).property.2 v hv
    change circle v = 1
    obtain ⟨hu,hy⟩ := Prod.mk.inj h
    simp [circle, hu, hy]

instance complex : BottData ℂ where
  d := 1
  c := 1
  Y v := Matrix.of fun _ _ => circle v
  Y' v := Matrix.of fun _ _ => star (circle v)
  cont_Y := continuous_matrix fun i j => circleMap.val.continuous
  cont_Y' := continuous_matrix fun i j => circleMap.val.continuous.star
  mul_Y' v := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply,ite_eq_left (Subsingleton.elim i j)]
    exact circleMap.property.1 v
  Y'_mul v := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply,ite_eq_left (Subsingleton.elim i j),mul_comm]
    exact circleMap.property.1 v
  one_of_large v hv := by
    apply Matrix.ext
    intro i j
    change circle v = _
    have h : circle v = 1 := circleMap.property.2 v hv
    simp [h, Matrix.one_apply, Subsingleton.elim i j]
  one_of_large' v hv := by
    apply Matrix.ext
    intro i j
    change star (circle v) = _
    have h : circle v = 1 := circleMap.property.2 v hv
    simp [h, Matrix.one_apply, Subsingleton.elim i j]

def oct (a : ℝ) (b : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![a, -b 0, -b 1, -b 2, -b 3, -b 4, -b 5, -b 6;
     b 0, a, -b 2, b 1, -b 4, b 3, b 6, -b 5;
     b 1, b 2, a, -b 0, -b 5, -b 6, b 3, b 4;
     b 2, -b 1, b 0, a, -b 6, b 5, -b 4, b 3;
     b 3, b 4, b 5, b 6, a, -b 0, -b 1, -b 2;
     b 4, -b 3, b 6, -b 5, b 0, a, b 2, -b 1;
     b 5, -b 6, -b 3, b 4, b 1, -b 2, a, b 0;
     b 6, b 5, -b 4, -b 3, b 2, b 1, -b 0, a]

def octMatrix (a : ℝ) (b : Fin 7 → ℝ) :
    {p : Matrix (Fin 8) (Fin 8) ℝ // p * p.transpose = (a^2 + ∑ i, (b i)^2) • (1 : Matrix (Fin 8) (Fin 8) ℝ)} := by
  refine ⟨oct a b, ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [oct, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def octMap : {f : C((Fin 7 → ℝ), Matrix (Fin 8) (Fin 8) ℝ) //
    (∀ v, f v * (f v).transpose = 1) ∧ ∀ v, 1 ≤ ‖v‖ → f v = 1} := by
  have hu : Continuous (u (d := 7)) := (sphereCoordinates 7).val.continuous.fst
  have hy (i : Fin 7) : Continuous fun v : Fin 7 → ℝ => y v i :=
    (continuous_apply i).comp (sphereCoordinates 7).val.continuous.snd
  refine ⟨⟨fun v => oct (u v) (y v), ?_⟩, ?_, ?_⟩
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [oct] <;> fun_prop
  · intro v
    have h : u v ^ 2 + ∑ i, (y v i)^2 = 1 := (sphereCoordinates 7).property.1 v
    exact (octMatrix (u v) (y v)).property.trans (by rw [h, one_smul])
  · intro v hv
    have h : (u v, y v) = (1, 0) := (sphereCoordinates 7).property.2 v hv
    change oct (u v) (y v) = 1
    obtain ⟨hu,hy⟩ := Prod.mk.inj h
    rw [hu, hy]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [oct]

instance real : BottData ℝ where
  d := 7
  c := 8
  Y v := oct (u v) (y v)
  Y' v := (oct (u v) (y v)).transpose
  cont_Y := octMap.val.continuous
  cont_Y' := continuous_matrix fun i j => octMap.val.continuous.matrix_elem j i
  mul_Y' := octMap.property.1
  Y'_mul v := mul_eq_one_comm.mp (octMap.property.1 v)
  one_of_large := octMap.property.2
  one_of_large' v hv := (congrArg Matrix.transpose (octMap.property.2 v hv)).trans Matrix.transpose_one

instance : NeZero (BottData.d ℂ) := ⟨by change (1 : ℕ) ≠ 0; decide⟩
instance : NeZero (BottData.d ℝ) := ⟨by change (7 : ℕ) ≠ 0; decide⟩
instance : NeZero (BottData.c ℂ) := ⟨by change (1 : ℕ) ≠ 0; decide⟩
instance : NeZero (BottData.c ℝ) := ⟨by change (8 : ℕ) ≠ 0; decide⟩

end Bost.Bott
