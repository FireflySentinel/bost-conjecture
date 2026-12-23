module

public import Bost.Analytic.GradedCalkinProductContinuity
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open scoped unitInterval CStarAlgebra

namespace Bost.Analytic.GradedCalkinProductPartition

variable {X : Type*} [CStarAlgebra X] [PartialOrder X] [StarOrderedRing X]

def blend (t : I) (x y : X) : X := (1-t.val) • x+t.val • y

omit [PartialOrder X] [StarOrderedRing X] in
theorem blend_zero (t : I) : blend t (0 : X) 0=0 := by simp [blend]
omit [PartialOrder X] [StarOrderedRing X] in
theorem blend_one (t : I) : blend t (1 : X) 1=1 := by rw [blend,← add_smul,sub_add_cancel,one_smul]
omit [PartialOrder X] [StarOrderedRing X] in
theorem blend_mul_right (t : I) (x y z : X) : blend t x y*z=blend t (x*z) (y*z) := by
  rw [blend,blend,add_mul,smul_mul_assoc,smul_mul_assoc]
omit [PartialOrder X] [StarOrderedRing X] in
private theorem blend_mul_left (t : I) (x y z : X) : z*blend t x y=blend t (z*x) (z*y) := by
  rw [blend,blend,mul_add,mul_smul_comm,mul_smul_comm]
theorem blend_nonneg (t : I) {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ blend t x y :=
  add_nonneg (smul_nonneg (sub_nonneg.mpr t.property.2) hx) (smul_nonneg t.property.1 hy)
omit [PartialOrder X] [StarOrderedRing X] in
theorem blend_add (t : I) (a b x y : X) :
    blend t a b+blend t x y=blend t (a+x) (b+y) := by
  simp only [blend,smul_add]
  abel
omit [PartialOrder X] [StarOrderedRing X] in
theorem blend_commute (t : I) {x y z : X} (hx : Commute x z) (hy : Commute y z) :
    Commute (blend t x y) z := by
  show blend t x y*z=z*blend t x y
  rw [blend_mul_right,blend_mul_left,hx.eq,hy.eq]
omit [PartialOrder X] [StarOrderedRing X] in
private theorem blend_start (x y : X) : blend (0 : I) x y=x := by
  change (1-(0 : ℝ)) • x+(0 : ℝ) • y=x
  simp only [sub_zero,one_smul,zero_smul,add_zero]
omit [PartialOrder X] [StarOrderedRing X] in
private theorem blend_finish (x y : X) : blend (1 : I) x y=y := by
  change (1-(1 : ℝ)) • x+(1 : ℝ) • y=y
  simp only [sub_self,zero_smul,one_smul,zero_add]
omit [PartialOrder X] [StarOrderedRing X] in
private theorem continuous_blend (x y : X) : Continuous (fun t : I => blend t x y) :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

variable {D R : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

omit [PartialOrder D] [StarOrderedRing D] [PartialOrder R] [StarOrderedRing R] in
theorem map_blend (f : D →⋆ₐ[ℂ] R) (t : I) (x y : D) : f (blend t x y)=blend t (f x) (f y) := by
  let f₀ := f.toAlgHom.toLinearMap.restrictScalars ℝ
  change f₀ ((1-t.val) • x+t.val • y)=(1-t.val) • f₀ x+t.val • f₀ y
  rw [map_add,map_smul,map_smul]

variable {G A : Type*} {s : G → D →⋆ₐ[ℂ] D} {q : D →⋆ₐ[ℂ] R} {Γ P Q : D} {π : A → D} {K : Set D}
    (u v : GradedCalkinProductPartition (fun g x => s g x) q Γ P Q π K)

def interpolate (t : I) : GradedCalkinProductPartition (fun g x => s g x) q Γ P Q π K where
  m := blend t u.m v.m
  n := blend t u.n v.n
  m_nonneg := blend_nonneg t u.m_nonneg v.m_nonneg
  n_nonneg := blend_nonneg t u.n_nonneg v.n_nonneg
  sum_eq_one := by rw [blend_add,u.sum_eq_one,v.sum_eq_one,blend_one]
  m_grade := blend_commute t u.m_grade v.m_grade
  n_grade := blend_commute t u.n_grade v.n_grade
  m_first := by rw [map_blend]; exact blend_commute t u.m_first v.m_first
  n_first := by rw [map_blend]; exact blend_commute t u.n_first v.n_first
  m_second := by rw [map_blend]; exact blend_commute t u.m_second v.m_second
  n_second := by rw [map_blend]; exact blend_commute t u.n_second v.n_second
  m_left a := by rw [map_blend]; exact blend_commute t (u.m_left a) (v.m_left a)
  n_left a := by rw [map_blend]; exact blend_commute t (u.n_left a) (v.n_left a)
  first_commutator a := by rw [map_blend,blend_mul_right,u.first_commutator,v.first_commutator,blend_zero]
  second_commutator a := by rw [map_blend,blend_mul_right,u.second_commutator,v.second_commutator,blend_zero]
  first_square a := by rw [map_blend,blend_mul_right,u.first_square,v.first_square,blend_zero]
  second_square a := by rw [map_blend,blend_mul_right,u.second_square,v.second_square,blend_zero]
  mixed_anticommutator := by rw [map_blend,blend_mul_right,u.mixed_anticommutator,v.mixed_anticommutator,blend_zero]
  m_equivariant g := by
    simp only [map_blend,u.m_equivariant g,v.m_equivariant g]
  n_equivariant g := by
    simp only [map_blend,u.n_equivariant g,v.n_equivariant g]
  first_equivariance g a := by rw [map_blend,blend_mul_right,u.first_equivariance,v.first_equivariance,blend_zero]
  second_equivariance g a := by rw [map_blend,blend_mul_right,u.second_equivariance,v.second_equivariance,blend_zero]
  m_amplifiedCompact x hx := by rw [map_blend,blend_mul_right,u.m_amplifiedCompact x hx,v.m_amplifiedCompact x hx,blend_zero]

omit [PartialOrder R] [StarOrderedRing R] in
@[simp] theorem interpolate_start : u.interpolate v 0=u := by
  cases u
  cases v
  simp only [interpolate,blend_start]

omit [PartialOrder R] [StarOrderedRing R] in
@[simp] theorem interpolate_finish : u.interpolate v 1=v := by
  cases u
  cases v
  simp only [interpolate,blend_finish]

omit [PartialOrder R] [StarOrderedRing R] in
theorem continuous_interpolationOperator : Continuous (fun t : I => (u.interpolate v t).operator) := by
  have huₘ : u.m ≤ 1 := by rw [← u.sum_eq_one]; exact le_add_of_nonneg_right u.n_nonneg
  have huₙ : u.n ≤ 1 := by rw [← u.sum_eq_one]; exact le_add_of_nonneg_left u.m_nonneg
  have hvₘ : v.m ≤ 1 := by rw [← v.sum_eq_one]; exact le_add_of_nonneg_right v.n_nonneg
  have hvₙ : v.n ≤ 1 := by rw [← v.sum_eq_one]; exact le_add_of_nonneg_left v.m_nonneg
  have blend_le (t : I) {a b : D} (ha : a ≤ 1) (hb : b ≤ 1) : blend t a b ≤ 1 := by
    have h := add_le_add (smul_le_smul_of_nonneg_left ha (sub_nonneg.mpr t.property.2))
      (smul_le_smul_of_nonneg_left hb t.property.1)
    change blend t a b ≤ blend t 1 1 at h
    rwa [blend_one] at h
  have hM : Continuous fun t : I => CFC.sqrt ((u.interpolate v t).m) :=
    continuous_sqrt_of_positive_contractions (fun t => blend t u.m v.m) (continuous_blend u.m v.m)
      (fun t => ⟨(u.interpolate v t).m_nonneg,blend_le t huₘ hvₘ⟩)
  have hN : Continuous fun t : I => CFC.sqrt ((u.interpolate v t).n) :=
    continuous_sqrt_of_positive_contractions (fun t => blend t u.n v.n) (continuous_blend u.n v.n)
      (fun t => ⟨(u.interpolate v t).n_nonneg,blend_le t huₙ hvₙ⟩)
  have hR : Continuous fun t : I => (u.interpolate v t).rawOperator :=
    (hM.mul continuous_const).add (hN.mul continuous_const)
  exact (hR.add (continuous_star.comp hR)).const_smul ((1/2 : ℝ) : ℂ)

end Bost.Analytic.GradedCalkinProductPartition
