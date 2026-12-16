import Bost.Coeff.Transport

/-! # The coefficient algebra of an orbit at its base object -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}

abbrev Stab (G : Type*) [Group G] {T : Type*} [MulAction G T] (o : T) :=
  MulAction.stabilizer G o

abbrev inc (o : T) : Ell1 (Stab G o) 𝕜 →+* Ell1 G 𝕜 :=
  ofSubgroup 𝕜 (Stab G o)

def rest (o : T) : Ell1 G 𝕜 →+ Ell1 (Stab G o) 𝕜 where
  toFun := comap (Stab G o).subtype (Stab G o).subtype_injective
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl

theorem inc_ctrl (a : Ell1 (Stab G o) 𝕜) : Arrow o o (inc o a) := by
  intro g h
  symm
  change g ∈ Stab G o
  by_contra hg
  exact h ((mem_range_ofSubgroup_iff (Stab G o) _).mp ⟨a,rfl⟩ g hg)

theorem inc_rest {a : Ell1 G 𝕜} (ha : Arrow o o a) : inc o (rest o a) = a := by
  apply mapDomain_comap
  intro g hg
  by_contra hn
  exact hg ⟨⟨g, (ha g hn).symm⟩,rfl⟩

theorem rest_inc (a : Ell1 (Stab G o) 𝕜) : rest o (inc o a) = a :=
  comap_mapDomain _ _ _

theorem inc_inj (o : T) : Function.Injective (inc (G:=G) (𝕜:=𝕜) o) :=
  Function.LeftInverse.injective (rest_inc (G:=G) (𝕜:=𝕜) (o:=o))

theorem inc_norm (a : Ell1 (Stab G o) 𝕜) : ‖inc o a‖ = ‖a‖ := norm_mapDomain _ _ _

theorem cont_inc (o : T) : Continuous (inc (G:=G) (𝕜:=𝕜) o) :=
  continuous_mapDomain _ _

theorem cont_rest (o : T) : Continuous (rest (G:=G) (𝕜:=𝕜) o) :=
  (show LipschitzWith 1 (rest (G:=G) (𝕜:=𝕜) o) from LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
    exact norm_comap_le (Stab G o).subtype (Stab G o).subtype_injective (x-y)).continuous

namespace Transport
variable (s : Transport G o)

def up (x y : T) (a : Ell1 (Stab G o) 𝕜) := shift (s.r x) (s.r y) (inc o a)

def down (x y : T) (a : Ell1 G 𝕜) := rest o (shift (s.r x)⁻¹ (s.r y)⁻¹ a)

theorem up_ctrl (x y : T) (a : Ell1 (Stab G o) 𝕜) : Arrow x y (s.up x y a) := by
  simpa only [up,s.act] using (inc_ctrl a).shift (s.r x) (s.r y)

theorem down_up (x y : T) (a : Ell1 (Stab G o) 𝕜) : s.down x y (s.up x y a) = a := by
  rw [down,up,shift_shift,inv_mul_cancel,inv_mul_cancel,shift_unit,rest_inc]

theorem up_down {x y : T} {a : Ell1 G 𝕜} (ha : Arrow x y a) : s.up x y (s.down x y a) = a := by
  rw [up,down,inc_rest (s.toRoot ha),shift_shift,mul_inv_cancel,mul_inv_cancel,shift_unit]

theorem up_root (a : Ell1 (Stab G o) 𝕜) : s.up o o a = inc o a := by
  rw [up,s.root,shift_unit]

theorem up_injective (x y : T) : Function.Injective (s.up (𝕜:=𝕜) x y) :=
  Function.LeftInverse.injective (s.down_up x y)

theorem up_norm (x y : T) (a : Ell1 (Stab G o) 𝕜) : ‖s.up x y a‖ = ‖a‖ :=
  (shift_norm _ _ _).trans (inc_norm a)

theorem up_mul (x y z : T) (a b : Ell1 (Stab G o) 𝕜) :
    s.up x y a * s.up y z b = s.up x z (a*b) := by
  rw [up,up,up,shift_mul,map_mul]

theorem up_sum (x y : T) {ι : Type*} (I : Finset ι) (a : ι → Ell1 (Stab G o) 𝕜) :
    s.up x y (∑ i ∈ I, a i) = ∑ i ∈ I, s.up x y (a i) := by
  simp only [up,map_sum,shift_sum]

@[simp] theorem up_zero (x y : T) : s.up x y (0 : Ell1 (Stab G o) 𝕜) = 0 := by simp [up]

@[simp] theorem up_one (x : T) : s.up x x (1 : Ell1 (Stab G o) 𝕜) = 1 := by simp [up]

theorem up_sub (x y : T) (a b : Ell1 (Stab G o) 𝕜) :
    s.up x y (a-b) = s.up x y a - s.up x y b := by
  simp [up,shift,mul_sub,sub_mul]

@[simp] theorem down_zero (x y : T) : s.down x y (0 : Ell1 G 𝕜) = 0 := by simp [down]

@[simp] theorem down_one (x : T) : s.down x x (1 : Ell1 G 𝕜) = 1 := by
  simpa only [up_one] using s.down_up x x (1 : Ell1 (Stab G o) 𝕜)

theorem cont_up [TopologicalSpace T] [DiscreteTopology T]
    {X : Type*} [TopologicalSpace X] {x y : X → T} {a : X → Ell1 (Stab G o) 𝕜}
    (hx : Continuous x) (hy : Continuous y) (ha : Continuous a) :
    Continuous (fun z => s.up (x z) (y z) (a z)) :=
  ((show Continuous (fun x => (single (s.r x) 1 : Ell1 G 𝕜)) from
    continuous_of_discreteTopology).comp hx |>.mul ((cont_inc o).comp ha)).mul
    ((show Continuous (fun y => (single (s.r y)⁻¹ 1 : Ell1 G 𝕜)) from
      continuous_of_discreteTopology).comp hy)

theorem cont_down [TopologicalSpace T] [DiscreteTopology T]
    {X : Type*} [TopologicalSpace X] {x y : X → T} {a : X → Ell1 G 𝕜}
    (hx : Continuous x) (hy : Continuous y) (ha : Continuous a) :
    Continuous (fun z => s.down (x z) (y z) (a z)) :=
  (cont_rest o).comp (((show Continuous (fun x => (single (s.r x)⁻¹ 1 : Ell1 G 𝕜)) from
    continuous_of_discreteTopology).comp hx |>.mul ha).mul
    ((show Continuous (fun y => (single ((s.r y)⁻¹)⁻¹ 1 : Ell1 G 𝕜)) from
      continuous_of_discreteTopology).comp hy))

end Transport
end Bost.Coeff
