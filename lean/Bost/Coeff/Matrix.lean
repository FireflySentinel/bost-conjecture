import Bost.Coeff.Stabilizer
import Bost.Spec.Loop

/-! # The matrix algebra on a labelled finite free object -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace Transport
variable (s : Transport G o)

def upM (l : ι → T) (a : Mat 𝕜 (Stab G o) ι) : Mat 𝕜 G ι :=
  Matrix.of fun i j => s.up (l i) (l j) (a i j)
def downM (l : ι → T) (a : Mat 𝕜 G ι) : Mat 𝕜 (Stab G o) ι :=
  Matrix.of fun i j => s.down (l i) (l j) (a i j)

omit [Fintype ι] [DecidableEq ι] in
theorem ctrl (l : ι → T) (a : Mat 𝕜 (Stab G o) ι) : Ctrl l (s.upM l a) :=
  fun i j => s.up_ctrl (l i) (l j) (a i j)

omit [DecidableEq ι] in
theorem upM_mul (l : ι → T) (a b : Mat 𝕜 (Stab G o) ι) :
    s.upM l (a*b) = s.upM l a * s.upM l b := by
  apply Matrix.ext; intro i j
  simp only [upM,of_apply,Matrix.mul_apply,s.up_sum,s.up_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem upM_sub (l : ι → T) (a b : Mat 𝕜 (Stab G o) ι) :
    s.upM l (a-b) = s.upM l a - s.upM l b := by
  apply Matrix.ext; intro i j
  simp only [upM,of_apply,Matrix.sub_apply,s.up_sub]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem upM_zero (l : ι → T) : s.upM l (0 : Mat 𝕜 (Stab G o) ι) = 0 := by
  apply Matrix.ext; intro i j
  simp only [upM,of_apply,Matrix.zero_apply,up_zero]

omit [Fintype ι] in
@[simp] theorem upM_one (l : ι → T) : s.upM l (1 : Mat 𝕜 (Stab G o) ι) = 1 := by
  apply Matrix.ext; intro i j
  by_cases h : i = j <;> simp [h,upM,Matrix.one_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem down_upM (l : ι → T) (a : Mat 𝕜 (Stab G o) ι) : s.downM l (s.upM l a) = a := by
  apply Matrix.ext; intro i j
  exact s.down_up _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem up_downM {l : ι → T} {a : Mat 𝕜 G ι} (ha : Ctrl l a) : s.upM l (s.downM l a) = a := by
  apply Matrix.ext; intro i j
  exact s.up_down (x:=l i) (y:=l j) (a:=a i j) (ha i j)

omit [Fintype ι] [DecidableEq ι] in
theorem upM_inj (l : ι → T) : Function.Injective (s.upM (𝕜:=𝕜) l) :=
  Function.LeftInverse.injective (s.down_upM l)

omit [DecidableEq ι] in
theorem downM_mul {l : ι → T} {a b : Mat 𝕜 G ι} (ha : Ctrl l a) (hb : Ctrl l b) :
    s.downM l (a*b) = s.downM l a * s.downM l b := by
  apply s.upM_inj l
  rw [s.up_downM (ha.mul hb),s.upM_mul,s.up_downM ha,s.up_downM hb]

omit [DecidableEq ι] in
theorem downM_idem {l : ι → T} {a : Mat 𝕜 G ι} (hc : Ctrl l a) (ha : a*a = a) :
    s.downM l a * s.downM l a = s.downM l a := by rw [← s.downM_mul hc hc,ha]

omit [Fintype ι] in
theorem upM_base (l : ι ⊕ ι → T) :
    s.upM l (base ι (Ell1 (Stab G o) 𝕜)) = base ι _ := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [upM,base,Matrix.one_apply]
  split_ifs with h <;> simp [*]

omit [Fintype ι] in
theorem downM_base (l : ι ⊕ ι → T) :
    s.downM l (base ι (Ell1 G 𝕜)) = base ι _ := by
  rw [← s.upM_base l,s.down_upM]

theorem upM_root (a : Mat 𝕜 (Stab G o) ι) :
    s.upM (fun _ => o) a = (inc o).mapMatrix a := by
  apply Matrix.ext; intro i j
  exact s.up_root _

variable [TopologicalSpace T] [DiscreteTopology T] {Z : Type*} [TopologicalSpace Z]
omit [Fintype ι] [DecidableEq ι] in
theorem cont_upM {l : Z → ι → T} {a : Z → Mat 𝕜 (Stab G o) ι}
    (hl : Continuous l) (ha : Continuous a) : Continuous (fun z => s.upM (l z) (a z)) :=
  continuous_matrix fun i j =>
    s.cont_up ((continuous_apply i).comp hl) ((continuous_apply j).comp hl) (ha.matrix_elem i j)

omit [Fintype ι] [DecidableEq ι] in
theorem cont_downM {l : Z → ι → T} {a : Z → Mat 𝕜 G ι}
    (hl : Continuous l) (ha : Continuous a) : Continuous (fun z => s.downM (l z) (a z)) :=
  continuous_matrix fun i j =>
    s.cont_down ((continuous_apply i).comp hl) ((continuous_apply j).comp hl) (ha.matrix_elem i j)

end Transport
end Bost.Coeff
