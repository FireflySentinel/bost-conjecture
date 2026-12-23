module

public import Bost.Coeff.Point
public import Bost.Strict.Coefficients

@[expose] public section

noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace Transport
variable (s : Transport G o)

open Cyc

theorem up_add (x y : T) (a b : Ell1 (Stab G o) 𝕜) :
    s.up x y (a+b) = s.up x y a + s.up x y b := by
  simp only [up,_root_.map_add,shift_add]

theorem up_smul (x y : T) (z : 𝕜) (a : Ell1 (Stab G o) 𝕜) :
    s.up x y (z • a) = z • s.up x y a := by
  unfold up inc ofSubgroup
  rw [mapDomain_smul,shift_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem upM_add (l : ι → T) (a b : Mat 𝕜 (Stab G o) ι) :
    s.upM l (a+b) = s.upM l a + s.upM l b := by
  apply Matrix.ext; intro i j
  exact s.up_add _ _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem upM_blocks (l : ι → T) (a b c d : Mat 𝕜 (Stab G o) ι) :
    s.upM (Sum.elim l l) (fromBlocks a b c d) =
      fromBlocks (s.upM l a) (s.upM l b) (s.upM l c) (s.upM l d) := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rfl

theorem upM_double (l : ι → T) (a b : Mat 𝕜 (Stab G o) ι) :
    s.upM (Sum.elim l l) (double a b) = double (s.upM l a) (s.upM l b) := by
  simp only [double,upM_blocks,upM_add,upM_sub,upM_mul,upM_one]

variable [BottData 𝕜]
omit [Fintype ι] in
theorem upM_bott (l : ι → T) (a : Mat 𝕜 (Stab G o) ι) (v : BR 𝕜) :
    s.upM (fun x => l x.1) (bottMat a v) = bottMat (s.upM l a) v := by
  apply Matrix.ext
  intro i j
  change s.up (l i.1) (l j.1) (bottE 𝕜 v i.2 j.2 • a i.1 j.1 +
    bottE0 𝕜 i.2 j.2 • (1-a) i.1 j.1) = _
  rw [s.up_add,s.up_smul,s.up_smul]
  change _ + _ • (s.upM l (1-a)) i.1 j.1 = _
  rw [s.upM_sub,s.upM_one]
  rfl

theorem upM_tensor (l : Slots ι → T) (p : Idems 𝕜 (Stab G o) Pt ι) (v : Euclid (B 𝕜)) :
    s.upM (fun i => l (rootIdx i)) (tensor p v) = tensor (s.upY l p) v := by
  let k : Next 𝕜 ι → T := fun x => l x.1
  have he : (fun i : Slots (Next 𝕜 ι) => l (rootIdx i)) = Sum.elim k k := by
    funext i; cases i <;> rfl
  rw [he,tensor,tensor,conjugate_formula _ _ (bottMat_idem base_mul _),
    conjugate_formula _ _ (bottMat_idem base_mul _),s.upM_double]
  unfold k
  rw [s.upM_bott,s.upM_bott,s.upM_base]
  rfl

variable [TopologicalSpace T]
omit [TopologicalSpace T] in
theorem upY_spin (l : Slots ι → T) (p : Idems 𝕜 (Stab G o) Pt ι) (v : Euclid (B 𝕜)) :
    s.upY (fun i => l (rootIdx i)) (spin v p) = spin v (s.upY l p) :=
  Subtype.ext (Prod.ext rfl (s.upM_tensor l p v))

omit [TopologicalSpace T] in
theorem section_spin (p : Idems 𝕜 (Stab G o) Pt ι) (v : Euclid (B 𝕜)) :
    s.sectionAt (spin v p) = spinR v (s.sectionAt p) :=
  congrArg reduce (s.upY_spin (fun _ => o) p v)

omit [TopologicalSpace T] in
theorem project_spin (p : Reduced 𝕜 G T ι) (v : Euclid (B 𝕜)) :
    s.project (spinR v p) = spin v (s.project p) := by
  induction p using Quotient.inductionOn with
  | _ y =>
    change s.downY (spin v y) = spin v (s.downY y)
    have he := s.upY_spin y.val.1 (s.downY y) v
    rw [s.up_downY] at he
    rw [← he,s.down_upY]

end Transport
end Bost.Coeff
