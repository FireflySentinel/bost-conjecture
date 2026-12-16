import Bost.Coeff.Matrix
import Bost.Strict.Orbit

/-! # Maps between the reduced coefficient space and idempotents over a stabilizer -/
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

def downY (y : Idems 𝕜 G T ι) : Idems 𝕜 (Stab G o) Pt ι :=
  ⟨(fun _ => default,s.downM y.val.1 y.val.2),
    s.downM_idem y.property.2 y.property.1,fun _ _ _ _ => rfl⟩

def upY (l : Slots ι → T) (p : Idems 𝕜 (Stab G o) Pt ι) : Idems 𝕜 G T ι :=
  ⟨(l,s.upM l p.val.2),by rw [← s.upM_mul,p.property.1],s.ctrl l p.val.2⟩

omit [DecidableEq ι] in
theorem up_downY (y : Idems 𝕜 G T ι) : s.upY y.val.1 (s.downY y) = y :=
  Subtype.ext (Prod.ext rfl (s.up_downM y.property.2))

omit [DecidableEq ι] in
theorem down_upY (l : Slots ι → T) (p : Idems 𝕜 (Stab G o) Pt ι) :
    s.downY (s.upY l p) = p :=
  Subtype.ext (Prod.ext (Subsingleton.elim _ _) (s.down_upM l p.val.2))

omit [Fintype ι] in
theorem down_base (l : Slots ι → T) (i j : Slots ι) :
    s.down (l i) (l j) (base ι (Ell1 G 𝕜) i j) = base ι _ i j :=
  congrArg (fun A => A i j) (s.downM_base (𝕜:=𝕜) l)

omit [Fintype ι] in
theorem up_base (l : Slots ι → T) (i j : Slots ι) :
    s.up (l i) (l j) (base ι (Ell1 (Stab G o) 𝕜) i j) = base ι _ i j :=
  congrArg (fun A => A i j) (s.upM_base (𝕜:=𝕜) l)

theorem down_used (y : Idems 𝕜 G T ι) (i : Slots ι) :
    Used (s.downY y).val.2 i → Used y.val.2 i := by
  rintro ⟨j,h|h⟩
  · refine ⟨j,Or.inl (fun he => h ?_)⟩
    change s.down _ _ (y.val.2 i j) = _
    rw [he,s.down_base]
  · refine ⟨j,Or.inr (fun he => h ?_)⟩
    change s.down _ _ (y.val.2 j i) = _
    rw [he,s.down_base]

omit [Fintype ι] in
theorem down_congr (a : Mat 𝕜 G (Slots ι)) (l k : Slots ι → T)
    (h : ∀ i, Used a i → l i = k i) :
    s.downM l a = s.downM k a := by
  apply Matrix.ext; intro i j
  change s.down (l i) (l j) (a i j) = s.down (k i) (k j) (a i j)
  by_cases he : a i j = base ι _ i j
  · rw [he]
    exact (s.down_base l i j).trans (s.down_base k i j).symm
  rw [h i ⟨j,Or.inl he⟩,h j ⟨i,Or.inr he⟩]

omit [DecidableEq ι] in
theorem pt_ext {p q : Idems 𝕜 G Pt ι} (h : p.val.2 = q.val.2) : p = q :=
  Subtype.ext (Prod.ext (Subsingleton.elim _ _) h)

theorem down_respects {y z : Idems 𝕜 G T ι} (h : Equal y z) :
    s.downY y = s.downY z :=
  pt_ext ((s.down_congr y.val.2 y.val.1 z.val.1 h.2).trans
    (congrArg (s.downM z.val.1) h.1))

theorem up_respects {l k : Slots ι → T} {p : Idems 𝕜 (Stab G o) Pt ι}
    (h : ∀ i, Used p.val.2 i → l i = k i) : Equal (s.upY l p) (s.upY k p) := by
  constructor
  · apply Matrix.ext; intro i j
    change s.up (l i) (l j) (p.val.2 i j) = s.up (k i) (k j) (p.val.2 i j)
    by_cases he : p.val.2 i j = base ι _ i j
    · rw [he,s.up_base,s.up_base]
    rw [h i ⟨j,Or.inl he⟩,h j ⟨i,Or.inr he⟩]
  intro i hi
  apply h
  obtain ⟨j,hj|hj⟩ := hi
  · refine ⟨j,Or.inl (fun he => hj ?_)⟩
    change s.up _ _ (p.val.2 i j) = _
    rw [he,s.up_base]
  · refine ⟨j,Or.inr (fun he => hj ?_)⟩
    change s.up _ _ (p.val.2 j i) = _
    rw [he,s.up_base]

def project : Reduced 𝕜 G T ι → Idems 𝕜 (Stab G o) Pt ι :=
  Quotient.lift s.downY fun _ _ h => s.down_respects h

def sectionAt (p : Idems 𝕜 (Stab G o) Pt ι) : Reduced 𝕜 G T ι :=
  reduce (s.upY (fun _ => o) p)

theorem project_section (p : Idems 𝕜 (Stab G o) Pt ι) :
    s.project (s.sectionAt p) = p := s.down_upY _ _

theorem section_matrix (p : Idems 𝕜 (Stab G o) Pt ι) :
    matrix (s.sectionAt p) = (inc o).mapMatrix p.val.2 := s.upM_root _

variable [TopologicalSpace T] [DiscreteTopology T]
theorem cont_project : Continuous (s.project (𝕜:=𝕜) (ι:=ι)) := by
  apply continuous_quot_lift
  exact (continuous_const.prodMk (s.cont_downM continuous_subtype_val.fst
    continuous_subtype_val.snd)).subtype_mk _

theorem cont_section : Continuous (s.sectionAt (𝕜:=𝕜) (ι:=ι)) := by
  apply cont_reduce.comp
  exact (continuous_const.prodMk (s.cont_upM continuous_const continuous_subtype_val.snd)).subtype_mk _

end Transport
end Bost.Coeff
