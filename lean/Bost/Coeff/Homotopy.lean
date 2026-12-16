import Bost.Coeff.Stable
import Bost.Strict.Eval

/-! # The homotopy on the quotient space is continuous and fixes the reference point -/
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

variable [TopologicalSpace T] [DiscreteTopology T]
theorem cont_hom : Continuous fun z : I × Idems 𝕜 G T ι => s.hom z.1 z.2 := by
  have h : Continuous fun z : I × Idems 𝕜 G T ι => newLabels (o:=o) z.2.val.1 := by
    apply continuous_pi
    intro i
    change Continuous fun z : I × Idems 𝕜 G T ι =>
      Sum.elim z.2.val.1 (fun _ => o) (shuffle ι i)
    cases shuffle ι i
    · exact (continuous_apply _).comp continuous_snd.subtype_val.fst
    exact continuous_const
  have k : Continuous fun z : I × Idems 𝕜 G T ι => s.downY z.2 :=
    s.cont_project.comp (cont_reduce.comp continuous_snd)
  have hs : Continuous fun z : I × Idems 𝕜 G T ι =>
      (z.1:ℝ) • (1 : Mat 𝕜 (Stab G o) (Slots ι)) :=
    (continuous_subtype_val.comp continuous_fst).smul continuous_const
  have hm : Continuous fun z : I × Idems 𝕜 G T ι =>
      (Spec.move (s.downY z.2) z.1).val.2 :=
    (((cont_turn hs).mul (k.subtype_val.snd.matrix_fromBlocks continuous_const
      continuous_const continuous_const)).mul (cont_turn hs.neg)).matrix_submatrix (shuffle ι) (shuffle ι)
  exact (h.prodMk (s.cont_upM h hm)).subtype_mk _

theorem cont_slide : Continuous fun z : I × Reduced 𝕜 G T ι => s.slide z.1 z.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact cont_reduce.comp s.cont_hom

omit [DiscreteTopology T] [TopologicalSpace T] in
theorem slide_reference (t : I) :
    s.slide t (reduce (reference o ι : Idems 𝕜 G T ι)) = reduce (reference o (ι ⊕ ι)) := by
  apply base_eq _ rfl
  let y := reference o ι (𝕜:=𝕜) (G:=G)
  change (s.upY (newLabels (o:=o) y.val.1) (Spec.move (s.downY y) t)).val.2 = _
  have he : s.downY y = origin 𝕜 (Stab G o) Pt ι := s.project_base
  rw [he,move_base,s.up_origin]

omit [DiscreteTopology T] [TopologicalSpace T] in
theorem slide_zero (y : Idems 𝕜 G T ι) :
    s.slide 0 (reduce y) = reduce (block y (reference o ι)) :=
  congrArg reduce (s.hom_zero y)

omit [DiscreteTopology T] [TopologicalSpace T] in
theorem slide_one (y : Idems 𝕜 G T ι) :
    s.slide 1 (reduce y) = reduce (block (reference o ι) (s.upY (fun _ => o) (s.downY y))) :=
  reduce_eq.mpr (s.hom_one y)

end Transport
end Bost.Coeff
