import Bost.Coeff.Homotopy
import Bost.Coeff.Bott

/-! # Orbit coefficients and stabilization by a constant summand -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable [BottData 𝕜]

namespace Transport
variable (s : Transport G o)


variable [TopologicalSpace T]

omit [BottData 𝕜] [TopologicalSpace T] [DecidableEq ι] [DecidableEq κ] in
theorem downY_block (p : Idems 𝕜 G T ι) (q : Idems 𝕜 G T κ) :
    s.downY (block p q) = block (s.downY p) (s.downY q) := by
  apply pt_ext
  apply Matrix.ext; intro i j
  change s.down (Sum.elim p.val.1 q.val.1 (interleave ι κ i))
    (Sum.elim p.val.1 q.val.1 (interleave ι κ j))
    (fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ i) (interleave ι κ j)) =
    fromBlocks (s.downY p).val.2 0 0 (s.downY q).val.2 (interleave ι κ i) (interleave ι κ j)
  cases interleave ι κ i <;> cases interleave ι κ j
  · rfl
  · exact s.down_zero _ _
  · exact s.down_zero _ _
  · rfl

omit [BottData 𝕜] [TopologicalSpace T] [DecidableEq ι] [DecidableEq κ] in
theorem upY_block (p : Idems 𝕜 (Stab G o) Pt ι) (q : Idems 𝕜 (Stab G o) Pt κ) :
    s.upY (fun _ => o) (block p q) = block (s.upY (fun _ => o) p) (s.upY (fun _ => o) q) := by
  apply Subtype.ext; apply Prod.ext
  · funext i
    change o = Sum.elim (fun _ => o) (fun _ => o) (interleave ι κ i)
    cases interleave ι κ i <;> rfl
  apply Matrix.ext; intro i j
  change s.up o o (fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ i) (interleave ι κ j)) =
    fromBlocks (s.upY (fun _ => o) p).val.2 0 0 (s.upY (fun _ => o) q).val.2
      (interleave ι κ i) (interleave ι κ j)
  cases interleave ι κ i <;> cases interleave ι κ j
  · rfl
  · exact s.up_zero _ _
  · exact s.up_zero _ _
  · rfl

omit [BottData 𝕜] [TopologicalSpace T] in
theorem upY_origin :
    s.upY (fun _ => o) (origin 𝕜 (Stab G o) Pt ι) = idle 𝕜 G ι o :=
  Subtype.ext (Prod.ext rfl (s.up_origin _))

omit [BottData 𝕜] [TopologicalSpace T] in
theorem downY_idle : s.downY (idle 𝕜 G ι o) = origin 𝕜 (Stab G o) Pt ι :=
  s.project_base

omit [BottData 𝕜] [TopologicalSpace T] in
theorem project_right (y : Reduced 𝕜 G T ι) :
    s.project (extendRR κ o y) = block (s.project y) (origin _ _ _ _) := by
  induction y using Quotient.inductionOn with
  | _ p =>
    change s.downY (block p (idle 𝕜 G κ o)) = block (s.downY p) _
    rw [s.downY_block,s.downY_idle]

omit [BottData 𝕜] [TopologicalSpace T] in
theorem project_left (y : Reduced 𝕜 G T ι) :
    s.project (extendLR κ o y) = block (origin _ _ _ _) (s.project y) := by
  induction y using Quotient.inductionOn with
  | _ p =>
    change s.downY (block (idle 𝕜 G κ o) p) = block _ (s.downY p)
    rw [s.downY_block,s.downY_idle]

omit [BottData 𝕜] [TopologicalSpace T] in
theorem section_right (p : Idems 𝕜 (Stab G o) Pt ι) :
    s.sectionAt (block p (origin _ _ _ κ)) = extendRR κ o (s.sectionAt p) := by
  unfold sectionAt
  rw [s.upY_block,s.upY_origin]
  rfl

omit [BottData 𝕜] [TopologicalSpace T] in
theorem section_left (p : Idems 𝕜 (Stab G o) Pt ι) :
    s.sectionAt (block (origin _ _ _ κ) p) = extendLR κ o (s.sectionAt p) := by
  unfold sectionAt
  rw [s.upY_block,s.upY_origin]
  rfl

end Transport

omit [BottData 𝕜] in
theorem point_section {O : Orbit G} {b : O.T} (s : Transport G b) (v : Weight O (EFin G))
    (p : Idems 𝕜 (Stab G b) Pt ι) :
    (point (Quot.mk _ ⟨O,v,s.sectionAt p⟩)).val.2 = (inc b).mapMatrix p.val.2 :=
  (point_mk ⟨O,v,s.sectionAt p⟩).trans (s.section_matrix p)

end Bost.Coeff
