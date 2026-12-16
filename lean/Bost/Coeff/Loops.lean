import Bost.Coeff.Sphere

/-! # Stable inverse maps on orbit loops -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


open ContinuousMap 
open scoped Topology.Homotopy
variable [TopologicalSpace T] [BottData 𝕜] {N : Type} [Fintype N] {j : ℤ}

namespace Transport
variable [DiscreteTopology T] (s : Transport G o)

def shrink (p : RLoop 𝕜 G o ι N) : Loops 𝕜 (Stab G o) Pt ι N :=
  post s.project s.cont_project s.project_base p

def spread (p : Loops 𝕜 (Stab G o) Pt ι N) : RLoop 𝕜 G o ι N :=
  post s.sectionAt s.cont_section s.section_origin p

def projectPi : RPi 𝕜 G o ι N → PiN 𝕜 (Stab G o) Pt ι N :=
  onPi N s.project s.cont_project s.project_base

def sectionPi : PiN 𝕜 (Stab G o) Pt ι N → RPi 𝕜 G o ι N :=
  onPi N s.sectionAt s.cont_section s.section_origin

omit [BottData 𝕜] [Fintype N] in
theorem projectPi_cls (p : RLoop 𝕜 G o ι N) :
    s.projectPi (cls p) = mark (s.shrink p) := rfl

omit [BottData 𝕜] [Fintype N] in
theorem sectionPi_mark (p : Loops 𝕜 (Stab G o) Pt ι N) :
    s.sectionPi (mark p) = cls (s.spread p) := rfl

omit [BottData 𝕜] [Fintype N] in
theorem shrink_spread (p : Loops 𝕜 (Stab G o) Pt ι N) :
    s.shrink (s.spread p) = p := GenLoop.ext _ _ fun x => s.project_section (p x)

omit [BottData 𝕜] [Fintype N] in
theorem projectPi_sectionPi (p : PiN 𝕜 (Stab G o) Pt ι N) :
    s.projectPi (s.sectionPi p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg mark (s.shrink_spread p)

omit [DiscreteTopology T] [BottData 𝕜] [TopologicalSpace T] in
theorem slide_start (x : Reduced 𝕜 G T ι) :
    s.slide 0 x = extendRR ι o x := by
  induction x using Quotient.inductionOn with
  | _ y => exact s.slide_zero y

omit [DiscreteTopology T] [BottData 𝕜] [TopologicalSpace T] in
theorem slide_finish (x : Reduced 𝕜 G T ι) :
    s.slide 1 x = extendLR ι o (s.sectionAt (s.project x)) := by
  induction x using Quotient.inductionOn with
  | _ y => exact s.slide_one y

omit [Fintype N] [BottData 𝕜] in
theorem spread_shrink_hom (p : RLoop 𝕜 G o ι N) :
    GenLoop.Homotopic (right ι p) (left ι (s.spread (s.shrink p))) := by
  have hp : Continuous (fun z : I × (N → I) => (z.1,p z.2)) :=
    continuous_fst.prodMk (p.val.continuous.comp continuous_snd)
  have hc := (s.cont_slide (ι:=ι) (𝕜:=𝕜)).comp hp
  refine post_hom (p:=right ι p) (q:=left ι (s.spread (s.shrink p)))
    (fun z => s.slide z.1 (p z.2)) hc ?_ ?_ ?_
  · intro x
    exact s.slide_start (p x)
  · intro x
    exact s.slide_finish (p x)
  · intro t x hx
    rw [show p x = baseR 𝕜 G o ι from p.property x hx]
    exact s.slide_reference t

omit [Fintype N] [BottData 𝕜] in
theorem spread_shrink (p : RLoop 𝕜 G o ι N) :
    cls (right ι p) = cls (left ι (s.spread (s.shrink p))) :=
  Quotient.sound (s.spread_shrink_hom p)

omit [Fintype N] [BottData 𝕜] in
theorem shrink_right (p : RLoop 𝕜 G o ι N) :
    s.shrink (right κ p) = join (s.shrink p) (GenLoop.const : Loops _ _ _ κ _) :=
  GenLoop.ext _ _ fun x => s.project_right (p x)

omit [Fintype N] [BottData 𝕜] in
theorem shrink_left (p : RLoop 𝕜 G o ι N) :
    s.shrink (left κ p) = join (GenLoop.const : Loops _ _ _ κ _) (s.shrink p) :=
  GenLoop.ext _ _ fun x => s.project_left (p x)

omit [Fintype N] [BottData 𝕜] in
theorem spread_right (p : Loops 𝕜 (Stab G o) Pt ι N) :
    s.spread (join p (GenLoop.const : Loops _ _ _ κ _)) = right κ (s.spread p) :=
  GenLoop.ext _ _ fun x => s.section_right (p x)

omit [Fintype N] [BottData 𝕜] in
theorem spread_left (p : Loops 𝕜 (Stab G o) Pt ι N) :
    s.spread (join (GenLoop.const : Loops _ _ _ κ _) p) = left κ (s.spread p) :=
  GenLoop.ext _ _ fun x => s.section_left (p x)

theorem pt_spin (p : Idems 𝕜 G Pt ι) (v : Euclid (B 𝕜)) : spin v p = structureMap p v :=
  pt_ext rfl

omit [Fintype N] in
theorem shrink_susp (p : RLoop 𝕜 G o ι N) :
    s.shrink (susp p) = suspend (s.shrink p) := by
  apply GenLoop.ext
  intro x
  exact (s.project_spin (p (fun i => x (.inl i))) (expand 1 (fun i => x (.inr i)))).trans
    (pt_spin _ _)

omit [Fintype N] in
theorem spread_susp (p : Loops 𝕜 (Stab G o) Pt ι N) :
    s.spread (suspend p) = susp (s.spread p) := by
  apply GenLoop.ext
  intro x
  exact (congrArg s.sectionAt
    (pt_spin (p (fun i => x (.inl i))) (expand 1 (fun i => x (.inr i)))).symm).trans
    (s.section_spin _ _)

end Transport
end Bost.Coeff
