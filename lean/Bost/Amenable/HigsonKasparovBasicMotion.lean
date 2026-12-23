module

public import Bost.Amenable.HigsonKasparovBasicFamily
public import Bost.Amenable.HigsonKasparovProposition58Main
public import Bost.Amenable.HigsonKasparovDiracData

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open ContinuousField FockSpace Bost.Analytic
open Deformation (Time zeroFilter)

theorem sectionsMove_basicFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] {G : Type*} [Group G] (h : CompactWeight H)
    (A : AffineData H G) (hA : h.Adapted A) : SectionsMove (basicFamily h) A := fun g i x =>
  Exists.elim (exists_move hA g i.val x) fun y hy =>
    ⟨⟨finiteAffineMove A g i.val,hA.move_subset g i.val i.property⟩,y,hy⟩

theorem motion_diracSections_basicFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type*} [Group G]
    (h : CompactWeight H) (A : AffineData H G) (hA : h.Adapted A) (g : G) (i : DomainStage h)
    (x : stageCore i.val) : ∃ (j : DomainStage h) (y : stageCore j.val),
      hilbertAlgebraAction A g (diracSections (basicFamily h) (basicFamily_compact h) i x).1=
        (diracSections (basicFamily h) (basicFamily_compact h) j y).1 ∧
      Tendsto (fun t => ‖fiberAction A t g
          ((diracSections (basicFamily h) (basicFamily_compact h) i x).2 t)-
        (diracSections (basicFamily h) (basicFamily_compact h) j y).2 t‖) zeroFilter (𝓝 0) :=
  diracSections_moves (basicFamily h) (basicFamily_compact h) A
    (sectionsMove_basicFamily h A hA) g i x

end Bost.Amenable.HigsonKasparov
