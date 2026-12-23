module

public import Bost.Statement.AssemblyIso
public import Bost.Paper.AssemblyUnique

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Paper

open Statement Analytic Criterion.Haar.Stages

universe u v

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  {A : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous] {j : ℤ}

attribute [local instance] strongSusp factSusp

private def directSumCoordinates {B C : GAlgebra.{u} 𝕜 G} [Fact (IsCStar 𝕜 C.carrier)]
    (x y : GAlgebra.Cycle.{u,v,u} B C) : CycleDirectSum x y (KK.Group.sumCycleC x y) where
  coord := KK.Group.sumCoordL x.E.hilbert y.E.hilbert
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

omit [NeZero (BottData.c 𝕜)] [LocallyCompactSpace G] in
private theorem descent_transport (ν : Measure G) [IsMulLeftInvariant ν] (s t : SFinite ν)
    (h : ∃ F : @Descent.{u,v} 𝕜 _ _ _ G _ _ _ _ _ _ ν _ s,
      @IsDescent.{u,v} 𝕜 _ _ _ G _ _ _ _ _ _ ν _ s F) :
    ∃ F : @Descent.{u,v} 𝕜 _ _ _ G _ _ _ _ _ _ ν _ t,
      @IsDescent.{u,v} 𝕜 _ _ _ G _ _ _ _ _ _ ν _ t F := by
  have e : s = t := rfl
  subst e
  exact h

omit [T2Space X] in
private theorem assembly_transport (ν : Measure G) [IsMulLeftInvariant ν] (s t : SFinite ν)
    (h : letI := s; ∀ F : Descent.{u,v} 𝕜 ν, IsDescent ν F →
      ∃ m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed ν A) j,
        IsAssembly ν A j F m ∧ Function.Bijective m) :
    letI := t; ∀ F : Descent.{u,v} 𝕜 ν, IsDescent ν F →
      ∃ m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed ν A) j,
        IsAssembly ν A j F m ∧ Function.Bijective m := by
  have e : s = t := rfl
  subst e
  exact h

private theorem bijective_of_assembly [T2Space G]
    (h1 : ∃ F : Descent.{u,v} 𝕜 μ, IsDescent μ F)
    (h2 : ∀ F : Descent.{u,v} 𝕜 μ, IsDescent μ F →
      ∃ m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j,
        IsAssembly μ A j F m ∧ Function.Bijective m)
    [ProperSMul G X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] :
    Function.Bijective (allDegreesHom (A := A) (S := X) μ j) := by
  obtain ⟨F, hF⟩ := h1
  obtain ⟨m, hm, hbij⟩ := h2 F hF
  have hf : m = ⇑(allDegreesHom (A := A) (S := X) μ j) :=
    assembly_unique F m _ hm (isAssembly (A := A) (S := X) μ j F hF)
  exact hf ▸ hbij

private theorem isAdditiveIso_of_bijective {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (f : M →+ N) (h : Function.Bijective f) : IsAdditiveIso (⇑f) :=
  ⟨AddEquiv.ofBijective f h, rfl⟩

private theorem isAssemblyIsoAt_of_assembly [T2Space G]
    (h1 : ∃ F : Descent.{u,v} 𝕜 μ, IsDescent μ F)
    (h2 : ∀ F : Descent.{u,v} 𝕜 μ, IsDescent μ F →
      ∃ m : Ktop.{u,v,u} 𝕜 X A j → NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j,
        IsAssembly μ A j F m ∧ Function.Bijective m)
    [ProperSMul G X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] :
    letI := Ktop.addCommGroupOfCStar.{u,v,u} (X := X) A j
    IsAssemblyIsoAt 𝕜 (X := X) μ A j :=
  letI := Ktop.addCommGroupOfCStar.{u,v,u} (X := X) A j
  ⟨⇑(allDegreesHom (A := A) (S := X) μ j),
    isAdditiveIso_of_bijective (allDegreesHom (A := A) (S := X) μ j) (bijective_of_assembly h1 h2),
    fun F hF => isAssembly (A := A) (S := X) μ j F hF⟩

theorem assemblyIso_of_bost (hb : BostTheorem.{u,v} 𝕜) : AssemblyIso.{u,v} 𝕜 := by
  intro H _ _ _ _ _ _ _ _
  refine ⟨(hb H).1, ?_⟩
  intro ν _ S _ _ _ _ _ _ _ hS B _ hs hB l
  let : B.action.PreservesStar := hs
  let : Fact (IsCStar 𝕜 B.carrier) := ⟨hB⟩
  have h := (hb H).2 ν S hS B hs hB l
  let law := Ktop.addCommGroupOfCStar.{u,v,u} (X := S) B l
  have h1 := h.1
  refine And.intro (descent_transport ν _ _ h1) (Exists.intro law (And.intro ?_ ?_))
  · intro Y x y
    refine ⟨KK.Group.sumCycleC x y, ⟨directSumCoordinates x y⟩, ?_⟩
    exact (ktopQuotient_add_sameStage.{u,v,u} (Y := Y) (B.susp (degreeDim 𝕜 l))
      (Quotient.mk _ x) (Quotient.mk _ y)).symm
  · exact isAssemblyIsoAt_of_assembly (X := S) (A := B) (j := l) (descent_transport ν _ _ h1)
      (assembly_transport (X := S) (A := B) (j := l) ν _ _ h.2)

end Bost.Paper
