module

public import Bost.KTheory.UncurryingAxes
public import Bost.KTheory.Suspension
public import Bost.LocallyCompact.HaarHomotopyFamily
public import Bost.LocallyCompact.HaarCoefficientComposition
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open MeasureTheory MeasureTheory.Measure Bost.LocallyCompact
open Bost.Analytic Bost.Spec Bost.TopK Bost.Statement GenLoop
open Bost.LocallyCompact.CellBoundary Bost.LocallyCompact.HaarCrossedProduct
open Bost.Period (changeAxes)

namespace Bost.KTheory


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]

section DegreeTransfer

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (j : ℤ)

local notation "dim" => degreeDim 𝕜 j
local notation "SuspA" => (C₀(cubeInterior (Fin dim), A))

def degreeEv {a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (BanachUnitization 𝕜 SuspA) ι (axis 𝕜 0 (a + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := SuspA)) p) :
    Cubes (BanachUnitization 𝕜 A) ι (axis 𝕜 j (a + 1)) :=
  changeAxes (uncurryingAxes 𝕜 j (a + 1)) (ev dim p hp)

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem degreeEv_susp {a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes (BanachUnitization 𝕜 SuspA) ι (axis 𝕜 0 (a + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := SuspA)) p) :
    degreeEv j (Cubes.susp (𝕜 := 𝕜) p) (normalized_susp _ hp) =
      Cubes.susp (degreeEv j p hp) := by
  unfold degreeEv
  exact ((congrArg (changeAxes (uncurryingAxes 𝕜 j _)) (ev_susp dim p hp)).trans
    (changeAxes_trans _ _ _)).trans
    ((congrArg (fun e => changeAxes e (Cubes.susp (𝕜 := 𝕜) (ev dim p hp)))
      (uncurryingAxes_succ 𝕜 j _)).trans (changeAxes_susp _ _))

def degreeEvTransfer :
    CubeTransfer (scalarQuotient 𝕜 («I» := SuspA)) (scalarQuotient 𝕜 («I» := A)) 0 j where
  sec := scalarSection 𝕜
  sec_spec := scalarQuotient_section 𝕜
  S a b := a = b
  start := 0
  succ := congrArg (· + 1)
  unique h h' := h.symm.trans h'
  exists_stage _ := ⟨_,rfl⟩
  T h := fun p hp => h ▸ degreeEv j p hp
  normalized h := fun p hp => by
    cases h
    exact normalized_changeAxes _ _ (ev_normalized dim p hp)
  place h := fun e p hp => by
    cases h
    apply homotopic_of_eq
    unfold degreeEv
    rw [ev_place dim e p hp]
    rfl
  susp h := fun p hp => by
    cases h
    exact homotopic_of_eq (degreeEv_susp j p hp)
  hom h := fun hp hp' H hc hn h0 h1 hb => by
    cases h
    exact Bost.Period.preservesHomotopy _ (ev_hom dim hp hp' H hc hn h0 h1 hb)

def degreeAsmTransfer :
    CubeTransfer (scalarQuotient 𝕜 («I» := A)) (scalarQuotient 𝕜 («I» := SuspA)) j 0 where
  sec := scalarSection 𝕜
  sec_spec := scalarQuotient_section 𝕜
  S a b := b = a
  start := 0
  succ := congrArg (· + 1)
  unique h h' := h.trans h'.symm
  exists_stage _ := ⟨_,rfl⟩
  T h := fun q hq => asm dim (changeAxes (shiftAxes dim ((axisSize_degreeDim 𝕜 j _).trans
    (congrArg (axisSize 𝕜 j) (congrArg (· + 1) h)))).symm q) (normalized_changeAxes _ _ hq)
  normalized h := fun q hq => asm_normalized dim _ _
  place h := fun e q hq => homotopic_of_eq (by
    refine asm_eq_of_ev dim _ (normalized_place _ e (asm_normalized dim _ _)) ?_
    rw [ev_place dim e _ (asm_normalized dim _ _), ev_asm]
    rfl)
  susp h := fun q hq => homotopic_of_eq (by
    refine asm_eq_of_ev dim _ (normalized_susp _ (asm_normalized dim _ _)) ?_
    refine (ev_susp dim _ (asm_normalized dim _ _)).trans ?_
    rw [ev_asm]
    exact (congrArg (fun e => changeAxes e (Cubes.susp (𝕜 := 𝕜) q))
      (shiftAxes_next_symm dim _ _)).symm)
  hom h := fun hq hq' H hc hn h0 h1 hb => by
    let e := shiftAxes dim ((axisSize_degreeDim 𝕜 j _).trans
      (congrArg (axisSize 𝕜 j) (congrArg (· + 1) h)))
    refine asm_hom dim _ _ (fun z => H (z.1, fun c => z.2 (e.symm c)))
      (hc.comp (continuous_fst.prodMk (continuous_pi fun c =>
        (continuous_apply _).comp continuous_snd))) (fun z => hn _) (fun x => h0 _)
      (fun x => h1 _) ?_
    rintro t x ⟨i, hi⟩
    exact hb t _ ⟨e i, by simpa using hi⟩

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem degreeEv_trans {a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : axis 𝕜 0 (a + 1))
    (p p' : Cubes (BanachUnitization 𝕜 SuspA) ι (axis 𝕜 0 (a + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := SuspA)) p)
    (hp' : IsNormalized (scalarQuotient 𝕜 («I» := SuspA)) p') :
    degreeEv j (transAt i p p') (normalized_transAt _ i hp hp') =
      transAt (uncurryingAxes 𝕜 j (a + 1) (Sum.inr i))
        (degreeEv j p hp) (degreeEv j p' hp') := by
  unfold degreeEv
  rw [ev_trans dim i p p' hp hp']
  exact Bost.Period.preservesTrans _ _ _ _


end DegreeTransfer

end Bost.KTheory
