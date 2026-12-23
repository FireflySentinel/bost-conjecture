module

public import Bost.Statement.Assembly
public import Bost.TopSide.Cocompact
public import Bost.KK.Group.AddCommGroup
public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor
public import Mathlib.Algebra.Colimit.DirectLimit

@[expose] public section

noncomputable section


open scoped Classical

namespace Bost.Statement

open Analytic

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
    (C : GAlgebra.{u} 𝕜 G) [C.action.StronglyContinuous] [Fact (IsCStar 𝕜 C.carrier)]

abbrev KtopStage (Y : CocompactSubspace G X) :=
  GAlgebra.KK.{u,v,w} (functionAlgebra 𝕜 Y) C

local instance stageAddCommGroup (Y : CocompactSubspace G X) :
    AddCommGroup (KtopStage.{u,v,w} C Y) :=
  KK.Group.addCommGroupOf (functionAlgebra 𝕜 Y).action C.action Fact.out

def ktopRestrictClass {Y Z : CocompactSubspace G X} (h : Y ≤ Z) :
    KtopStage.{u,v,w} C Y → KtopStage.{u,v,w} C Z :=
  ContinuousKasparovHomotopyClasses.pullbackCoefficients (restrictHom h)
    (restrictHom_norm_le h) (restrictHom_equivariant h)


def ktopStageMap {Y Z : CocompactSubspace G X} (h : Y ≤ Z) :
    KtopStage.{u,v,w} C Y →+ KtopStage.{u,v,w} C Z :=
  AddMonoidHom.mk' (ktopRestrictClass C h) fun x y => by
    refine Quotient.inductionOn₂ x y ?_
    intro c d
    change Quotient.mk _ (restrictCycle h (KK.Group.sumCycleC c d)) =
      Quotient.mk _ (KK.Group.sumCycleC (restrictCycle h c) (restrictCycle h d))
    rfl

omit [T2Space X] in
theorem ktopStageMap_mk {Y Z : CocompactSubspace G X} (h : Y ≤ Z)
    (c : GAlgebra.Cycle.{u,v,w} (functionAlgebra 𝕜 Y) C) :
    ktopStageMap C h (Quotient.mk _ c) = Quotient.mk _ (restrictCycle h c) := rfl

omit [T2Space X] in
omit [C.action.StronglyContinuous] [Fact (IsCStar 𝕜 C.carrier)] in
theorem restrictCycle_refl {Y : CocompactSubspace G X}
    (c : GAlgebra.Cycle.{u,v,w} (functionAlgebra 𝕜 Y) C) :
    restrictCycle (le_refl Y) c = c := by
  cases c
  rfl

omit [T2Space X] in
omit [C.action.StronglyContinuous] [Fact (IsCStar 𝕜 C.carrier)] in
theorem restrictCycle_trans {Y Z W : CocompactSubspace G X}
    (h : Y ≤ Z) (h' : Z ≤ W) (c : GAlgebra.Cycle.{u,v,w} (functionAlgebra 𝕜 Y) C) :
    restrictCycle h' (restrictCycle h c) = restrictCycle (h.trans h') c := by
  cases c
  rfl

local instance ktopDirectedSystem : DirectedSystem (KtopStage.{u,v,w} C (X := X))
    (fun _ _ h => ktopStageMap C h) where
  map_self := by
    intro Y x
    induction x using Quotient.inductionOn with
    | _ c => rw [ktopStageMap_mk, restrictCycle_refl]
  map_map := by
    intro Z W Y h h' x
    induction x using Quotient.inductionOn with
    | _ c => rw [ktopStageMap_mk, ktopStageMap_mk, ktopStageMap_mk, restrictCycle_trans]

local instance : Nonempty (CocompactSubspace G X) :=
  ⟨⟨∅, fun _ _ h => h.elim, isClosed_empty, ⟨∅, isCompact_empty, Set.empty_subset _⟩⟩⟩

abbrev KtopStageLimit := DirectLimit (KtopStage.{u,v,w} C (X := X)) (fun _ _ h => ktopStageMap C h)

def ktopQuotientToLimit : Quot (KtopRel.{u,v,w} 𝕜 X C) → KtopStageLimit.{u,v,w} C (X := X) :=
  Quot.lift (fun x => Quotient.mk _ x) (by
    intro p q h
    rcases h with ⟨i, c, hc, hc'⟩
    apply Quotient.sound
    refine ⟨q.1, i, le_rfl, ?_⟩
    change ktopStageMap C i p.2 = ktopStageMap C (le_refl q.1) q.2
    rw [hc, hc', ktopStageMap_mk, ktopStageMap_mk, restrictCycle_refl])

omit [T2Space X] in
theorem ktopQuotient_step {Y Z : CocompactSubspace G X} (h : Y ≤ Z) (c : KtopStage.{u,v,w} C Y) :
    (Quot.mk (KtopRel.{u,v,w} 𝕜 X C) ⟨Y, c⟩) =
      Quot.mk _ ⟨Z, ktopStageMap C h c⟩ := by
  induction c using Quotient.inductionOn with
  | _ c =>
    apply Quot.sound
    exact ⟨h, c, rfl, ktopStageMap_mk C h c⟩

def ktopLimitToQuotient : KtopStageLimit.{u,v,w} C (X := X) → Quot (KtopRel.{u,v,w} 𝕜 X C) :=
  Quotient.lift (fun x => Quot.mk _ x) (by
    intro p q h
    obtain ⟨Y, h₁, h₂, he⟩ := h
    exact (ktopQuotient_step C h₁ p.2).trans
      ((congrArg (fun c => Quot.mk (KtopRel.{u,v,w} 𝕜 X C) ⟨Y,c⟩) he).trans
        (ktopQuotient_step C h₂ q.2).symm))

def ktopQuotientEquiv : Quot (KtopRel.{u,v,w} 𝕜 X C) ≃ KtopStageLimit.{u,v,w} C (X := X) where
  toFun := ktopQuotientToLimit C
  invFun := ktopLimitToQuotient C
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv x := Quotient.inductionOn x fun _ => rfl

omit [T2Space X] in
theorem ktopQuotient_eq_iff (p q : KtopPre.{u,v,w} 𝕜 X C) :
    Quot.mk (KtopRel.{u,v,w} 𝕜 X C) p = Quot.mk _ q ↔
      ∃ (E : CocompactSubspace G X) (hp : p.1 ≤ E) (hq : q.1 ≤ E),
        ktopStageMap C hp p.2 = ktopStageMap C hq q.2 := by
  constructor
  · intro h
    exact Quotient.exact (congrArg (ktopQuotientEquiv C) h)
  · intro h
    exact (ktopQuotientEquiv C).injective (Quotient.sound h)

@[instance_reducible] def ktopGroupOfCStar : AddCommGroup (Quot (KtopRel.{u,v,w} 𝕜 X C)) :=
  (ktopQuotientEquiv C).addCommGroup

omit [T2Space X] in
theorem ktopQuotient_add_sameStage {Y : CocompactSubspace G X} (a b : KtopStage.{u,v,w} C Y) :
    letI := ktopGroupOfCStar C (X := X)
    (Quot.mk (KtopRel.{u,v,w} 𝕜 X C) ⟨Y,a⟩) + Quot.mk _ ⟨Y,b⟩ =
      Quot.mk _ ⟨Y,a+b⟩ := by
  let := ktopGroupOfCStar.{u,v,w} C (X := X)
  apply (ktopQuotientEquiv C).injective
  have h := DirectLimit.add_def (f := fun _ _ h => ktopStageMap C h) Y a b
  change (ktopQuotientEquiv C) ((ktopQuotientEquiv C).symm
    (Quotient.mk _ ⟨Y, a⟩ + Quotient.mk _ ⟨Y, b⟩)) = Quotient.mk _ ⟨Y, a + b⟩
  exact ((ktopQuotientEquiv C).apply_symm_apply _).trans h

section Suspension

variable [BottData 𝕜] (A : GAlgebra.{u} 𝕜 G) (j : ℤ)
    [(A.susp (degreeDim 𝕜 j)).action.StronglyContinuous]
    [Fact (IsCStar 𝕜 (A.susp (degreeDim 𝕜 j)).carrier)]

@[instance_reducible] def Ktop.addCommGroupOfCStar : AddCommGroup (Ktop.{u,v,w} 𝕜 X A j) :=
  ktopGroupOfCStar (A.susp (degreeDim 𝕜 j))

end Suspension

end Bost.Statement
