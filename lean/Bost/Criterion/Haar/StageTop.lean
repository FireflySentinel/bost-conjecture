module

public import Bost.Criterion.Haar.StageSource
public import Bost.Criterion.Haar.StageComposition
public import Bost.Criterion.Haar.Top
public import Bost.LocallyCompact.KasparovPushHomotopy

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
   {X Y Z : Obj.{u} 𝕜 G}

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
  {V W : CocompactSubspace G S}

variable (S) in
abbrev total (A : GAlgebra.{u} 𝕜 G) := Quot (KtopRel.{u,v,u} 𝕜 S A)

def pointClass (V : CocompactSubspace G S)
    (a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A) : total S A :=
  Quot.mk _ ⟨V,Quotient.mk _ a⟩

namespace Arrow

variable (f : Arrow Y A)

local instance cstarObj (B : Obj.{u} 𝕜 G) : Fact (IsCStar 𝕜 B.alg.carrier) :=
  ⟨B.admissible.2.1⟩

attribute [local instance] Top.group

def cycle (x : X.Cycle Y) : GAlgebra.Cycle.{u,v,u} X.alg A :=
  CoefficientIdeal.continuousPush f.hom f.eqv x

def proof (x : X.Cycle Y) : Push x f (f.cycle x) :=
  CoefficientIdeal.witness f.hom f.eqv x.toKasparovCycle

variable (X) in
def sendClass : (X ⟶ Y) → GAlgebra.KK.{u,v,u} X.alg A :=
  Quotient.lift (fun x : X.Cycle Y => Quotient.mk _ (f.cycle x))
    (fun x y h => CoefficientIdeal.congr f.hom f.eqv (f.proof x) (f.proof y) (Quotient.sound h))

theorem sendClass_push {x : X.Cycle Y} {a : GAlgebra.Cycle.{u,v,u} X.alg A} (w : Push x f a) :
    f.sendClass X (cls x) = Quotient.mk _ a :=
  CoefficientIdeal.congr f.hom f.eqv (f.proof x) w rfl

variable (S) in
def top : Top.space S Y → total S A :=
  Quot.lift (fun p => Quot.mk _ ⟨p.1,f.sendClass (spaceObj 𝕜 p.1) p.2⟩) (by
    intro p q h
    obtain ⟨hp,x,hx,hq⟩ := h
    refine Quot.sound ⟨hp,f.cycle (X := spaceObj 𝕜 p.1) x,?_,?_⟩
    · rw [hx]
      rfl
    · rw [hq]
      exact f.sendClass_push ((f.proof (X := spaceObj 𝕜 p.1) x).restrict hp))

theorem top_push {x : (spaceObj 𝕜 V).Cycle Y}
    {a : GAlgebra.Cycle.{u,v,u} (functionAlgebra 𝕜 V) A} (w : Push x f a) :
    f.top S (Top.stage V Y (cls x)) = pointClass V a :=
  congrArg (fun p => Quot.mk (KtopRel.{u,v,u} 𝕜 S A) ⟨V,p⟩) (f.sendClass_push w)

theorem top_precomp (g : EquivHom Z Y) (x : Top.space S Z) :
    f.top S (Top.map S (ofHom g) x) = (f.precomp g).top S x := by
  refine Top.induction (P := fun y => f.top S (Top.map S (ofHom g) y) = (f.precomp g).top S y) ?_ x
  intro V a
  obtain ⟨z,rfl⟩ := cls_surjective a
  let y : (spaceObj 𝕜 V).Cycle Y := CoefficientIdeal.continuousPush g.toHom g.equivariant z
  let w : KasparovCycle.PushWitness z.toKasparovCycle g.toHom y.toKasparovCycle :=
    CoefficientIdeal.witness g.toHom g.equivariant z.toKasparovCycle
  rw [Top.map_stage, push_cls w]
  exact (f.top_push (f.proof y)).trans ((f.precomp g).top_push ((f.proof y).comp w)).symm

end Arrow

attribute [local instance] Top.group

theorem top_step {D E : SeparableCoefficientStage A.action} (h : D ≤ E) (x : Top.space S (obj D)) :
    (inclusion E).top S (Top.map S (ofHom (step h)) x) = (inclusion D).top S x := by
  rw [Arrow.top_precomp]
  rfl

theorem top_cover (x : total S A) :
    ∃ D : SeparableCoefficientStage A.action, ∃ y : Top.space S (obj D), (inclusion D).top S y = x := by
  induction x using Quot.inductionOn with
  | _ p =>
    obtain ⟨V,r⟩ := p
    obtain ⟨a,rfl⟩ := Quotient.exists_rep r
    obtain ⟨D,z,⟨w⟩⟩ := source (X := spaceObj 𝕜 V) a
    exact ⟨D,Top.stage V (obj D) (cls z),(inclusion D).top_push w⟩

end Stages
end Bost.Criterion.Haar
