module

public import Bost.Criterion.Gamma.SupportIdeal
public import Bost.Criterion.Haar.StageObject
public import Bost.Analytic.CutoffProjection

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {D : Obj.{u} ℂ G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

def supportCoefficientTransition {A : GAlgebra.{u} ℂ G} [A.action.StronglyContinuous] [A.action.PreservesStar]
    [Fact (IsCStar ℂ A.carrier)] (B C : SeparableCoefficientStage A.action) (h : B.algebra ≤ C.algebra) :
    EquivHom (Stages.obj B) (Stages.obj C) where
  toHom :=
    { toFun := fun x => ⟨x.val, h x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant _ _ := rfl

namespace CentralAction

variable (β : CentralAction D Y)

local instance supportStageCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩

variable [ContinuousSMul G Y]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem action_mem_localSupport (U : SubMulAction G Y) (g : G) :
    MapsTo (D.alg.action g) (β.localSupport U) (β.localSupport U) := by
  intro a ha
  change a ∈ Submodule.span ℂ (β.supportSet U) at ha
  change D.alg.action g a ∈ Submodule.span ℂ (β.supportSet U)
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, d, rfl⟩ := hx
    let f' : C₀(Y,ℂ) := zeroAtInftyAction (𝕜 := ℂ) g f
    refine Submodule.subset_span ⟨f', fun y hy => hf _ fun h => hy ?_, _,
      β.equivariant g f f' (fun _ => rfl) d⟩
    simpa using U.smul_mem' g h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [D.alg.action.smul_toMonoidHom]; exact Submodule.smul_mem _ c hx

def supportStage (U : SubMulAction G Y) : SeparableCoefficientStage D.alg.action where
  algebra := (β.localSupport U).topologicalClosure
  closed := isClosed_closure
  separable := IsSeparable.of_separableSpace _
  invariant g := (β.action_mem_localSupport U g).closure (D.alg.action.continuous g)

def supportObj (U : SubMulAction G Y) : Obj.{u} ℂ G :=
  Stages.obj (A := D.alg) (β.supportStage U)

def supportIncl (U : SubMulAction G Y) : EquivHom (β.supportObj U) D where
  toHom := Stages.incl (A := D.alg) (β.supportStage U)
  equivariant _ _ := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem supportStage_mono {U V : SubMulAction G Y} (h : U ≤ V) :
    (β.supportStage U).algebra ≤ (β.supportStage V).algebra := by
  have hs : Submodule.span ℂ (β.supportSet U) ≤ Submodule.span ℂ (β.supportSet V) := by
    refine Submodule.span_mono ?_
    rintro x ⟨f, hf, d, rfl⟩
    exact ⟨f, fun y hy => hf y fun hy' => hy (h hy'), d, rfl⟩
  have hl : β.localSupport U ≤ β.localSupport V := fun x hx => hs hx
  exact NonUnitalStarSubalgebra.topologicalClosure_minimal _
    (hl.trans (NonUnitalStarSubalgebra.le_topologicalClosure _))
    (NonUnitalStarSubalgebra.isClosed_topologicalClosure _)

def supportTransition {U V : SubMulAction G Y} (h : U ≤ V) : EquivHom (β.supportObj U) (β.supportObj V) :=
  supportCoefficientTransition (A := D.alg) (β.supportStage U) (β.supportStage V) (β.supportStage_mono h)

end CentralAction

end Bost.Criterion.Gamma
