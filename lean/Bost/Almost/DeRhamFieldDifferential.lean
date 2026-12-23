module

public import Bost.Almost.DeRhamDualField
public import Bost.Almost.FieldOperators
public import Bost.Almost.GraphOperators

@[expose] public section

noncomputable section
open Set Topology Filter MeasureTheory
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.Chart

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem testFormDerivative_square (x : testFormSubmodule (V := V)) :
    testFormDerivative (testFormDerivative x) = 0 :=
  Subtype.ext (GraphCutoff.d_d (fun k => (x.property k).1))

def leftCoreDerivative (y : C.testDualCore) : C.testDualCore :=
  ⟨(y.val.2,0),fun x => by
    change C.testFormPairing 0 x = C.testFormPairing y.val.2 (testFormDerivative x)
    have h := y.property (testFormDerivative x)
    change C.testFormPairing y.val.2 (testFormDerivative x) =
      C.testFormPairing y.val.1 (testFormDerivative (testFormDerivative x)) at h
    rw [testFormDerivative_square] at h
    simp only [map_zero,LinearMap.zero_apply] at h ⊢
    exact h.symm⟩

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

theorem deRhamLeftGraph_mem_d (y : C.wLp (-s) q × C.wLp (-s) q)
    (hy : y ∈ C.EdomDual (s := s) (p := p) (q := q)) :
    (y.2,0) ∈ C.EdomDual (s := s) (p := p) (q := q) := by
  intro x hx
  have h := hy (x.2,0) (C.mem_Edom_d hx)
  change C.formBilinear (s := s) (p := p) (q := q) y.2 x.2 =
    C.formBilinear (s := s) (p := p) (q := q) y.1 0 at h
  change C.formBilinear (s := s) (p := p) (q := q) 0 x.1 =
    C.formBilinear (s := s) (p := p) (q := q) y.2 x.2
  simp only [map_zero,_root_.zero_apply] at h ⊢
  exact h.symm

abbrev deRhamLeftGraphDifferential :=
  graphDifferential (C.EdomDual (s := s) (p := p) (q := q)) (C.deRhamLeftGraph_mem_d (s := s) (p := p) (q := q))

abbrev deRhamRightGraphDifferential := graphDifferential (C.Edom s p) (fun _ h => C.mem_Edom_d h)

theorem deRhamLeftGraphDifferential_core (y : C.testDualCore) :
    C.deRhamLeftGraphDifferential (s := s) (p := p) (q := q) (C.testDualGraphEmb y) =
      C.testDualGraphEmb (C.leftCoreDerivative y) :=
  Subtype.ext (Prod.ext rfl ((C.testFormAmbientEmb (-s) q).map_zero).symm)

theorem deRhamRightGraphDifferential_core (x : testFormSubmodule (V := V)) :
    C.deRhamRightGraphDifferential (s := s) (p := p) (C.testFormGraphEmb x) =
      C.testFormGraphEmb (testFormDerivative x) := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  change (0 : C.Amb) = C.ambOf (C.frmT (testFormDerivative (testFormDerivative x)).val)
  rw [testFormDerivative_square]
  change (0 : C.Amb) = C.ambOf (C.frmT 0)
  rw [C.frmT_zero,C.ambOf_zero]

section Field

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  (ρ σ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ) (hσ : Continuous σ)
  [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] [∀ z, Fact (1 ≤ ENNReal.ofReal (σ z).2.val)]
  [∀ z, (ENNReal.ofReal (ρ z).2.val).HolderConjugate (ENNReal.ofReal (σ z).2.val)]
  (hσρ : ∀ z, (σ z).1 = -(ρ z).1)

local notation "F" => (C.deRhamFieldPair ρ σ hρ hσ hσρ)

abbrev deRhamFiberDifferential (z : Z) : ((F).fiberPair z).Operator :=
  (C.deRhamLeftGraphDifferential (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val),
    C.deRhamRightGraphDifferential (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val))

theorem graphDifferential_norm_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (hD : ∀ x ∈ D, (x.2,0) ∈ D) : ‖graphDifferential D hD‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.val.2,(0 : X))‖ ≤ 1 * ‖x.val‖
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  exact norm_snd_le x.val

theorem deRhamRightGraphDifferential_norm {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ‖C.deRhamRightGraphDifferential (s := s) (p := p)‖ ≤ 1 :=
  graphDifferential_norm_le_one (C.Edom s p)
    (fun (x : C.wLp s p × C.wLp s p) (h : x ∈ C.Edom s p) => C.mem_Edom_d h)

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberDifferential_norm (z : Z) : ‖C.deRhamFiberDifferential ρ σ hρ hσ hσρ z‖ ≤ 1 := by
  exact max_le
    (graphDifferential_norm_le_one _ (C.deRhamLeftGraph_mem_d (s := (ρ z).1)
      (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)))
    (C.deRhamRightGraphDifferential_norm (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val))

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberDifferential_right_core (z : Z) (c : testFormSubmodule (V := V)) :
    (C.deRhamFiberDifferential ρ σ hρ hσ hσρ z).2 ((F).R.emb z c) =
      (F).R.emb z (testFormDerivative c) := by
  change C.deRhamRightGraphDifferential (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val)
    (C.testFormGraphEmb c) = C.testFormGraphEmb (testFormDerivative c)
  exact C.deRhamRightGraphDifferential_core c

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamFiberDifferential_left_core (z : Z) (c : C.testDualCore) :
    (C.deRhamFiberDifferential ρ σ hρ hσ hσρ z).1 ((F).L.emb z c) =
      (F).L.emb z (C.leftCoreDerivative c) := by
  change C.deRhamLeftGraphDifferential (s := (ρ z).1)
    (p := ENNReal.ofReal (ρ z).2.val) (q := ENNReal.ofReal (σ z).2.val)
    (C.testDualGraphEmb c) = C.testDualGraphEmb (C.leftCoreDerivative c)
  exact C.deRhamLeftGraphDifferential_core c

def deRhamFieldDifferential : (F).toBanachPair.Operator :=
  (F).operator (C.deRhamFiberDifferential ρ σ hρ hσ hσρ) 1 zero_le_one
    (C.deRhamFiberDifferential_norm ρ σ hρ hσ hσρ)
    (fun c _ ε hε => by
      refine ⟨C.leftCoreDerivative c,Eventually.of_forall fun z => ?_⟩
      rwa [C.deRhamFiberDifferential_left_core ρ σ hρ hσ hσρ z c,sub_self,norm_zero])
    (fun c _ ε hε => by
      refine ⟨testFormDerivative c,Eventually.of_forall fun z => ?_⟩
      rwa [C.deRhamFiberDifferential_right_core ρ σ hρ hσ hσρ z c,sub_self,norm_zero])

end Field

end Bost.Lafforgue.Chart
