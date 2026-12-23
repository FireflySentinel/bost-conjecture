module

public import Bost.KK.Descent.Push
public import Bost.KK.Unit.RotationClass

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} 𝕜 G} (c : X.Cycle Y) (e : X.Cycle Z) (g : EquivHom Y Z)


structure PushComparison where
  T : c.E.hilbert.V →L[𝕜] (Z.alg.carrier →L[𝕜] e.E.hilbert.V)
  inner x y b b' : e.E.hilbert.inner (T x b) (T y b') =
    star b * (g.toHom (c.E.hilbert.inner x y) * b')
  rep a x b : e.representation a (T x b) = T (c.representation a x) b
  grading x b : e.grading.val (T x b) = T (c.grading.val x) b
  act k x b : e.E.act k (T x b) = T (c.E.act k x) (Z.alg.action k b)
  operator x b : e.operator.val (T x b) = T (c.operator.val x) b
  rep_mem a y : e.representation a y ∈ closure
    (Submodule.span 𝕜 (Set.range fun p : c.E.hilbert.V × Z.alg.carrier => T p.1 p.2) :
      Set e.E.hilbert.V)

namespace PushComparison

variable {c e g} (P : PushComparison c e g) {d : X.Cycle Z}
  (w : KasparovCycle.PushWitness c.toKasparovCycle g.toHom d.toKasparovCycle)

local notation "M" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "U" => (fun p : c.E.hilbert.V × Z.alg.carrier => w.T (Prod.fst p) (Prod.snd p))
local notation "V" => (fun p : c.E.hilbert.V × Z.alg.carrier => P.T (Prod.fst p) (Prod.snd p))

theorem generators_inner (p q : c.E.hilbert.V × Z.alg.carrier) :
    (N).inner (V p) (V q) = (M).inner (U p) (U q) := by
  rw [P.inner,w.inner]

def inclusion : (M).V →L[𝕜] (N).V := Uniqueness.spanMap M N U V

theorem inclusion_T (x : c.E.hilbert.V) (b : Z.alg.carrier) :
    P.inclusion w (w.T x b) = P.T x b := by
  have h := Uniqueness.spanMap_apply M N U V w.dense (P.generators_inner w)
    (Finsupp.single (x,b) (1 : 𝕜))
  simpa only [Finsupp.linearCombination_single, one_smul, inclusion] using h

theorem inclusion_inner (x y : (M).V) :
    (N).inner (P.inclusion w x) (P.inclusion w y) = (M).inner x y := by
  have hc : Continuous fun z : (M).V × (M).V => (N).inner (P.inclusion w z.1) (P.inclusion w z.2) :=
    (N).continuous_pairing.comp (((P.inclusion w).continuous.comp continuous_fst).prodMk
      ((P.inclusion w).continuous.comp continuous_snd))
  refine (Uniqueness.denseRange_combination M U w.dense).induction_on₂
    (isClosed_eq hc (M).continuous_pairing) (fun a b => ?_) x y
  change (N).inner (P.inclusion w (Finsupp.linearCombination 𝕜 U a))
    (P.inclusion w (Finsupp.linearCombination 𝕜 U b)) = _
  rw [show P.inclusion w (Finsupp.linearCombination 𝕜 U a) = Finsupp.linearCombination 𝕜 V a from
      Uniqueness.spanMap_apply M N U V w.dense (P.generators_inner w) a,
    show P.inclusion w (Finsupp.linearCombination 𝕜 U b) = Finsupp.linearCombination 𝕜 V b from
      Uniqueness.spanMap_apply M N U V w.dense (P.generators_inner w) b]
  exact Uniqueness.combination_inner M N U V (P.generators_inner w) a b

def embedding : (M).V →ₗᵢ[𝕜] (N).V where
  toLinearMap := (P.inclusion w).toLinearMap
  norm_map' x := by
    change ‖P.inclusion w x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (N).inner_norm, ← (M).inner_norm, P.inclusion_inner]

theorem inclusion_injective : Function.Injective (P.inclusion w) := (P.embedding w).injective

theorem ext_T {S R : (M).V →L[𝕜] (N).V}
    (h : ∀ x b, S (w.T x b) = R (w.T x b)) : S = R := by
  ext x
  have hx := Amplify.mem_of_dense w.dense ((S-R).ker) (S-R).isClosed_ker
    (fun x b => by change (S-R) (w.T x b) = 0; rw [sub_apply,h,sub_self]) x
  exact sub_eq_zero.mp hx

theorem inclusion_rep (a : X.alg.carrier) (x : (M).V) :
    P.inclusion w (d.representation a x) = e.representation a (P.inclusion w x) := by
  have h : (P.inclusion w).comp (d.representation a) = (e.representation a).comp (P.inclusion w) :=
    ext_T w fun y b => by
      change P.inclusion w (d.representation a (w.T y b)) = e.representation a (P.inclusion w (w.T y b))
      rw [w.rep,P.inclusion_T,P.inclusion_T,P.rep]
  exact DFunLike.congr_fun h x

theorem inclusion_grading (x : (M).V) :
    P.inclusion w (d.grading.val x) = e.grading.val (P.inclusion w x) := by
  have h : (P.inclusion w).comp d.grading.val = e.grading.val.comp (P.inclusion w) :=
    ext_T w fun y b => by
      change P.inclusion w (d.grading.val (w.T y b)) = e.grading.val (P.inclusion w (w.T y b))
      rw [w.grading,P.inclusion_T,P.inclusion_T,P.grading]
  exact DFunLike.congr_fun h x

theorem inclusion_action (k : G) (x : (M).V) :
    P.inclusion w (d.E.act k x) = e.E.act k (P.inclusion w x) := by
  have h : (P.inclusion w).comp (d.E.act k).toLinearIsometry.toContinuousLinearMap =
      (e.E.act k).toLinearIsometry.toContinuousLinearMap.comp (P.inclusion w) :=
    ext_T w fun y b => by
      change P.inclusion w (d.E.act k (w.T y b)) = e.E.act k (P.inclusion w (w.T y b))
      rw [w.act,P.inclusion_T,P.inclusion_T,P.act]
  exact DFunLike.congr_fun h x

theorem inclusion_operator (x : (M).V) :
    P.inclusion w (d.operator.val x) = e.operator.val (P.inclusion w x) := by
  have h : (P.inclusion w).comp d.operator.val = e.operator.val.comp (P.inclusion w) :=
    ext_T w fun y b => by
      change P.inclusion w (d.operator.val (w.T y b)) = e.operator.val (P.inclusion w (w.T y b))
      rw [w.operator,P.inclusion_T,P.inclusion_T,P.operator]
  exact DFunLike.congr_fun h x

theorem rep_mem_range (a : X.alg.carrier) (y : (N).V) :
    e.representation a y ∈ (P.embedding w).toLinearMap.range := by
  apply closure_minimal _ (P.embedding w).isometry.isClosedEmbedding.isClosed_range (P.rep_mem a y)
  change Submodule.span 𝕜 (Set.range V) ≤ (P.embedding w).toLinearMap.range
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,b⟩,rfl⟩
  exact ⟨w.T x b, P.inclusion_T w x b⟩

def creation (a : X.alg.carrier) (y : (N).V) : (M).V :=
  (P.embedding w).equivRange.symm ⟨e.representation a y,P.rep_mem_range w a y⟩

theorem inclusion_creation (a : X.alg.carrier) (y : (N).V) :
    P.inclusion w (P.creation w a y) = e.representation a y :=
  congrArg Subtype.val ((P.embedding w).equivRange.apply_symm_apply
    ⟨e.representation a y,P.rep_mem_range w a y⟩)

def creationCLM : X.alg.carrier →L[𝕜] ((N).V →L[𝕜] (M).V) :=
  (LinearMap.mk₂ 𝕜 (P.creation w)
    (fun a a' y => P.inclusion_injective w (by
      rw [map_add,P.inclusion_creation,P.inclusion_creation,P.inclusion_creation,map_add,add_apply]))
    (fun r a y => P.inclusion_injective w (by
      rw [map_smul,P.inclusion_creation,P.inclusion_creation,map_smul,smul_apply]))
    (fun a y y' => P.inclusion_injective w (by
      rw [map_add,P.inclusion_creation,P.inclusion_creation,P.inclusion_creation,map_add]))
    (fun r a y => P.inclusion_injective w (by
      rw [map_smul,P.inclusion_creation,P.inclusion_creation,map_smul]))).mkContinuous₂ 1
    (fun a y => by
      change ‖P.creation w a y‖ ≤ 1 * ‖a‖ * ‖y‖
      rw [← (P.embedding w).norm_map (P.creation w a y)]
      change ‖P.inclusion w (P.creation w a y)‖ ≤ _
      rw [P.inclusion_creation,one_mul]
      exact (e.representation a).le_of_opNorm_le (e.representation_bound a) y)

theorem creation_dense (hc : Essential c) : Dense (Submodule.span 𝕜
    (Set.range fun p : X.alg.carrier × (N).V => P.creation w p.1 p.2) : Set (M).V) := by
  let S := (Submodule.span 𝕜
    (Set.range fun p : X.alg.carrier × (N).V => P.creation w p.1 p.2)).topologicalClosure
  have hgen (b : Z.alg.carrier) : Submodule.span 𝕜
      (Set.range fun p : X.alg.carrier × c.E.hilbert.V => c.representation p.1 p.2) ≤
      S.comap (w.T.flip b).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,x⟩,rfl⟩
    change w.T (c.representation a x) b ∈ S
    have h : w.T (c.representation a x) b = P.creation w a (P.inclusion w (w.T x b)) := by
      apply P.inclusion_injective w
      rw [← w.rep, P.inclusion_rep,P.inclusion_creation]
    rw [h]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a,_),rfl⟩)
  have ht (x : c.E.hilbert.V) (b : Z.alg.carrier) : w.T x b ∈ S :=
    closure_minimal (SetLike.coe_subset_coe.mpr (hgen b))
      ((Submodule.isClosed_topologicalClosure _).preimage (w.T.flip b).continuous) (hc x)
  have hs : Submodule.span 𝕜 (Set.range U) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨x,b⟩,rfl⟩; exact ht x b)
  have hS : Dense (S : Set (M).V) := w.dense.mono (SetLike.coe_subset_coe.mpr hs)
  rw [Submodule.topologicalClosure_coe] at hS
  exact dense_closure.mp hS

local instance pushComparisonCStar : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩

def rotation (hc : Essential c)
    (hcomm : ∀ a, e.operator.val * e.representation a = e.representation a * e.operator.val) :
    Unit.RotationData e d where
  creation := P.creationCLM w
  inner a b x y := by
    change (M).inner (P.creation w a x) (P.creation w b y) = _
    rw [← P.inclusion_inner,P.inclusion_creation,P.inclusion_creation,
      e.representation_star a, map_mul]
    rfl
  dense := P.creation_dense w hc
  rep a b x := by
    change d.representation a (P.creation w b x) = P.creation w (a*b) x
    apply P.inclusion_injective w
    rw [P.inclusion_rep,P.inclusion_creation,P.inclusion_creation,map_mul]
    rfl
  grading a x := by
    change d.grading.val (P.creation w a x) = P.creation w a (e.grading.val x)
    apply P.inclusion_injective w
    rw [P.inclusion_grading,P.inclusion_creation,P.inclusion_creation]
    exact DFunLike.congr_fun (e.representation_even a) x
  action k a x := by
    change d.E.act k (P.creation w a x) = P.creation w (X.alg.action k a) (e.E.act k x)
    apply P.inclusion_injective w
    rw [P.inclusion_action,P.inclusion_creation,P.inclusion_creation,← e.representation_equivariant,
      EquivariantHilbertModule.translateMap_apply, ← e.E.act_mul, inv_mul_cancel, e.E.act_one]
  connection a := by
    have h : (P.creationCLM w a).comp e.operator.val - d.operator.val.comp (P.creationCLM w a) = 0 := by
      ext x
      change P.creation w a (e.operator.val x) - d.operator.val (P.creation w a x) = 0
      apply sub_eq_zero.mpr
      apply P.inclusion_injective w
      rw [P.inclusion_creation,P.inclusion_operator,P.inclusion_creation]
      exact (DFunLike.congr_fun (hcomm a) x).symm
    rw [h]
    exact Submodule.zero_mem _

include w in
theorem pushed_sa (hc : star c.operator = c.operator) : star d.operator = d.operator := by
  apply Subtype.ext
  apply Amplify.ext_of_T w.dense
  intro x b
  have hsa := c.E.hilbert.isAdjoint_star c.operator
  rw [hc] at hsa
  rw [Amplify.adjoint_T w.inner w.dense (d.E.hilbert.isAdjoint_star d.operator) hsa w.operator,
    w.operator]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

include P w in
theorem class_eq (hc : Essential c) (hcs : star c.operator = c.operator)
    (hes : star e.operator = e.operator)
    (hcomm : ∀ a, e.operator.val * e.representation a = e.representation a * e.operator.val) :
    cls e = cls d :=
  (P.rotation w hc hcomm).sameClass
    (fun a => closure_mono (Submodule.span_mono (by
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨(x,star y),rfl⟩)) (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a))
    hes (pushed_sa w hcs)

end PushComparison

end Bost.KK
