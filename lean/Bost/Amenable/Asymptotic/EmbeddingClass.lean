module

public import Bost.Amenable.Asymptotic.ConstantPath
public import Bost.Amenable.HigsonKasparovRestriction
public import Bost.Criterion.Universal.ModuleCorner

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal Amenable.HigsonKasparov.ProperExtension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B : Obj.{u} ℂ G} (F E : HilbertObj B) (i : ModuleEmbedding F.module E.module)

local instance embeddingCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance embeddingOrder : PartialOrder B.path.alg.carrier := CStarAlgebra.spectralOrder _

local instance embeddingStarOrder : StarOrderedRing B.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def anchored : Submodule ℂ E.constantPath.module.hilbert.V where
  carrier := {f | i.map (i.adjoint ((show C(I, E.module.hilbert.V) from f) 0)) =
    (show C(I, E.module.hilbert.V) from f) 0}
  zero_mem' := by
    change i.map (i.adjoint 0) = 0
    rw [map_zero, map_zero]
  add_mem' {f g} hf hg := by
    change i.map (i.adjoint ((show C(I, E.module.hilbert.V) from f) 0 +
      (show C(I, E.module.hilbert.V) from g) 0)) =
      (show C(I, E.module.hilbert.V) from f) 0 + (show C(I, E.module.hilbert.V) from g) 0
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hf hg
  smul_mem' r f hf := by
    change i.map (i.adjoint (r • (show C(I, E.module.hilbert.V) from f) 0)) =
      r • (show C(I, E.module.hilbert.V) from f) 0
    rw [map_smul, map_smul]
    exact congrArg (r • ·) hf

theorem isClosed_anchored : IsClosed (anchored F E i : Set E.constantPath.module.hilbert.V) := by
  have h : Continuous fun f : C(I, E.module.hilbert.V) => f 0 := continuous_eval_const 0
  exact isClosed_eq (i.map.continuous.comp (i.adjoint.continuous.comp h)) h

theorem anchored_right (b : B.path.alg.carrier) (f : E.constantPath.module.hilbert.V)
    (hf : f ∈ anchored F E i) : E.constantPath.module.hilbert.right b f ∈ anchored F E i := by
  let y : E.module.hilbert.V := (show C(I, E.module.hilbert.V) from f) 0
  let c : B.alg.carrier := (show C(I, B.alg.carrier) from b) 0
  change i.map (i.adjoint (E.module.hilbert.right c y)) = E.module.hilbert.right c y
  have hy : i.map (i.adjoint y) = y := hf
  conv_lhs => rw [← hy]
  rw [← i.right, i.left_inverse, i.right, hy]

theorem anchored_act (g : G) (f : E.constantPath.module.hilbert.V)
    (hf : f ∈ anchored F E i) : E.constantPath.module.act g f ∈ anchored F E i := by
  let y : E.module.hilbert.V := (show C(I, E.module.hilbert.V) from f) 0
  change i.map (i.adjoint (E.module.act g y)) = E.module.act g y
  have hy : i.map (i.adjoint y) = y := hf
  rw [i.adjoint_equivariant, i.equivariant, hy]

def anchoredModule : EquivariantHilbertModule.{u} B.path.alg.action where
  hilbert := submoduleHilbert E.constantPath.module.hilbert (anchored F E i)
    (isClosed_anchored F E i) (anchored_right F E i)
  act g :=
    { toLinearEquiv :=
        { toFun := fun (f : anchored F E i) =>
            (⟨E.constantPath.module.act g f.val, anchored_act F E i g f.val f.property⟩ :
              anchored F E i)
          invFun := fun (f : anchored F E i) =>
            (⟨E.constantPath.module.act g⁻¹ f.val, anchored_act F E i g⁻¹ f.val f.property⟩ :
              anchored F E i)
          left_inv := fun (f : anchored F E i) => Subtype.ext (by
            change E.constantPath.module.act g⁻¹ (E.constantPath.module.act g f.val) = f.val
            rw [← E.constantPath.module.act_mul, inv_mul_cancel, E.constantPath.module.act_one])
          right_inv := fun (f : anchored F E i) => Subtype.ext (by
            change E.constantPath.module.act g (E.constantPath.module.act g⁻¹ f.val) = f.val
            rw [← E.constantPath.module.act_mul, mul_inv_cancel, E.constantPath.module.act_one])
          map_add' := fun (f f' : anchored F E i) =>
            Subtype.ext (map_add (E.constantPath.module.act g) f.val f'.val)
          map_smul' := fun r (f : anchored F E i) =>
            Subtype.ext (map_smul (E.constantPath.module.act g) r f.val) }
      norm_map' := fun (f : anchored F E i) =>
        (E.constantPath.module.act g).norm_map f.val }
  act_one := fun (f : anchored F E i) => Subtype.ext (E.constantPath.module.act_one f.val)
  act_mul g h := fun (f : anchored F E i) =>
    Subtype.ext (E.constantPath.module.act_mul g h f.val)
  act_right g := fun (f : anchored F E i) b =>
    Subtype.ext (E.constantPath.module.act_right g f.val b)
  act_inner g := fun (f f' : anchored F E i) =>
    E.constantPath.module.act_inner g f.val f'.val

def anchoredObj : HilbertObj B.path where
  module := anchoredModule F E i
  continuous := ⟨fun z => by
    let z' : anchored F E i := z
    have := E.constantPath.continuous
    have h := (EquivariantHilbertModule.StronglyContinuous.continuous_orbit
      (E := E.constantPath.module) z'.val)
    exact h.subtype_mk fun g => anchored_act F E i g z'.val z'.property⟩
  separable := inferInstanceAs (SeparableSpace (anchored F E i))

def anchoredVal (f : (anchoredObj F E i).module.hilbert.V) : C(I, E.module.hilbert.V) :=
  (show anchored F E i from f).val

def anchoredMk (x : C(I, E.module.hilbert.V)) (hx : i.map (i.adjoint (x 0)) = x 0) :
    (anchoredObj F E i).module.hilbert.V := (⟨x, hx⟩ : anchored F E i)

theorem anchoredVal_property (f : (anchoredObj F E i).module.hilbert.V) :
    i.map (i.adjoint (anchoredVal F E i f 0)) = anchoredVal F E i f 0 :=
  (show anchored F E i from f).property

theorem anchoredVal_injective : Function.Injective (anchoredVal F E i) :=
  fun _ _ h => Subtype.ext h

theorem continuous_anchoredVal : Continuous (anchoredVal F E i) := continuous_subtype_val

def constantValue (k : F.module.hilbert.V →L[ℂ] F.module.hilbert.V) (x : C(I, E.module.hilbert.V)) :
    C(I, E.module.hilbert.V) :=
  ⟨fun r => i.map (k (i.adjoint (x r))),
    i.map.continuous.comp (k.continuous.comp (i.adjoint.continuous.comp x.continuous))⟩

omit [IsTopologicalGroup G] in
theorem constantValue_anchored (k : F.module.hilbert.V →L[ℂ] F.module.hilbert.V)
    (x : C(I, E.module.hilbert.V)) :
    i.map (i.adjoint (constantValue F E i k x 0)) = constantValue F E i k x 0 := by
  change i.map (i.adjoint (i.map (k (i.adjoint (x 0))))) = i.map (k (i.adjoint (x 0)))
  rw [i.left_inverse]

def constantOperator (k : F.module.hilbert.V →L[ℂ] F.module.hilbert.V) :
    (anchoredObj F E i).module.hilbert.V →L[ℂ] (anchoredObj F E i).module.hilbert.V :=
  LinearMap.mkContinuous
    { toFun := fun f => anchoredMk F E i (constantValue F E i k (anchoredVal F E i f))
        (constantValue_anchored F E i k _)
      map_add' := fun f g => anchoredVal_injective F E i (ContinuousMap.ext fun r => by
        change i.map (k (i.adjoint (anchoredVal F E i f r + anchoredVal F E i g r))) =
          i.map (k (i.adjoint (anchoredVal F E i f r))) +
            i.map (k (i.adjoint (anchoredVal F E i g r)))
        rw [map_add, map_add, map_add])
      map_smul' := fun c f => anchoredVal_injective F E i (ContinuousMap.ext fun r => by
        change i.map (k (i.adjoint (c • anchoredVal F E i f r))) =
          c • i.map (k (i.adjoint (anchoredVal F E i f r)))
        rw [map_smul, map_smul, map_smul]) }
    ‖i.amplifyCLM k‖ fun f => by
      change ‖constantValue F E i k (anchoredVal F E i f)‖ ≤
        ‖i.amplifyCLM k‖ * ‖anchoredVal F E i f‖
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun r => ?_
      exact ((i.amplifyCLM k).le_opNorm (anchoredVal F E i f r)).trans
        (mul_le_mul_of_nonneg_left ((anchoredVal F E i f).norm_coe_le_norm r) (norm_nonneg _))

theorem constantOperator_apply (k : F.module.hilbert.V →L[ℂ] F.module.hilbert.V)
    (f : (anchoredObj F E i).module.hilbert.V) (r : I) :
    anchoredVal F E i (constantOperator F E i k f) r =
      i.map (k (i.adjoint (anchoredVal F E i f r))) := rfl

theorem constantOperator_isAdjoint (T : F.module.hilbert.adjointable) :
    (anchoredObj F E i).module.hilbert.IsAdjoint (constantOperator F E i T.val)
      (constantOperator F E i (star T).val) := by
  intro f g
  refine ContinuousMap.ext fun r => ?_
  exact i.amplifyCLM_adjoint T (anchoredVal F E i f r) (anchoredVal F E i g r)

def constantAdjointable :
    F.module.hilbert.adjointable →⋆ₙₐ[ℂ] (anchoredObj F E i).module.hilbert.adjointable where
  toFun T := ⟨constantOperator F E i T.val, constantOperator F E i (star T).val,
    constantOperator_isAdjoint F E i T⟩
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun f =>
    anchoredVal_injective F E i (ContinuousMap.ext fun r => by
      change i.map 0 = 0
      exact map_zero i.map))
  map_add' S T := Subtype.ext (ContinuousLinearMap.ext fun f =>
    anchoredVal_injective F E i (ContinuousMap.ext fun r => by
      change i.map (S.val (i.adjoint (anchoredVal F E i f r)) +
        T.val (i.adjoint (anchoredVal F E i f r))) =
          i.map (S.val (i.adjoint (anchoredVal F E i f r))) +
            i.map (T.val (i.adjoint (anchoredVal F E i f r)))
      exact map_add i.map _ _))
  map_smul' c T := Subtype.ext (ContinuousLinearMap.ext fun f =>
    anchoredVal_injective F E i (ContinuousMap.ext fun r => by
      change i.map (c • T.val (i.adjoint (anchoredVal F E i f r))) =
        c • i.map (T.val (i.adjoint (anchoredVal F E i f r)))
      exact map_smul i.map _ _))
  map_mul' S T := Subtype.ext (ContinuousLinearMap.ext fun f =>
    anchoredVal_injective F E i (ContinuousMap.ext fun r => by
      change i.map (S.val (T.val (i.adjoint (anchoredVal F E i f r)))) =
        i.map (S.val (i.adjoint (i.map (T.val (i.adjoint (anchoredVal F E i f r))))))
      rw [i.left_inverse]))
  map_star' T := Subtype.ext
    (((anchoredObj F E i).module.hilbert.isAdjoint_star _).unique
      (constantOperator_isAdjoint F E i T)).symm

theorem constantAdjointable_rankOne (x y : F.module.hilbert.V) :
    constantOperator F E i (F.module.hilbert.rankOne x y) =
      (anchoredObj F E i).module.hilbert.rankOne
        (anchoredMk F E i (ContinuousMap.const I (i.map x)) (by
          change i.map (i.adjoint (i.map x)) = i.map x
          rw [i.left_inverse]))
        (anchoredMk F E i (ContinuousMap.const I (i.map y)) (by
          change i.map (i.adjoint (i.map y)) = i.map y
          rw [i.left_inverse])) := by
  refine ContinuousLinearMap.ext fun f => anchoredVal_injective F E i (ContinuousMap.ext fun r => ?_)
  change i.amplifyCLM (F.module.hilbert.rankOne x y) (anchoredVal F E i f r) =
    E.module.hilbert.rankOne (i.map x) (i.map y) (anchoredVal F E i f r)
  rw [i.amplifyCLM_rankOne]

theorem constantAdjointable_compact (T : F.compacts.alg.carrier) :
    (constantAdjointable F E i (show compact F.module from T).val).val ∈
      (anchoredObj F E i).module.hilbert.compactOperators := by
  let L : (F.module.hilbert.V →L[ℂ] F.module.hilbert.V) →ₗ[ℂ]
      ((anchoredObj F E i).module.hilbert.V →L[ℂ] (anchoredObj F E i).module.hilbert.V) :=
    { toFun := constantOperator F E i
      map_add' := fun S T => ContinuousLinearMap.ext fun f =>
        anchoredVal_injective F E i (ContinuousMap.ext fun r => by
          change i.map (S (i.adjoint (anchoredVal F E i f r)) +
            T (i.adjoint (anchoredVal F E i f r))) = _
          exact map_add i.map _ _)
      map_smul' := fun c T => ContinuousLinearMap.ext fun f =>
        anchoredVal_injective F E i (ContinuousMap.ext fun r => by
          change i.map (c • T (i.adjoint (anchoredVal F E i f r))) = _
          exact map_smul i.map _ _) }
  have hL : ∀ S, ‖L S‖ ≤ (‖i.map‖ * ‖i.adjoint‖) * ‖S‖ := fun S => by
    have hC : 0 ≤ ‖i.map‖ * ‖i.adjoint‖ * ‖S‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
    change ‖constantValue F E i S (anchoredVal F E i f)‖ ≤
      ‖i.map‖ * ‖i.adjoint‖ * ‖S‖ * ‖anchoredVal F E i f‖
    refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr fun r => ?_
    change ‖i.map (S (i.adjoint (anchoredVal F E i f r)))‖ ≤ _
    refine (i.map.le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((i.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((anchoredVal F E i f).norm_coe_le_norm r) (norm_nonneg _)))
      (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
    ring
  exact F.module.hilbert.mapsTo_compact (anchoredObj F E i).module.hilbert
    (L.mkContinuous _ hL) (fun x y => by
      change constantOperator F E i (F.module.hilbert.rankOne x y) ∈ _
      rw [constantAdjointable_rankOne]
      exact (anchoredObj F E i).module.hilbert.rankOne_mem_compact _ _)
    (show compact F.module from T).property

local instance embeddingSourceCompacts : NonUnitalCStarAlgebra F.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra F.compacts.alg

local instance embeddingTargetCompacts : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance embeddingAnchoredCompacts :
    NonUnitalCStarAlgebra (anchoredObj F E i).compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra (anchoredObj F E i).compacts.alg

def constantCompacts :
    F.compacts.alg.carrier →⋆ₙₐ[ℂ] (anchoredObj F E i).compacts.alg.carrier where
  toFun T := (⟨constantAdjointable F E i (show compact F.module from T).val,
    constantAdjointable_compact F E i T⟩ : compact (anchoredObj F E i).module)
  map_zero' := Subtype.ext (map_zero (constantAdjointable F E i))
  map_add' S T := Subtype.ext (map_add (constantAdjointable F E i)
    (show compact F.module from S).val (show compact F.module from T).val)
  map_smul' c T := Subtype.ext (map_smul (constantAdjointable F E i) c
    (show compact F.module from T).val)
  map_mul' S T := Subtype.ext (map_mul (constantAdjointable F E i)
    (show compact F.module from S).val (show compact F.module from T).val)
  map_star' T := Subtype.ext (map_star (constantAdjointable F E i)
    (show compact F.module from T).val)

theorem constantCompacts_equivariant (g : G) (T : F.compacts.alg.carrier) :
    constantCompacts F E i (F.compacts.alg.action g T) =
      (anchoredObj F E i).compacts.alg.action g (constantCompacts F E i T) := by
  refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun f =>
    anchoredVal_injective F E i (ContinuousMap.ext fun r => ?_)))
  change i.map (F.module.act g ((show compact F.module from T).val.val
      (F.module.act g⁻¹ (i.adjoint (anchoredVal F E i f r))))) =
    E.module.act g (i.map ((show compact F.module from T).val.val
      (i.adjoint (E.module.act g⁻¹ (anchoredVal F E i f r)))))
  rw [i.equivariant, i.adjoint_equivariant]

def anchoredEvaluate (r : I) :
    (anchoredObj F E i).module.hilbert.V →L[ℂ] E.module.hilbert.V where
  toFun f := anchoredVal F E i f r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const r).comp (continuous_anchoredVal F E i)

def anchoredStart : ModuleFiber (anchoredObj F E i) 0 F where
  map := i.adjoint.comp (anchoredEvaluate F E i 0)
  dense := Function.Surjective.denseRange fun y => by
    refine ⟨anchoredMk F E i (ContinuousMap.const I (i.map y)) (by
      change i.map (i.adjoint (i.map y)) = i.map y
      rw [i.left_inverse]), ?_⟩
    change i.adjoint (i.map y) = y
    exact i.left_inverse y
  right f b := by
    change i.adjoint (E.module.hilbert.right ((show C(I, B.alg.carrier) from b) 0)
        (anchoredVal F E i f 0)) =
      F.module.hilbert.right ((show C(I, B.alg.carrier) from b) 0)
        (i.adjoint (anchoredVal F E i f 0))
    conv_lhs => rw [← anchoredVal_property F E i f]
    rw [← i.right, i.left_inverse]
  inner f g := by
    change F.module.hilbert.inner (i.adjoint (anchoredVal F E i f 0))
        (i.adjoint (anchoredVal F E i g 0)) =
      E.module.hilbert.inner (anchoredVal F E i f 0) (anchoredVal F E i g 0)
    rw [← i.inner, anchoredVal_property, anchoredVal_property]
  action g f := by
    change i.adjoint (E.module.act g (anchoredVal F E i f 0)) =
      F.module.act g (i.adjoint (anchoredVal F E i f 0))
    exact i.adjoint_equivariant g _

def anchoredFinish : ModuleFiber (anchoredObj F E i) 1 E where
  map := anchoredEvaluate F E i 1
  dense := Function.Surjective.denseRange fun y => by
    have h : Continuous fun r : I => ((r : ℝ) : ℂ) • y :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const
    refine ⟨anchoredMk F E i ⟨fun r => ((r : ℝ) : ℂ) • y, h⟩ ?_, ?_⟩
    · change i.map (i.adjoint (((0 : ℝ) : ℂ) • y)) = ((0 : ℝ) : ℂ) • y
      rw [Complex.ofReal_zero, zero_smul, map_zero, map_zero]
    · change ((1 : ℝ) : ℂ) • y = y
      rw [Complex.ofReal_one, one_smul]
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl

theorem classes_eq_of_embedding {A : Obj.{u} ℂ G}
    (φ : AsymptoticMorphism A.alg.action F.compacts.alg.action) :
    Quotient.mk (moduleHomotopySetoid A B) ⟨F, φ⟩ =
      Quotient.mk (moduleHomotopySetoid A B) ⟨E,
        AsymptoticMorphism.compHom (A := A.alg.carrier) (B := F.compacts.alg.carrier)
          (C := E.compacts.alg.carrier) (α := A.alg.action) (β := F.compacts.alg.action)
          (γ := E.compacts.alg.action) φ i.corner.toHom i.corner.equivariant⟩ := by
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨
    { path := ⟨anchoredObj F E i,
        AsymptoticMorphism.compHom (A := A.alg.carrier) (B := F.compacts.alg.carrier)
          (C := (anchoredObj F E i).compacts.alg.carrier) (α := A.alg.action)
          (β := F.compacts.alg.action) (γ := (anchoredObj F E i).compacts.alg.action) φ
          (constantCompacts F E i) (constantCompacts_equivariant F E i)⟩
      start := anchoredStart F E i
      finish := anchoredFinish F E i
      start_map := fun t a f => ?_
      finish_map := fun _ _ _ => rfl }⟩)
  change (show compact F.module from φ.map t a).val.val
      (i.adjoint (anchoredVal F E i f 0)) =
    i.adjoint (i.map ((show compact F.module from φ.map t a).val.val
      (i.adjoint (anchoredVal F E i f 0))))
  rw [i.left_inverse]

end Bost.Asymptotic
