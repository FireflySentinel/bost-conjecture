module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Definitions.Analytic.CrossedInvolution
public import Definitions.LocallyCompact.StronglyContinuous
public import Definitions.Statement.Algebra

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic OAI.Pureness

section Continuous

variable {G M : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra M]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar]

local notation "T" => Set.Ici (1 : ℝ)

def translateFun (g : G) (F : T →ᵇ M) : T →ᵇ M :=
  F.comp (αM g) (AddMonoidHomClass.isometry_of_norm (αM g) (αM.norm_toMonoidHom g)).lipschitzWith

omit [TopologicalSpace G] [αM.PreservesStar] in
@[simp] theorem translateFun_apply (g : G) (F : T →ᵇ M) (t : T) :
    translateFun αM g F t = αM g (F t) := rfl

omit [TopologicalSpace G] [αM.PreservesStar] in
theorem norm_translateFun_sub (g : G) (F H : T →ᵇ M) :
    ‖translateFun αM g F - translateFun αM g H‖ = ‖F - H‖ := by
  have h (F H : T →ᵇ M) (g : G) : ‖translateFun αM g F - translateFun αM g H‖ ≤ ‖F - H‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => by
      change ‖αM g (F t) - αM g (H t)‖ ≤ _
      rw [← map_sub, αM.norm_toMonoidHom]
      exact (F - H).norm_coe_le_norm t
  refine le_antisymm (h F H g) ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_)
  have he : ‖(F - H) t‖ = ‖(translateFun αM g F - translateFun αM g H) t‖ := by
    change ‖F t - H t‖ = ‖αM g (F t) - αM g (H t)‖
    rw [← map_sub, αM.norm_toMonoidHom]
  exact he.le.trans ((translateFun αM g F - translateFun αM g H).norm_coe_le_norm t)

omit [TopologicalSpace G] [αM.PreservesStar] in
theorem translateFun_mul_group (g h : G) (F : T →ᵇ M) :
    translateFun αM g (translateFun αM h F) = translateFun αM (g * h) F :=
  BoundedContinuousFunction.ext fun t => by
    change αM g (αM h (F t)) = αM (g * h) (F t)
    exact (DFunLike.congr_fun (map_mul αM.toMonoidHom g h) (F t)).symm

def contFns : StarSubalgebra ℂ (T →ᵇ M) where
  carrier := {F | Continuous fun g : G => translateFun αM g F}
  mul_mem' {F H} hF hH := by
    refine (Continuous.mul hF hH).congr fun g => BoundedContinuousFunction.ext fun t => ?_
    exact (map_mul (αM g) (F t) (H t)).symm
  add_mem' {F H} hF hH := by
    refine (Continuous.add hF hH).congr fun g => BoundedContinuousFunction.ext fun t => ?_
    exact (map_add (αM g) (F t) (H t)).symm
  algebraMap_mem' c := by
    refine (continuous_const (y := algebraMap ℂ (T →ᵇ M) c)).congr
      fun g => BoundedContinuousFunction.ext fun t => ?_
    change algebraMap ℂ M c = αM g (algebraMap ℂ M c)
    rw [Algebra.algebraMap_eq_smul_one, αM.smul_toMonoidHom, map_one]
  star_mem' {F} hF := by
    refine (Continuous.star hF).congr fun g => BoundedContinuousFunction.ext fun t => ?_
    exact (IsometricAction.PreservesStar.map_star (α := αM) g (F t)).symm

instance isClosed_contFns : IsClosed (contFns αM : Set (T →ᵇ M)) := by
  refine isClosed_of_closure_subset fun F hF => ?_
  refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨H, hH, hd⟩ := Metric.mem_closure_iff.mp hF ε hε
  refine ⟨fun g => translateFun αM g H, hH, fun g => hsub ?_⟩
  rw [dist_eq_norm, norm_translateFun_sub, ← dist_eq_norm]
  exact hd

instance : PartialOrder (contFns αM) := CStarAlgebra.spectralOrder _
instance : StarOrderedRing (contFns αM) := CStarAlgebra.spectralOrderedRing _

def translateHom [ContinuousMul G] (g : G) : contFns αM →⋆ₐ[ℂ] contFns αM where
  toFun F := ⟨translateFun αM g F.val, by
    have h : Continuous fun k : G => translateFun αM k F.val := F.property
    change Continuous fun k : G => translateFun αM k (translateFun αM g F.val)
    simp only [translateFun_mul_group]
    exact h.comp (continuous_mul_const g)⟩
  map_one' := Subtype.ext (BoundedContinuousFunction.ext fun t => map_one (αM g))
  map_mul' F H := Subtype.ext (BoundedContinuousFunction.ext fun t => map_mul (αM g) _ _)
  map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun t => map_zero (αM g))
  map_add' F H := Subtype.ext (BoundedContinuousFunction.ext fun t => map_add (αM g) _ _)
  commutes' c := Subtype.ext (BoundedContinuousFunction.ext fun t => by
    change αM g (algebraMap ℂ M c) = algebraMap ℂ M c
    rw [Algebra.algebraMap_eq_smul_one, αM.smul_toMonoidHom, map_one])
  map_star' F := Subtype.ext (BoundedContinuousFunction.ext fun t =>
    IsometricAction.PreservesStar.map_star (α := αM) g _)

def vanishing : ClosedStarIdeal (contFns αM) where
  ideal := TwoSidedIdeal.mk' {F | Tendsto (fun t => F.val t) atTop (𝓝 0)}
    (by
      change Tendsto (fun _ : T => (0 : M)) atTop (𝓝 0)
      exact tendsto_const_nhds)
    (fun {F H} hF hH => by
      change Tendsto (fun t => F.val t + H.val t) atTop (𝓝 0)
      simpa only [add_zero] using Tendsto.add hF hH)
    (fun {F} hF => by
      change Tendsto (fun t => -F.val t) atTop (𝓝 0)
      simpa only [neg_zero] using Tendsto.neg hF)
    (fun {F H} hH => by
      refine squeeze_zero_norm (a := fun t => ‖F.val‖ * ‖H.val t‖) (fun t => ?_) ?_
      · exact (norm_mul_le (F.val t) (H.val t)).trans
          (mul_le_mul_of_nonneg_right (F.val.norm_coe_le_norm t) (norm_nonneg _))
      · simpa only [norm_zero, mul_zero] using hH.norm.const_mul ‖F.val‖)
    (fun {F H} hF => by
      refine squeeze_zero_norm (a := fun t => ‖F.val t‖ * ‖H.val‖) (fun t => ?_) ?_
      · exact (norm_mul_le (F.val t) (H.val t)).trans
          (mul_le_mul_of_nonneg_left (H.val.norm_coe_le_norm t) (norm_nonneg _))
      · simpa only [norm_zero, zero_mul] using hF.norm.mul_const ‖H.val‖)
  star_mem {F} hF := by
    refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ?_
    have h : Tendsto (fun t => F.val t) atTop (𝓝 0) := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hF
    change Tendsto (fun t => star (F.val t)) atTop (𝓝 0)
    simpa only [star_zero] using Tendsto.star h
  isClosed := by
    refine isClosed_of_closure_subset fun F hF => ?_
    refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ?_
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨H, hH, hd⟩ := Metric.mem_closure_iff.mp hF (ε / 2) (half_pos hε)
    have h : Tendsto (fun t => H.val t) atTop (𝓝 0) := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hH
    filter_upwards [Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε)] with t ht
    have h1 : dist (F.val t) (H.val t) < ε / 2 :=
      (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hd
    calc
      _ ≤ dist (F.val t) (H.val t) + dist (H.val t) 0 := dist_triangle _ _ _
      _ < ε := by linarith

def evalFns (t : T) : contFns αM →⋆ₐ[ℂ] M where
  toFun F := F.val t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem continuous_evalFns (t : T) : Continuous (evalFns αM t) :=
  (continuous_eval_const t).comp continuous_subtype_val

def constFns (c : M) (hc : Continuous fun g : G => αM g c) : contFns αM :=
  ⟨BoundedContinuousFunction.const T c, by
    have h : Continuous fun c : M => BoundedContinuousFunction.const T c :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
        rw [NNReal.coe_one, one_mul]
        exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun _ => le_rfl).continuous
    exact (h.comp hc).congr fun g => BoundedContinuousFunction.ext fun t => rfl⟩

theorem mem_vanishing (F : contFns αM) :
    F ∈ (vanishing αM).ideal ↔ Tendsto (fun t => F.val t) atTop (𝓝 0) := by
  simp only [vanishing, TwoSidedIdeal.mem_mk']
  exact Iff.rfl

end Continuous

end Bost.Asymptotic
