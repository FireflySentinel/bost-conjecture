module

public import Bost.Amenable.Asymptotic.Class
public import Bost.Amenable.Asymptotic.FiberMap
public import Bost.Amenable.Asymptotic.ModuleAction
public import Bost.Amenable.Asymptotic.QuasicentralUnit

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace ModuleFiber

variable {B : Obj.{u} ℂ G} {P : HilbertObj B.path} {t : I} {E : HilbertObj B}
  (F : ModuleFiber P t E)

local instance fiberCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem isFiberMap : IsFiberMap (B := B.alg.carrier) P.module.hilbert E.module.hilbert t F.map :=
  ⟨F.dense, F.inner⟩

def operatorHom : P.module.hilbert.adjointable →⋆ₐ[ℂ] E.module.hilbert.adjointable :=
  F.isFiberMap.operatorHom

theorem operatorHom_apply (T : P.module.hilbert.adjointable) (x : P.module.hilbert.V) :
    (F.operatorHom T).val (F.map x) = F.map (T.val x) :=
  F.isFiberMap.operator_apply T x

theorem operatorHom_eq {T : P.module.hilbert.adjointable} {S : E.module.hilbert.adjointable}
    (h : ∀ x, S.val (F.map x) = F.map (T.val x)) : F.operatorHom T = S :=
  F.isFiberMap.operator_ext fun x => (F.operatorHom_apply T x).trans (h x).symm

theorem continuous_operatorHom : Continuous F.operatorHom :=
  AddMonoidHomClass.continuous_of_bound F.operatorHom 1 fun T =>
    (F.isFiberMap.norm_operator_le T).trans_eq (one_mul _).symm

def compactsHom : P.compacts.alg.carrier →⋆ₙₐ[ℂ] E.compacts.alg.carrier :=
  have h (T : P.compacts.alg.carrier) :
      (F.operatorHom (show compact P.module from T).val).val ∈ E.module.hilbert.compactOperators :=
    F.isFiberMap.operator_compact F.right (show compact P.module from T).property
  { toFun := fun T => (⟨F.operatorHom (show compact P.module from T).val, h T⟩ : compact E.module)
    map_smul' := fun c _ => Subtype.ext (map_smul F.operatorHom c _)
    map_zero' := Subtype.ext (map_zero F.operatorHom)
    map_add' := fun _ _ => Subtype.ext (map_add F.operatorHom _ _)
    map_mul' := fun _ _ => Subtype.ext (map_mul F.operatorHom _ _)
    map_star' := fun _ => Subtype.ext (map_star F.operatorHom _) }

theorem operatorHom_translate (g : G) (T : P.module.hilbert.adjointable) :
    F.operatorHom (multiplierAction P.module g T) =
      multiplierAction E.module g (F.operatorHom T) := by
  refine F.operatorHom_eq fun x => ?_
  change E.module.act g ((F.operatorHom T).val (E.module.act g⁻¹ (F.map x))) =
    F.map (P.module.act g (T.val (P.module.act g⁻¹ x)))
  rw [← F.action, F.operatorHom_apply, F.action]

theorem compactsHom_equivariant (g : G) (T : P.compacts.alg.carrier) :
    F.compactsHom (P.compacts.alg.action g T) = E.compacts.alg.action g (F.compactsHom T) :=
  Subtype.ext (F.operatorHom_translate g (show compact P.module from T).val)

theorem norm_compactsHom_le (T : P.compacts.alg.carrier) : ‖F.compactsHom T‖ ≤ ‖T‖ :=
  F.isFiberMap.norm_operator_le (show compact P.module from T).val

theorem tendsto_compactsHom_mul {α : Type*} {l : Filter α} (w : α → P.compacts.alg.carrier)
    (hn : ∀ i, ‖w i‖ ≤ 1) (ha : ∀ k, Tendsto (fun i => w i * k - k) l (𝓝 0))
    (k : E.compacts.alg.carrier) :
    Tendsto (fun i => F.compactsHom (w i) * k - k) l (𝓝 0) := by
  let W (i : α) : E.module.hilbert.adjointable :=
    F.operatorHom (show compact P.module from w i).val
  have hW (i : α) : ‖W i‖ ≤ 1 := (F.isFiberMap.norm_operator_le _).trans (hn i)
  let S : Submodule ℂ E.module.hilbert.adjointable :=
    { carrier := {T | Tendsto (fun i => W i * T - T) l (𝓝 0)}
      add_mem' := fun {x y} hx hy => by
        have h := Tendsto.add hx hy
        rw [add_zero] at h
        refine h.congr fun i => ?_
        rw [mul_add]
        abel
      zero_mem' := by
        simp only [mem_ofPred_eq, mul_zero, sub_zero]
        exact tendsto_const_nhds
      smul_mem' := fun c x hx => by
        have h := Tendsto.const_smul hx c
        rw [smul_zero] at h
        refine h.congr fun i => ?_
        rw [smul_sub, mul_smul_comm] }
  have hSc : IsClosed (S : Set E.module.hilbert.adjointable) := by
    refine isClosed_of_closure_subset fun y hy => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 4) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hz (ε / 4) (by positivity)] with i hi
    rw [dist_zero_right] at hi ⊢
    rw [dist_eq_norm] at hyz
    have h : W i * y - y = W i * (y - z) + (W i * z - z) - (y - z) := by
      rw [mul_sub]
      abel
    rw [h]
    have h1 := (norm_mul_le (W i) (y - z)).trans (mul_le_of_le_one_left (norm_nonneg _) (hW i))
    have h2 := norm_sub_le (W i * (y - z) + (W i * z - z)) (y - z)
    have h3 := norm_add_le (W i * (y - z)) (W i * z - z)
    linarith
  have himage (T : P.compacts.alg.carrier) :
      F.operatorHom (show compact P.module from T).val ∈ S := by
    have h := (F.continuous_operatorHom.tendsto 0).comp
      ((continuous_subtype_val.tendsto (0 : compact P.module)).comp (ha T))
    rw [map_zero] at h
    refine h.congr fun i => ?_
    change F.operatorHom ((show compact P.module from w i).val *
      (show compact P.module from T).val - (show compact P.module from T).val) = _
    rw [map_sub, map_mul]
  have hrank (x y : E.module.hilbert.V) : E.module.hilbert.adjointableRankOne x y ∈ S := by
    have hc : Continuous fun p : E.module.hilbert.V × E.module.hilbert.V =>
        E.module.hilbert.adjointableRankOne p.1 p.2 := by
      let L := compL ℂ E.module.hilbert.V B.alg.carrier E.module.hilbert.V
      have h : Continuous fun p : E.module.hilbert.V × E.module.hilbert.V =>
          (E.module.hilbert.right.flip p.1).comp (E.module.hilbert.innerCLM p.2) :=
        (L.continuous.comp (E.module.hilbert.right.flip.continuous.comp continuous_fst)).clm_apply
          (E.module.hilbert.pairingCLM.continuous.comp continuous_snd)
      exact h.subtype_mk fun p => (E.module.hilbert.adjointableRankOne p.1 p.2).property
    have hd : DenseRange fun p : P.module.hilbert.V × P.module.hilbert.V =>
        (F.map p.1, F.map p.2) := F.dense.prodMap F.dense
    refine hd.induction_on (p := fun p => E.module.hilbert.adjointableRankOne p.1 p.2 ∈ S) (x, y)
      (hSc.preimage hc) fun p => ?_
    have h : F.operatorHom (P.module.hilbert.adjointableRankOne p.1 p.2) =
        E.module.hilbert.adjointableRankOne (F.map p.1) (F.map p.2) := by
      refine F.operatorHom_eq fun z => ?_
      change E.module.hilbert.rankOne (F.map p.1) (F.map p.2) (F.map z) =
        F.map (P.module.hilbert.rankOne p.1 p.2 z)
      rw [E.module.hilbert.rankOne_apply, P.module.hilbert.rankOne_apply, F.right, F.inner]
    rw [← h]
    exact himage (⟨_, P.module.hilbert.rankOne_mem_compact p.1 p.2⟩ : compact P.module)
  have hk : (show compact E.module from k).val ∈ S := by
    have hspan : Submodule.span ℂ (range fun p : E.module.hilbert.V × E.module.hilbert.V =>
        E.module.hilbert.adjointableRankOne p.1 p.2) ≤ S :=
      Submodule.span_le.mpr (by
        rintro _ ⟨p, rfl⟩
        exact hrank p.1 p.2)
    exact closure_minimal (fun y hy => hspan hy) hSc
      ((E.module.hilbert.mem_closure_adjointableRankOne _).mpr
        (show compact E.module from k).property)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h := Tendsto.norm (show Tendsto (fun i => W i * (show compact E.module from k).val -
    (show compact E.module from k).val) l (𝓝 0) from hk)
  rw [norm_zero] at h
  exact h

end ModuleFiber

end Bost.Asymptotic
