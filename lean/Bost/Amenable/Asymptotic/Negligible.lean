module

public import Bost.Amenable.Asymptotic.RhoCycle
public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.ConstantPath
public import Bost.Amenable.Asymptotic.RhoFamily
public import Bost.Amenable.Asymptotic.SuspensionMorphism
public import Bost.KK.SuspensionSections
public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Suspension Criterion.Universal OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => E.module.hilbert

structure Negligible (f : openCube 1 →ᵇ E.module.hilbert.adjointable) : Prop where
  compact (x : openCube 1) : (f x).val ∈ E.module.hilbert.compactOperators
  vanish : Tendsto f (cocompact (openCube 1)) (𝓝 0)

namespace Negligible

variable {E}
theorem zero : Negligible E 0 :=
  ⟨fun _ => (M).compactOperators.zero_mem, tendsto_const_nhds⟩

theorem add {f g : openCube 1 →ᵇ (M).adjointable} (hf : Negligible E f) (hg : Negligible E g) : Negligible E (f + g) :=
  ⟨fun x => (M).compactOperators.add_mem (hf.compact x) (hg.compact x), by
    have h := hf.vanish.add hg.vanish
    rw [add_zero] at h
    exact h⟩

theorem neg {f : openCube 1 →ᵇ (M).adjointable} (hf : Negligible E f) : Negligible E (-f) :=
  ⟨fun x => (M).compactOperators.neg_mem (hf.compact x), by
    have h := hf.vanish.neg
    rw [neg_zero] at h
    exact h⟩

theorem mul_left {f : openCube 1 →ᵇ (M).adjointable} (hf : Negligible E f) (g : openCube 1 →ᵇ (M).adjointable) :
    Negligible E (g * f) :=
  ⟨fun x => (M).adjointable_mul_mem_compact (g x) (hf.compact x), by
    refine squeeze_zero_norm (a := fun x => ‖g‖ * ‖f x‖) (fun x => ?_) ?_
    · exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _))
    · have h := hf.vanish.norm.const_mul ‖g‖
      rwa [norm_zero, mul_zero] at h⟩

theorem mul_right {f : openCube 1 →ᵇ (M).adjointable} (hf : Negligible E f) (g : openCube 1 →ᵇ (M).adjointable) :
    Negligible E (f * g) :=
  ⟨fun x => (M).mul_adjointable_mem_compact (g x) (hf.compact x), by
    refine squeeze_zero_norm (a := fun x => ‖f x‖ * ‖g‖) (fun x => ?_) ?_
    · exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _))
    · have h := hf.vanish.norm.mul_const ‖g‖
      rwa [norm_zero, zero_mul] at h⟩

theorem conjugate {f : openCube 1 →ᵇ (M).adjointable} (hf : Negligible E f) : Negligible E (star f) :=
  ⟨fun x => KK.Uniqueness.star_val_mem_compact M (hf.compact x), by
    refine squeeze_zero_norm (a := fun x => ‖f x‖) (fun x => (norm_star _).le) ?_
    have h := hf.vanish.norm
    rwa [norm_zero] at h⟩

theorem translate {f : openCube 1 →ᵇ (M).adjointable} (hf : Negligible E f) (k : G) : Negligible E (translateFamily E k f) :=
  ⟨fun x => E.module.translate_mem_compact k (hf.compact x), by
    refine squeeze_zero_norm (a := fun x => ‖f x‖) (fun x => ?_) ?_
    · exact ((multiplierAction E.module).norm_toMonoidHom k (f x)).le
    · have h := hf.vanish.norm
      rwa [norm_zero] at h⟩

end Negligible

def negligibleIdeal : TwoSidedIdeal (openCube 1 →ᵇ (M).adjointable) :=
  TwoSidedIdeal.mk' {f | Negligible E f} Negligible.zero Negligible.add Negligible.neg
    (fun h => h.mul_left _) (fun h => h.mul_right _)

theorem mem_negligibleIdeal (f : openCube 1 →ᵇ (M).adjointable) :
    f ∈ negligibleIdeal E ↔ Negligible E f := by
  simp only [negligibleIdeal, TwoSidedIdeal.mem_mk', mem_ofPred_eq]

theorem isClosed_negligible :
    IsClosed {f : openCube 1 →ᵇ (M).adjointable | Negligible E f} := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨F, hF, hFf⟩ := mem_closure_iff_seq_limit.mp hf
  refine ⟨fun x => ?_, ?_⟩
  · have h : Tendsto (fun n => (F n x).val) atTop (𝓝 (f x).val) :=
      (continuous_subtype_val.tendsto _).comp
        (((continuous_eval_const x).tendsto f).comp hFf)
    exact (M).isClosed_compactOperators.mem_of_tendsto h
      (Eventually.of_forall fun n => (hF n).compact x)
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hFf (ε / 2) (half_pos hε))
    filter_upwards [Metric.tendsto_nhds.mp (hF n).vanish (ε / 2) (half_pos hε)] with x hx
    have h1 : dist (f x) (F n x) < ε / 2 := by
      rw [dist_comm]
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist x) (hn n le_rfl)
    have h2 := dist_triangle (f x) (F n x) 0
    linarith

def negligibleClosedIdeal : ClosedStarIdeal (openCube 1 →ᵇ (M).adjointable) where
  ideal := negligibleIdeal E
  star_mem h := (mem_negligibleIdeal E _).mpr ((mem_negligibleIdeal E _).mp h).conjugate
  isClosed := by
    have e : (negligibleIdeal E : Set (openCube 1 →ᵇ (M).adjointable)) =
        {f | Negligible E f} :=
      Set.ext fun _ => mem_negligibleIdeal E _
    rw [e]
    exact isClosed_negligible E

abbrev Calkin : Type u := (negligibleClosedIdeal E).Quotient

def calkinMap : (openCube 1 →ᵇ (M).adjointable) →⋆ₐ[ℂ] Calkin E :=
  (negligibleClosedIdeal E).quotientStarHom

theorem calkinMap_eq_iff (f g : openCube 1 →ᵇ (M).adjointable) :
    calkinMap E f = calkinMap E g ↔ Negligible E (f - g) := by
  rw [← sub_eq_zero, ← map_sub]
  exact ((negligibleClosedIdeal E).quotientStarHom_eq_zero).trans (mem_negligibleIdeal E _)

def translateHomFamily (k : G) :
    (openCube 1 →ᵇ (M).adjointable) →+* (openCube 1 →ᵇ (M).adjointable) where
  toFun := translateFamily E k
  map_one' := BoundedContinuousFunction.ext fun _ => map_one (multiplierAction E.module k)
  map_mul' _ _ := BoundedContinuousFunction.ext fun _ => map_mul (multiplierAction E.module k) _ _
  map_zero' := BoundedContinuousFunction.ext fun _ => map_zero (multiplierAction E.module k)
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => map_add (multiplierAction E.module k) _ _

theorem translateHomFamily_apply (k : G) (f : openCube 1 →ᵇ (M).adjointable) :
    translateHomFamily E k f = translateFamily E k f := rfl

theorem translateFamily_star (k : G) (f : openCube 1 →ᵇ (M).adjointable) :
    translateFamily E k (star f) = star (translateFamily E k f) :=
  BoundedContinuousFunction.ext fun x =>
    IsometricAction.PreservesStar.map_star (α := multiplierAction E.module) k (f x)

theorem norm_translateFamily_sub (k : G) (f g : openCube 1 →ᵇ (M).adjointable) :
    ‖translateFamily E k f - translateFamily E k g‖ ≤ ‖f - g‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => by
    change ‖multiplierAction E.module k (f x) - multiplierAction E.module k (g x)‖ ≤ _
    rw [← map_sub, (multiplierAction E.module).norm_toMonoidHom]
    exact (f - g).norm_coe_le_norm x

theorem continuous_translateFamily_uncurry {X : Type*} [TopologicalSpace X]
    (V : X → openCube 1 →ᵇ (M).adjointable) (hV : Continuous V)
    (hg : ∀ x, Continuous fun k : G => translateFamily E k (V x)) :
    Continuous fun z : G × X => translateFamily E z.1 (V z.2) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun z : G × X => ‖V z.2 - V z₀.2‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((hV.comp continuous_snd).tendsto z₀)
  have h2 : Tendsto (fun z : G × X =>
      ‖translateFamily E z.1 (V z₀.2) - translateFamily E z₀.1 (V z₀.2)‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((hg z₀.2).comp continuous_fst).tendsto z₀)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
  exact (norm_sub_le_norm_sub_add_norm_sub _ (translateFamily E z.1 (V z₀.2)) _).trans
    (add_le_add (norm_translateFamily_sub E z.1 _ _) le_rfl)

theorem continuous_translate_negligible {d : openCube 1 →ᵇ (M).adjointable} (hd : Negligible E d) :
    Continuous fun k : G => translateFamily E k d := by
  let dJ : C₀(openCube 1, E.compacts.alg.carrier) :=
    ⟨⟨fun x => (⟨d x, hd.compact x⟩ : compact E.module),
      Continuous.subtype_mk d.continuous _⟩,
      tendsto_subtype_rng.mpr hd.vanish⟩
  have h : Continuous fun k : G => suspensionAction E.compacts.alg.action 1 k dJ :=
    IsometricAction.StronglyContinuous.continuous_orbit
      (α := suspensionAction E.compacts.alg.action 1) dJ
  refine continuous_iff_continuousAt.mpr fun k₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto k₀))
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
  exact (suspensionAction E.compacts.alg.action 1 k dJ -
    suspensionAction E.compacts.alg.action 1 k₀ dJ).toBCF.norm_coe_le_norm x

namespace ProjectionFamily

variable {E}
theorem of_negligible {V : openCube 1 →ᵇ (M).adjointable} (h1 : Negligible E (star V - V)) (h2 : Negligible E (V * V - V))
    (h3 : ∀ k : G, Negligible E (translateFamily E k V - V))
    (h4 : Continuous fun k : G => translateFamily E k V) : ProjectionFamily E V :=
  ⟨h1.compact, h1.vanish, h2.compact, h2.vanish, fun k => (h3 k).compact,
    fun k => (h3 k).vanish, h4⟩

theorem negligible_adjoint {V : openCube 1 →ᵇ (M).adjointable} (h : ProjectionFamily E V) : Negligible E (star V - V) :=
  ⟨h.adjoint_mem, h.adjoint_zero⟩

theorem negligible_square {V : openCube 1 →ᵇ (M).adjointable} (h : ProjectionFamily E V) : Negligible E (V * V - V) :=
  ⟨h.square_mem, h.square_zero⟩

theorem negligible_translate {V : openCube 1 →ᵇ (M).adjointable} (h : ProjectionFamily E V) (k : G) :
    Negligible E (translateFamily E k V - V) :=
  ⟨h.translate_mem k, h.translate_zero k⟩

theorem of_close {V W : openCube 1 →ᵇ (M).adjointable} (h : ProjectionFamily E V) (hd : Negligible E (W - V)) :
    ProjectionFamily E W := by
  have hW : calkinMap E W = calkinMap E V := (calkinMap_eq_iff E _ _).mpr hd
  have hs : calkinMap E (star W) = calkinMap E (star V) :=
    (calkinMap_eq_iff E _ _).mpr (by rw [← star_sub]; exact hd.conjugate)
  refine of_negligible ?_ ?_ (fun k => ?_) ?_
  · refine (calkinMap_eq_iff E _ _).mp ?_
    rw [hs, hW]
    exact (calkinMap_eq_iff E _ _).mpr h.negligible_adjoint
  · refine (calkinMap_eq_iff E _ _).mp ?_
    rw [map_mul, hW, ← map_mul]
    exact (calkinMap_eq_iff E _ _).mpr h.negligible_square
  · refine (calkinMap_eq_iff E _ _).mp ?_
    have ht : calkinMap E (translateFamily E k W) = calkinMap E (translateFamily E k V) := by
      refine (calkinMap_eq_iff E _ _).mpr ?_
      have e : translateFamily E k W - translateFamily E k V = translateFamily E k (W - V) :=
        (map_sub (translateHomFamily E k) W V).symm
      rw [e]
      exact hd.translate k
    rw [ht, hW]
    exact (calkinMap_eq_iff E _ _).mpr (h.negligible_translate k)
  · have e (k : G) : translateFamily E k W =
        translateFamily E k V + translateFamily E k (W - V) := by
      have e' : translateFamily E k (W - V) = translateFamily E k W - translateFamily E k V :=
        map_sub (translateHomFamily E k) W V
      rw [e']
      abel
    simp only [e]
    exact h.translate_continuous.add (continuous_translate_negligible E hd)

end ProjectionFamily

section Path

variable {E}

def pathValue (V : C(I, openCube 1 →ᵇ (M).adjointable)) : C(openCube 1, C(I, (M).adjointable)) :=
  (⟨fun z : openCube 1 × I => V z.2 z.1, by
    have h : Continuous fun z : I × openCube 1 => V z.1 z.2 :=
      continuous_eval.comp ((V.continuous.comp continuous_fst).prodMk continuous_snd)
    exact h.comp continuous_swap⟩ : C(openCube 1 × I, (M).adjointable)).curry

theorem tendsto_pathValue (V : C(I, openCube 1 →ᵇ (M).adjointable))
    (h : ∀ s, Tendsto (V s) (cocompact (openCube 1)) (𝓝 0)) :
    Tendsto (pathValue V) (cocompact (openCube 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun s => V ⁻¹' Metric.ball (V s) (ε / 4))
    fun s _ => V.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  have h' : ∀ᶠ x in cocompact (openCube 1), ∀ s ∈ t, ‖V s x‖ < ε / 4 :=
    (Filter.eventually_all_finset t).mpr fun s _ => by
      filter_upwards [Metric.tendsto_nhds.mp (h s) (ε / 4) (by positivity)] with x hx
      rwa [dist_zero_right] at hx
  filter_upwards [h'] with x hx
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : (0 : ℝ) ≤ ε / 2)).mpr
    fun s => ?_) (half_lt_self hε)
  obtain ⟨s', hs', hs⟩ := mem_iUnion₂.mp (ht (mem_univ s))
  have h1 : ‖V s x - V s' x‖ ≤ ε / 4 := by
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans (le_of_lt hs)
  have h2 := norm_le_norm_sub_add (V s x) (V s' x)
  change ‖V s x‖ ≤ ε / 2
  have h3 := hx s' hs'
  linarith

variable [IsTopologicalGroup G]

theorem norm_sectionAdjointable_le (F : C(I, (M).adjointable)) :
    ‖(show E.constantPath.module.hilbert.adjointable from
      KK.Group.sectionAdjointable E.module.hilbert F)‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun s => ?_
  change ‖(F s).val ((show C(I, (M).V) from x) s)‖ ≤ _
  exact ((F s).val.le_opNorm _).trans (mul_le_mul (F.norm_coe_le_norm s)
    ((show C(I, (M).V) from x).norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _))

def sectionHom : C(I, (M).adjointable) →+* E.constantPath.module.hilbert.adjointable where
  toFun F := KK.Group.sectionAdjointable E.module.hilbert F
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl)
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl)

theorem continuous_sectionHom : Continuous (sectionHom (E := E)) :=
  AddMonoidHomClass.continuous_of_bound (sectionHom (E := E)) 1 fun F => by
    rw [one_mul]
    exact norm_sectionAdjointable_le F

theorem sectionHom_star (F : C(I, (M).adjointable)) :
    sectionHom (E := E) (star F) = star (sectionHom (E := E) F) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  have h1 : E.constantPath.module.hilbert.IsAdjoint (sectionHom (E := E) F).val
      (sectionHom (E := E) (star F)).val := by
    intro y z
    refine ContinuousMap.ext fun s => ?_
    exact E.module.hilbert.isAdjoint_star (F s) ((show C(I, (M).V) from y) s)
      ((show C(I, (M).V) from z) s)
  exact DFunLike.congr_fun
    (h1.unique (E.constantPath.module.hilbert.isAdjoint_star (sectionHom (E := E) F))) x

theorem sectionHom_mem (F : C(I, (M).adjointable)) (hF : ∀ s, (F s).val ∈ (M).compactOperators) :
    (sectionHom (E := E) F).val ∈ E.constantPath.module.hilbert.compactOperators :=
  KK.Group.sectionOperator_mem_compact E.module.hilbert
    (⟨fun s => (F s).val, continuous_subtype_val.comp F.continuous⟩ :
      C(I, (M).V →L[ℂ] (M).V)) hF

def sectionFamily (V : C(I, openCube 1 →ᵇ (M).adjointable)) :
    openCube 1 →ᵇ E.constantPath.module.hilbert.adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => sectionHom (E := E) (pathValue V x))
    (continuous_sectionHom.comp (pathValue V).continuous) ‖V‖ fun x => by
      refine (norm_sectionAdjointable_le _).trans ?_
      refine (ContinuousMap.norm_le _ (norm_nonneg V)).mpr fun s => ?_
      exact ((V s).norm_coe_le_norm x).trans (V.norm_coe_le_norm s)

theorem negligible_sectionFamily (V : C(I, openCube 1 →ᵇ (M).adjointable)) (h : ∀ s, Negligible E (V s)) :
    Negligible E.constantPath (sectionFamily V) := by
  refine ⟨fun x => sectionHom_mem _ fun s => (h s).compact x, ?_⟩
  refine squeeze_zero_norm (a := fun x => ‖pathValue V x‖)
    (fun x => norm_sectionAdjointable_le _) ?_
  have h' := (tendsto_pathValue V fun s => (h s).vanish).norm
  rwa [norm_zero] at h'

theorem sectionFamily_family (V : C(I, openCube 1 →ᵇ (M).adjointable)) (h : ∀ s, ProjectionFamily E (V s)) :
    ProjectionFamily E.constantPath (sectionFamily V) := by
  have hj : Continuous fun z : G × I => translateFamily E z.1 (V z.2) :=
    continuous_translateFamily_uncurry E V V.continuous fun s => (h s).translate_continuous
  let T (k : G) : C(I, openCube 1 →ᵇ (M).adjointable) :=
    ⟨fun s => translateFamily E k (V s), hj.comp (continuous_const.prodMk continuous_id)⟩
  have ht (k : G) : translateFamily E.constantPath k (sectionFamily V) = sectionFamily (T k) :=
    BoundedContinuousFunction.ext fun x => Subtype.ext
      (ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl)
  refine ProjectionFamily.of_negligible ?_ ?_ (fun k => ?_) ?_
  · have e : star (sectionFamily V) - sectionFamily V = sectionFamily (star V - V) := by
      refine BoundedContinuousFunction.ext fun x => ?_
      change star (sectionHom (E := E) (pathValue V x)) - sectionHom (E := E) (pathValue V x) =
        sectionHom (E := E) (pathValue (star V - V) x)
      rw [← sectionHom_star, ← map_sub]
      rfl
    rw [e]
    exact negligible_sectionFamily _ fun s => (h s).negligible_adjoint
  · have e : sectionFamily V * sectionFamily V - sectionFamily V = sectionFamily (V * V - V) := by
      refine BoundedContinuousFunction.ext fun x => ?_
      change sectionHom (E := E) (pathValue V x) * sectionHom (E := E) (pathValue V x) -
        sectionHom (E := E) (pathValue V x) = sectionHom (E := E) (pathValue (V * V - V) x)
      rw [← map_mul, ← map_sub]
      rfl
    rw [e]
    exact negligible_sectionFamily _ fun s => (h s).negligible_square
  · have e : translateFamily E.constantPath k (sectionFamily V) - sectionFamily V =
        sectionFamily (T k - V) := by
      rw [ht]
      refine BoundedContinuousFunction.ext fun x => ?_
      change sectionHom (E := E) (pathValue (T k) x) - sectionHom (E := E) (pathValue V x) =
        sectionHom (E := E) (pathValue (T k - V) x)
      rw [← map_sub]
      rfl
    rw [e]
    exact negligible_sectionFamily _ fun s => (h s).negligible_translate k
  · simp only [ht]
    have hT : Continuous T :=
      (⟨fun z : G × I => translateFamily E z.1 (V z.2), hj⟩ :
        C(G × I, openCube 1 →ᵇ (M).adjointable)).curry.continuous
    have hL : Continuous fun W : C(I, openCube 1 →ᵇ (M).adjointable) => sectionFamily (E := E) W := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun W W' => ?_).continuous
      rw [NNReal.coe_one, one_mul]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
      change dist (sectionHom (E := E) (pathValue W x)) (sectionHom (E := E) (pathValue W' x)) ≤ _
      rw [dist_eq_norm, ← map_sub]
      refine (norm_sectionAdjointable_le _).trans ?_
      refine (ContinuousMap.norm_le _ dist_nonneg).mpr fun s => ?_
      change ‖W s x - W' s x‖ ≤ _
      rw [← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist x).trans
        (ContinuousMap.dist_apply_le_dist s)
    exact hL.comp hT

theorem ProjectionFamily.class_eq_of_path (V : C(I, openCube 1 →ᵇ (M).adjointable))
    (h : ∀ s, ProjectionFamily E (V s)) :
    Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) (h 0).cycle =
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) (h 1).cycle :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨ProjectionFamily.homotopy (sectionFamily V) (V 0)
    (W' := V 1) (f₀ := E.constantPathFiber 0) (f' := E.constantPathFiber 1)
    (sectionFamily_family V h) (h 0) (h 1) (fun _ _ => rfl) (fun _ _ => rfl)⟩)

end Path

namespace ProjectionFamily

variable {E}
variable [IsTopologicalGroup G]

theorem class_eq_of_close {V W : openCube 1 →ᵇ (M).adjointable} (h : ProjectionFamily E V) (h' : ProjectionFamily E W)
    (hd : Negligible E (W - V)) :
    Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) h.cycle =
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) h'.cycle := by
  let P : C(I, openCube 1 →ᵇ (M).adjointable) :=
    ⟨fun s => V + (s.val : ℂ) • (W - V), continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)⟩
  have hP (s : I) : ProjectionFamily E (P s) := by
    refine h.of_close ?_
    have e : P s - V = (algebraMap ℂ (openCube 1 →ᵇ (M).adjointable) (s.val : ℂ)) * (W - V) := by
      change V + (s.val : ℂ) • (W - V) - V = _
      rw [add_sub_cancel_left]
      refine BoundedContinuousFunction.ext fun x => ?_
      change (s.val : ℂ) • (W x - V x) =
        algebraMap ℂ (M).adjointable (s.val : ℂ) * (W x - V x)
      exact Algebra.smul_def _ _
    rw [e]
    exact hd.mul_left _
  have h0 : P 0 = V := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change V x + ((0 : ℝ) : ℂ) • (W x - V x) = V x
    rw [Complex.ofReal_zero, zero_smul, add_zero]
  have h1 : P 1 = W := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change V x + ((1 : ℝ) : ℂ) • (W x - V x) = W x
    rw [Complex.ofReal_one, one_smul, add_sub_cancel]
  have h := ProjectionFamily.class_eq_of_path P hP
  have e (X Y : openCube 1 →ᵇ (M).adjointable) (hX : ProjectionFamily E X)
      (hY : ProjectionFamily E Y) (he : X = Y) :
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) hX.cycle =
        Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) hY.cycle := by
    subst he
    rfl
  exact (e _ _ _ (hP 0) h0.symm).trans (h.trans (e _ _ (hP 1) _ h1))

end ProjectionFamily

namespace ProjectionFamily

variable {E}

theorem class_eq_of_eq [IsTopologicalGroup G] {X Y : openCube 1 →ᵇ (M).adjointable}
    (hX : ProjectionFamily E X) (hY : ProjectionFamily E Y) (h : X = Y) :
    Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) hX.cycle =
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) hY.cycle := by
  subst h
  rfl

theorem translate_conjugate (k : G) (U V : openCube 1 →ᵇ (M).adjointable) :
    translateFamily E k (U * V * star U) =
      translateFamily E k U * translateFamily E k V * star (translateFamily E k U) :=
  BoundedContinuousFunction.ext fun x => by
    change multiplierAction E.module k (U x * V x * star (U x)) =
      multiplierAction E.module k (U x) * multiplierAction E.module k (V x) *
        star (multiplierAction E.module k (U x))
    rw [map_mul, map_mul]
    exact congrArg _ (IsometricAction.PreservesStar.map_star (α := multiplierAction E.module) k
      (U x))

theorem conjugate_family {V U : openCube 1 →ᵇ (M).adjointable} (h : ProjectionFamily E V)
    (h1 : ∀ x, star (U x) * U x = 1) (ht : ∀ k : G, Negligible E (translateFamily E k U - U))
    (hc : Continuous fun k : G => translateFamily E k U) :
    ProjectionFamily E (U * V * star U) := by
  have hadj : star (U * V * star U) - U * V * star U = U * (star V - V) * star U := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change star (U x * V x * star (U x)) - U x * V x * star (U x) =
      U x * (star (V x) - V x) * star (U x)
    rw [star_mul, star_mul, star_star]
    noncomm_ring
  have hsq : U * V * star U * (U * V * star U) - U * V * star U =
      U * (V * V - V) * star U := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change U x * V x * star (U x) * (U x * V x * star (U x)) - U x * V x * star (U x) =
      U x * (V x * V x - V x) * star (U x)
    have e : U x * V x * star (U x) * (U x * V x * star (U x)) =
        U x * V x * (star (U x) * U x) * V x * star (U x) := by
      noncomm_ring
    rw [e, h1]
    noncomm_ring
  refine of_negligible ?_ ?_ (fun k => ?_) ?_
  · rw [hadj]
    exact (h.negligible_adjoint.mul_left U).mul_right (star U)
  · rw [hsq]
    exact (h.negligible_square.mul_left U).mul_right (star U)
  · have e : translateFamily E k (U * V * star U) - U * V * star U =
        (translateFamily E k U - U) * translateFamily E k V * star (translateFamily E k U) +
          U * (translateFamily E k V - V) * star (translateFamily E k U) +
          U * V * star (translateFamily E k U - U) := by
      rw [translate_conjugate]
      refine BoundedContinuousFunction.ext fun x => ?_
      change translateFamily E k U x * translateFamily E k V x * star (translateFamily E k U x) -
          U x * V x * star (U x) =
        (translateFamily E k U x - U x) * translateFamily E k V x *
            star (translateFamily E k U x) +
          U x * (translateFamily E k V x - V x) * star (translateFamily E k U x) +
          U x * V x * star (translateFamily E k U x - U x)
      rw [star_sub]
      noncomm_ring
    rw [e]
    exact ((((ht k).mul_right _).mul_right _).add
      (((h.negligible_translate k).mul_left U).mul_right _)).add
      ((ht k).conjugate.mul_left (U * V))
  · have e : (fun k : G => translateFamily E k (U * V * star U)) =
        fun k => translateFamily E k U * translateFamily E k V *
          star (translateFamily E k U) :=
      funext fun k => translate_conjugate k U V
    rw [e]
    exact (hc.mul h.translate_continuous).mul hc.star

theorem class_eq_conjugate [IsTopologicalGroup G] {V : openCube 1 →ᵇ (M).adjointable}
    (h : ProjectionFamily E V) (U : C(I, openCube 1 →ᵇ (M).adjointable)) (h0 : U 0 = 1)
    (h1 : ∀ s x, star (U s x) * U s x = 1)
    (ht : ∀ s (k : G), Negligible E (translateFamily E k (U s) - U s))
    (hc : ∀ s, Continuous fun k : G => translateFamily E k (U s))
    (h' : ProjectionFamily E (U 1 * V * star (U 1))) :
    Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) h.cycle =
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) h'.cycle := by
  let P : C(I, openCube 1 →ᵇ (M).adjointable) :=
    ⟨fun s => U s * V * star (U s),
      (U.continuous.mul continuous_const).mul U.continuous.star⟩
  have hP (s : I) : ProjectionFamily E (P s) := h.conjugate_family (h1 s) (ht s) (hc s)
  have e0 : P 0 = V := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change U 0 x * V x * star (U 0 x) = V x
    rw [h0]
    change (1 : (M).adjointable) * V x * star (1 : (M).adjointable) = V x
    rw [star_one, one_mul, mul_one]
  exact (class_eq_of_eq h (hP 0) e0.symm).trans
    ((ProjectionFamily.class_eq_of_path P hP).trans (class_eq_of_eq (hP 1) h' rfl))

end ProjectionFamily

end Bost.Asymptotic
