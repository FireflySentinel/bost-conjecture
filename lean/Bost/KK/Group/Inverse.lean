module

public import Bost.KK.Group.Diagonal
public import Bost.LocallyCompact.KasparovOppositeCycle

@[expose] public section

noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Group

open Bost.Analytic Bost.Statement


universe w

section Opposite

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

def oppositeEvaluation {t : I} {P : KasparovCycle.{w} α (sectionAction (J := I) β)}
    {c : KasparovCycle.{w} α β} (e : KasparovFiberEvaluation P t c) :
    KasparovFiberEvaluation P.opposite t c.opposite where
  map := e.map
  dense := e.dense
  right := e.right
  inner := e.inner
  action := e.action
  grading x := by
    change e.map (-P.grading.val x) = -c.grading.val (e.map x)
    rw [map_neg]
    exact congrArg Neg.neg (e.grading x)
  representation := e.representation
  operator x := by
    change e.map (-P.operator.val x) = -c.operator.val (e.map x)
    rw [map_neg]
    exact congrArg Neg.neg (e.operator x)

def oppositeHomotopy [TopologicalSpace G] {c d : ContinuousKasparovCycle α β}
    (h : ContinuousKasparovHomotopy c d) : ContinuousKasparovHomotopy c.opposite d.opposite where
  pathCycle := h.pathCycle.opposite
  start := oppositeEvaluation h.start
  finish := oppositeEvaluation h.finish

end Opposite

section Vanishing

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M : HilbertModule 𝕜 B)

def vanishing : Submodule 𝕜 C(I, M.V) :=
  LinearMap.ker (ContinuousMap.evalCLM 𝕜 (M := M.V) (1 : I)).toLinearMap

instance vanishingNormedGroup : NormedAddCommGroup (vanishing M) := Submodule.normedAddCommGroup _

instance vanishingNormedSpace : NormedSpace 𝕜 (vanishing M) := Submodule.normedSpace _

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem mem_vanishing (x : C(I, M.V)) : x ∈ vanishing M ↔ x 1 = 0 := LinearMap.mem_ker

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem vanishing_closed : IsClosed (vanishing M : Set C(I, M.V)) :=
  (ContinuousMap.evalCLM 𝕜 (M := M.V) (1 : I)).isClosed_ker

local notation "W" => sectionModule M (J := I)

def vanishingRight : C(I, B) →ₗ[𝕜] vanishing M →ₗ[𝕜] vanishing M :=
  LinearMap.mk₂ 𝕜 (fun b x => ⟨(W).right b x.val, (mem_vanishing M _).2 (by
    change M.right (b 1) (x.val 1) = 0
    rw [(mem_vanishing M _).1 x.property, map_zero])⟩)
    (fun b c x => Subtype.ext (((W).right.flip x.val).map_add b c))
    (fun r b x => Subtype.ext (((W).right.flip x.val).map_smul r b))
    (fun b x y => Subtype.ext (((W).right b).map_add x.val y.val))
    (fun r b x => Subtype.ext (((W).right b).map_smul r x.val))

def vanishingRightL : C(I, B) →L[𝕜] vanishing M →L[𝕜] vanishing M :=
  (vanishingRight M).mkContinuous₂ 1 fun b x => by
    rw [one_mul]
    exact (W).right_bound b x.val

theorem vanishingRightL_val (b : C(I, B)) (x : vanishing M) :
    (vanishingRightL M b x).val = (W).right b x.val := rfl

def vanishingModule : HilbertModule 𝕜 C(I, B) where
  V := vanishing M
  complete := (vanishing_closed M).completeSpace_coe
  right := vanishingRightL M
  right_mul b c x := Subtype.ext (by
    rw [vanishingRightL_val, vanishingRightL_val, vanishingRightL_val]
    exact (W).right_mul b c x.val)
  right_bound b x := by
    change ‖(vanishingRightL M b x).val‖ ≤ ‖b‖ * ‖x.val‖
    rw [vanishingRightL_val]
    exact (W).right_bound b x.val
  inner x y := (W).inner x.val y.val
  inner_add x y z := (W).inner_add x.val y.val z.val
  inner_smul r x y := (W).inner_smul r x.val y.val
  inner_right x y b := by
    change (W).inner x.val (vanishingRightL M b y).val = _
    rw [vanishingRightL_val]
    exact (W).inner_right x.val y.val b
  inner_star x y := (W).inner_star x.val y.val
  inner_positive x := (W).inner_positive x.val
  inner_norm x := (W).inner_norm x.val
  inner_bound x y := (W).inner_bound x.val y.val

def weightPath (f : C(I, M.V)) : C(I, M.V) :=
  ⟨fun t => ((1 - t.val : ℝ) : 𝕜) • f t,
    (RCLike.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul f.continuous⟩

def vanishingMul : C(I, M.V) →ₗ[𝕜] (vanishingModule M).V where
  toFun f := ⟨weightPath M f, (mem_vanishing M _).2 (by
    change ((1 - (1 : I).val : ℝ) : 𝕜) • f 1 = 0
    simp)⟩
  map_add' f g := Subtype.ext (ContinuousMap.ext fun t => smul_add _ (f t) (g t))
  map_smul' r f := Subtype.ext (ContinuousMap.ext fun t => smul_comm _ r (f t))

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem cutoff_norm_lt {δ ε : ℝ} (hδ : 0 < δ) (t : I) (v : M.V)
    (hv : dist t 1 < δ → ‖v‖ < ε / 2) (hε : 0 < ε) :
    ‖v - ((1 - t.val : ℝ) : 𝕜) • (((1 / max (1 - t.val) δ : ℝ) : 𝕜) • v)‖ < ε / 2 := by
  have hs : 0 ≤ 1 - t.val := sub_nonneg.mpr t.2.2
  have e : v - ((1 - t.val : ℝ) : 𝕜) • (((1 / max (1 - t.val) δ : ℝ) : 𝕜) • v) =
      ((1 - (1 - t.val) * (1 / max (1 - t.val) δ) : ℝ) : 𝕜) • v := by
    rw [smul_smul, ← RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  rw [e, norm_smul, RCLike.norm_ofReal]
  rcases le_or_gt δ (1 - t.val) with h | h
  · have hpos : 0 < 1 - t.val := hδ.trans_le h
    rw [max_eq_left h, mul_one_div_cancel hpos.ne', sub_self, abs_zero, zero_mul]
    linarith
  · rw [max_eq_right h.le]
    have hd : dist t 1 < δ := by
      rw [Subtype.dist_eq, Set.Icc.coe_one, Real.dist_eq, abs_sub_comm, abs_of_nonneg hs]
      exact h
    have h0 : 0 ≤ (1 - t.val) * (1 / δ) := mul_nonneg hs (by positivity)
    have h1 : (1 - t.val) * (1 / δ) ≤ 1 := by
      rw [mul_one_div, div_le_one hδ]
      exact h.le
    have h2 : |1 - (1 - t.val) * (1 / δ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |1 - (1 - t.val) * (1 / δ)| * ‖v‖ ≤ 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
      _ < ε / 2 := by rw [one_mul]; exact hv hd

theorem vanishing_countablyGenerated (h : M.CountablyGenerated) :
    (vanishingModule M).CountablyGenerated := by
  obtain ⟨x, hx⟩ := section_countablyGenerated M (J := I) h
  refine ⟨fun n => vanishingMul M (x n), ?_⟩
  let S := Submodule.span 𝕜
    {z : (vanishingModule M).V | ∃ n b, (vanishingModule M).right b (vanishingMul M (x n)) = z}
  have hL : Submodule.span 𝕜 {z : C(I, M.V) | ∃ n b, (W).right b (x n) = z} ≤
      S.comap (vanishingMul M) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, b, rfl⟩
    apply Submodule.subset_span
    refine ⟨n, b, Subtype.ext (ContinuousMap.ext fun t => ?_)⟩
    change M.right (b t) (((1 - t.val : ℝ) : 𝕜) • x n t) =
      ((1 - t.val : ℝ) : 𝕜) • M.right (b t) (x n t)
    exact map_smul (M.right (b t)) _ _
  change Dense (S : Set (vanishingModule M).V)
  rw [Metric.dense_iff] at hx ⊢
  intro f ε hε
  have hf1 : f.val 1 = 0 := (mem_vanishing M _).1 f.property
  obtain ⟨δ, hδ, hfδ⟩ :=
    Metric.continuousAt_iff.mp (f.val.continuous.continuousAt (x := (1 : I))) (ε / 2) (by linarith)
  let φ : C(I, 𝕜) := ⟨fun t => ((1 / max (1 - t.val) δ : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp (continuous_const.div
      ((continuous_const.sub continuous_subtype_val).max continuous_const)
      fun t => (lt_max_of_lt_right hδ).ne')⟩
  let k : C(I, M.V) := ⟨fun t => φ t • f.val t, φ.continuous.smul f.val.continuous⟩
  obtain ⟨g, hg, hgL⟩ := hx k (ε / 2) (by linarith)
  refine ⟨vanishingMul M g, ?_, Submodule.mem_comap.mp (hL hgL)⟩
  rw [Metric.mem_ball]
  change dist (weightPath M g) f.val < ε
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun t => ?_
  have e : (weightPath M g - f.val) t = ((1 - t.val : ℝ) : 𝕜) • (g t - k t) -
      (f.val t - ((1 - t.val : ℝ) : 𝕜) • k t) := by
    change ((1 - t.val : ℝ) : 𝕜) • g t - f.val t = _
    rw [smul_sub]
    abel
  change ‖(weightPath M g - f.val) t‖ < ε
  rw [e]
  have hgk : ‖g t - k t‖ < ε / 2 :=
    lt_of_le_of_lt ((g - k).norm_coe_le_norm t) (by rw [← dist_eq_norm]; exact hg)
  have h₁ : ‖((1 - t.val : ℝ) : 𝕜) • (g t - k t)‖ < ε / 2 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    calc (1 - t.val) * ‖g t - k t‖ ≤ 1 * ‖g t - k t‖ :=
          mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (norm_nonneg _)
      _ < ε / 2 := by rw [one_mul]; exact hgk
  have h₂ : ‖f.val t - ((1 - t.val : ℝ) : 𝕜) • k t‖ < ε / 2 :=
    cutoff_norm_lt M hδ t (f.val t) (fun hd => by
      have := hfδ hd
      rwa [hf1, dist_zero_right] at this) hε
  calc ‖((1 - t.val : ℝ) : 𝕜) • (g t - k t) - (f.val t - ((1 - t.val : ℝ) : 𝕜) • k t)‖ ≤
        ‖((1 - t.val : ℝ) : 𝕜) • (g t - k t)‖ + ‖f.val t - ((1 - t.val : ℝ) : 𝕜) • k t‖ :=
        norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := by ring

def vanishingEval : (vanishingModule M).V →L[𝕜] M.V :=
  (ContinuousMap.evalCLM 𝕜 (M := M.V) (0 : I)).comp (vanishing M).subtypeL

theorem vanishingEval_surjective : Function.Surjective (vanishingEval M) := by
  intro v
  refine ⟨vanishingMul M (ContinuousMap.const I v), ?_⟩
  change ((1 - (0 : I).val : ℝ) : 𝕜) • v = v
  simp

def vanishingOperator (T : M.V →L[𝕜] M.V) :
    (vanishingModule M).V →L[𝕜] (vanishingModule M).V :=
  ((sectionOperator M (ContinuousMap.const I T)).comp (vanishing M).subtypeL).codRestrict
    (vanishing M) fun x => (mem_vanishing M _).2 (by
      change T (x.val 1) = 0
      rw [(mem_vanishing M _).1 x.property, map_zero])

theorem vanishingOperator_norm_le (T : M.V →L[𝕜] M.V) : ‖vanishingOperator M T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
  change ‖(vanishingOperator M T x).val‖ ≤ ‖T‖ * ‖x.val‖
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg x.val))).mpr fun t => ?_
  exact (T.le_opNorm (x.val t)).trans
    (mul_le_mul_of_nonneg_left (x.val.norm_coe_le_norm t) (norm_nonneg T))

def vanishingOperatorHom :
    (M.V →L[𝕜] M.V) →ₐ[𝕜] ((vanishingModule M).V →L[𝕜] (vanishingModule M).V) where
  toFun := vanishingOperator M
  map_one' := ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_zero' := ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_add' _ _ := ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
  commutes' _ := ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)

theorem vanishingOperator_isAdjoint (T : M.adjointable) :
    (vanishingModule M).IsAdjoint (vanishingOperator M T.val) (vanishingOperator M (star T).val) :=
  fun x y => ContinuousMap.ext fun t => M.isAdjoint_star T (x.val t) (y.val t)

def vanishingAdj : M.adjointable →⋆ₐ[𝕜] (vanishingModule M).adjointable where
  toFun T := ⟨vanishingOperator M T.val, vanishingOperator M (star T).val,
    vanishingOperator_isAdjoint M T⟩
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => rfl))
  commutes' _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_star' T := Subtype.ext (((vanishingModule M).isAdjoint_star
    (⟨vanishingOperator M T.val, vanishingOperator M (star T).val,
      vanishingOperator_isAdjoint M T⟩ : (vanishingModule M).adjointable)).unique
    (vanishingOperator_isAdjoint M T)).symm

theorem vanishing_mem_compact_of_eq_zero {X : (vanishingModule M).V →L[𝕜] (vanishingModule M).V}
    (h : ∀ x t, (X x).val t = 0) : X ∈ (vanishingModule M).compactOperators := by
  have e : X = 0 := ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext (h x))
  rw [e]
  exact Submodule.zero_mem _

end Vanishing

section VanishingEquivariant

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {β : IsometricAction 𝕜 G B}
  (E : EquivariantHilbertModule.{w} β)

local notation "W" => sectionEquivariantModule E (J := I)

def vanishingAction (g : G) (x : vanishing E.hilbert) : vanishing E.hilbert :=
  ⟨(W).act g x.val, (mem_vanishing E.hilbert _).2 (by
    change E.act g (x.val 1) = 0
    rw [(mem_vanishing E.hilbert _).1 x.property, map_zero])⟩

abbrev vanishingEquivariant : EquivariantHilbertModule.{w} (sectionAction (J := I) β) where
  hilbert := vanishingModule E.hilbert
  act g :=
    { toLinearEquiv :=
        { toFun := vanishingAction E g
          invFun := vanishingAction E g⁻¹
          left_inv x := Subtype.ext (by
            change (W).act g⁻¹ ((W).act g x.val) = x.val
            rw [← (W).act_mul, inv_mul_cancel, (W).act_one])
          right_inv x := Subtype.ext ((W).act_inv g x.val)
          map_add' x y := Subtype.ext (((W).act g).map_add x.val y.val)
          map_smul' r x := Subtype.ext (((W).act g).map_smul r x.val) }
      norm_map' x := ((W).act g).norm_map x.val }
  act_one x := Subtype.ext ((W).act_one x.val)
  act_mul g h x := Subtype.ext ((W).act_mul g h x.val)
  act_right g x b := Subtype.ext ((W).act_right g x.val b)
  act_inner g x y := (W).act_inner g x.val y.val

instance [TopologicalSpace G] [E.StronglyContinuous] : (vanishingEquivariant E).StronglyContinuous where
  continuous_orbit x := by
    let f : C(G × I, E.hilbert.V) := ⟨fun p => E.act p.1 (x.val p.2),
      E.continuous_act.comp (continuous_fst.prodMk (x.val.continuous.comp continuous_snd))⟩
    have h : Continuous (fun g : G => (W).act g x.val) := f.curry.continuous
    exact h.subtype_mk _

end VanishingEquivariant

section Degenerate

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (c : KasparovCycle.{w} α β) (hc : c.Degenerate)

local notation "Φ" => vanishingAdj c.E.hilbert

include hc in
omit [CStarRing A] in
private theorem vanishingEquivariance_defect (g : G) (a : A) :
    ((vanishingEquivariant c.E).translateMap g (vanishingOperator c.E.hilbert c.operator.val) -
      vanishingOperator c.E.hilbert c.operator.val) *
      vanishingOperator c.E.hilbert (c.representation a) = 0 :=
  ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t =>
    DFunLike.congr_fun (hc.2.2.2 g a) (x.val t))

def degenerateCycle : KasparovCycle.{w} α (sectionAction (J := I) β) where
  E := vanishingEquivariant c.E
  countablyGenerated := vanishing_countablyGenerated c.E.hilbert c.countablyGenerated
  grading := (Φ) c.grading
  grading_star := (map_star (Φ) c.grading).symm.trans (congrArg (Φ) c.grading_star)
  grading_square := (map_mul (Φ) c.grading c.grading).symm.trans
    ((congrArg (Φ) c.grading_square).trans (map_one (Φ)))
  grading_equivariant g := Subtype.ext (ContinuousLinearMap.ext fun x =>
    Subtype.ext (ContinuousMap.ext fun t =>
      DFunLike.congr_fun (congrArg Subtype.val (c.grading_equivariant g)) (x.val t)))
  representation := (vanishingOperatorHom c.E.hilbert).toNonUnitalAlgHom.comp c.representation
  representation_star a x y := ContinuousMap.ext fun t => c.representation_star a (x.val t) (y.val t)
  representation_bound a :=
    (vanishingOperator_norm_le c.E.hilbert (c.representation a)).trans (c.representation_bound a)
  representation_even a := ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t =>
    DFunLike.congr_fun (c.representation_even a) (x.val t))
  representation_equivariant g a := ContinuousLinearMap.ext fun x =>
    Subtype.ext (ContinuousMap.ext fun t =>
      DFunLike.congr_fun (c.representation_equivariant g a) (x.val t))
  operator := (Φ) c.operator
  operator_odd := (map_mul (Φ) c.grading c.operator).symm.trans
    ((congrArg (Φ) c.operator_odd).trans ((map_neg (Φ) (c.operator * c.grading)).trans
      (congrArg Neg.neg (map_mul (Φ) c.operator c.grading))))
  compact_commutator a := by
    refine vanishing_mem_compact_of_eq_zero c.E.hilbert fun x t => ?_
    change c.operator.val (c.representation a (x.val t)) -
      c.representation a (c.operator.val (x.val t)) = 0
    rw [sub_eq_zero]
    exact DFunLike.congr_fun (hc.1 a) (x.val t)
  compact_square a := by
    refine vanishing_mem_compact_of_eq_zero c.E.hilbert fun x t => ?_
    exact DFunLike.congr_fun (hc.2.1 a) (x.val t)
  compact_adjoint a := by
    rw [← map_star (Φ)]
    refine vanishing_mem_compact_of_eq_zero c.E.hilbert fun x t => ?_
    exact DFunLike.congr_fun (hc.2.2.1 a) (x.val t)
  compact_equivariance g a := by
    change ((vanishingEquivariant c.E).translateMap g (vanishingOperator c.E.hilbert c.operator.val) -
      vanishingOperator c.E.hilbert c.operator.val) *
      vanishingOperator c.E.hilbert (c.representation a) ∈ (vanishingModule c.E.hilbert).compactOperators
    rw [vanishingEquivariance_defect c hc g a]
    exact Submodule.zero_mem _

omit [CStarRing A] in
theorem degenerateCycle_defect (g : G) (a : A) :
    ((degenerateCycle c hc).E.translateMap g (degenerateCycle c hc).operator.val -
      (degenerateCycle c hc).operator.val) * (degenerateCycle c hc).representation a = 0 :=
  vanishingEquivariance_defect c hc g a

def degenerateStart : KasparovFiberEvaluation (degenerateCycle c hc) 0 c where
  map := vanishingEval c.E.hilbert
  dense := (vanishingEval_surjective c.E.hilbert).denseRange
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

def degenerateFinish : KasparovFiberEvaluation (degenerateCycle c hc) 1 (zeroCycle.{w} α β) where
  map := 0
  dense := fun y => subset_closure ⟨0, @Subsingleton.elim PUnit.{w + 1} inferInstance _ y⟩
  right _ _ := @Subsingleton.elim PUnit.{w + 1} inferInstance _ _
  inner x y := by
    change (0 : B) = c.E.hilbert.inner (x.val 1) (y.val 1)
    rw [(mem_vanishing c.E.hilbert _).1 x.property, c.E.hilbert.inner_zero_left]
  action _ _ := @Subsingleton.elim PUnit.{w + 1} inferInstance _ _
  grading _ := @Subsingleton.elim PUnit.{w + 1} inferInstance _ _
  representation _ _ := @Subsingleton.elim PUnit.{w + 1} inferInstance _ _
  operator _ := @Subsingleton.elim PUnit.{w + 1} inferInstance _ _

variable [TopologicalSpace G]

def degenerateHomotopy (c : ContinuousKasparovCycle.{_, 0, _, _, w} α β) (hc : c.toKasparovCycle.Degenerate)
    [α.StronglyContinuous] [β.StronglyContinuous] :
    ContinuousKasparovHomotopy c (zeroCycleC.{w} α β) where
  pathCycle :=
    { toKasparovCycle := degenerateCycle c.toKasparovCycle hc
      continuous_domain := c.continuous_domain
      continuous_codomain := stronglyContinuous_sectionAction c
      continuous_module := by
        let : c.E.StronglyContinuous := c.continuous_module
        exact inferInstanceAs (vanishingEquivariant c.E).StronglyContinuous
      continuous_equivariance_defect a := continuous_const.congr fun g =>
        (degenerateCycle_defect c.toKasparovCycle hc g a).symm }
  start := degenerateStart c.toKasparovCycle hc
  finish := degenerateFinish c.toKasparovCycle hc

end Degenerate

section Rotation

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

def rotCos (t : I) : 𝕜 := ((Real.sqrt (1 - t.val) : ℝ) : 𝕜)

def rotSin (t : I) : 𝕜 := ((Real.sqrt t.val : ℝ) : 𝕜)

theorem rot_sum_squares (t : I) : rotCos (𝕜 := 𝕜) t * rotCos t + rotSin t * rotSin t = 1 := by
  unfold rotCos rotSin
  rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr t.2.2),
    Real.mul_self_sqrt t.2.1, ← RCLike.ofReal_add, sub_add_cancel, RCLike.ofReal_one]

theorem continuous_rotCos : Continuous (rotCos (𝕜 := 𝕜)) :=
  RCLike.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))

theorem continuous_rotSin : Continuous (rotSin (𝕜 := 𝕜)) :=
  RCLike.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)

def rotationOperator (S : c.E.hilbert.adjointable) (t : I) : c.E.hilbert.adjointable :=
  rotCos (𝕜 := 𝕜) t • c.operator + rotSin (𝕜 := 𝕜) t • S

omit [CStarRing A] in
theorem rotationOperator_zero (S : c.E.hilbert.adjointable) : rotationOperator c S 0 = c.operator := by
  simp [rotationOperator, rotCos, rotSin]

omit [CStarRing A] in
theorem rotationOperator_one (S : c.E.hilbert.adjointable) : rotationOperator c S 1 = S := by
  simp [rotationOperator, rotCos, rotSin]

omit [CStarRing A] in
theorem continuous_rotationOperator (S : c.E.hilbert.adjointable) :
    Continuous (rotationOperator c S) :=
  ((continuous_rotCos (𝕜 := 𝕜)).smul (continuous_const (y := c.operator))).add
    ((continuous_rotSin (𝕜 := 𝕜)).smul (continuous_const (y := S)))

private theorem star_linearCombination {D : Type*} [AddMonoid D] [StarAddMonoid D]
    [SMul 𝕜 D] [StarModule 𝕜 D] (u v : 𝕜) (F S : D)
    (hu : star u = u) (hv : star v = v) (hS : IsSelfAdjoint S) :
    star (u • F + v • S) = u • star F + v • S := by
  rw [star_add, star_smul, star_smul, hu, hv, hS.star_eq]

omit [CStarRing A] in
private theorem rotationOperator_compact_adjoint (S : c.E.hilbert.adjointable)
    (hS : IsSelfAdjoint S) (t : I) (a : A) :
    ((rotationOperator c S t).val - (star (rotationOperator c S t)).val) * c.representation a ∈
      c.E.hilbert.compactOperators := by
  let u := rotCos (𝕜 := 𝕜) t
  let v := rotSin (𝕜 := 𝕜) t
  let F := c.operator
  let R := rotationOperator c S t
  change (R.val - (star R).val) * c.representation a ∈ c.E.hilbert.compactOperators
  have hu : star u = u := by simp only [u, rotCos, RCLike.star_def, RCLike.conj_ofReal]
  have hv : star v = v := by simp only [v, rotSin, RCLike.star_def, RCLike.conj_ofReal]
  have hR : star R = u • star F + v • S := star_linearCombination u v F S hu hv hS
  have h : (R.val - (star R).val) * c.representation a =
      u • ((F.val - (star F).val) * c.representation a) := by
    rw [hR]
    change (u • F.val + v • S.val - (u • (star F).val + v • S.val)) * c.representation a = _
    rw [add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc]
  rw [h]
  exact c.E.hilbert.compactOperators.smul_mem u (c.compact_adjoint a)

omit [CStarRing A] in
theorem admissibleRotationOperator (S : c.E.hilbert.adjointable)
    (hOdd : c.grading * S = -(S * c.grading)) (hSelf : IsSelfAdjoint S) (hSq : S * S = 1)
    (hComm : ∀ a, S.val * c.representation a = c.representation a * S.val)
    (hEq : ∀ g, c.E.translateMap g S.val = S.val) (hAnti : c.operator * S + S * c.operator = 0)
    (t : I) : c.admissibleOperator (rotationOperator c S t) := by
  let F := c.operator
  let u := rotCos (𝕜 := 𝕜) t
  let v := rotSin (𝕜 := 𝕜) t
  let R : c.E.hilbert.adjointable := u • F + v • S
  have hTot : u * u + v * v = 1 := rot_sum_squares t
  have hAnti' : u • (v • (F * S)) + v • (u • (S * F)) = 0 := by
    rw [smul_smul, smul_smul, mul_comm v u, ← smul_add, hAnti, smul_zero]
  have hProduct : R * R = (u * u) • (F * F) + (v * v) • (1 : c.E.hilbert.adjointable) := calc
    _ = (u * u) • (F * F) + (v * v) • (S * S) + (u • (v • (F * S)) + v • (u • (S * F))) := by
      simp only [R, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        mul_comm v u]
      abel
    _ = _ := by rw [hAnti', hSq, add_zero]
  have hSquare : R * R - 1 = (u * u) • (F * F - 1) := by
    have hOne : (u * u) • (1 : c.E.hilbert.adjointable) + (v * v) • (1 : c.E.hilbert.adjointable) = 1 := by
      rw [← add_smul, hTot, one_smul]
    calc
      _ = ((u * u) • (F * F) + (v * v) • (1 : c.E.hilbert.adjointable)) -
          ((u * u) • (1 : c.E.hilbert.adjointable) + (v * v) • (1 : c.E.hilbert.adjointable)) :=
        congrArg₂ (· - ·) hProduct hOne.symm
      _ = _ := by rw [smul_sub]; abel
  refine ⟨?_, fun a => ?_, fun a => ?_, rotationOperator_compact_adjoint c S hSelf t, fun g a => ?_⟩
  · change c.grading * R = -(R * c.grading)
    dsimp only [R]
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      c.operator_odd, hOdd]
    simp only [smul_neg, neg_add]
    rfl
  · have h : R.val * c.representation a - c.representation a * R.val =
        u • (F.val * c.representation a - c.representation a * F.val) := by
      change (u • F.val + v • S.val) * c.representation a -
        c.representation a * (u • F.val + v • S.val) = _
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, hComm a]
      abel
    exact h.symm ▸ c.E.hilbert.compactOperators.smul_mem u (c.compact_commutator a)
  · have h : (R.val * R.val - 1) * c.representation a =
        (u * u) • ((F.val * F.val - 1) * c.representation a) := by
      have he := congrArg (fun U : c.E.hilbert.adjointable => U.val) hSquare
      change R.val * R.val - 1 = (u * u) • (F.val * F.val - 1) at he
      rw [he, smul_mul_assoc]
    exact h.symm ▸ c.E.hilbert.compactOperators.smul_mem (u * u) (c.compact_square a)
  · have h : (c.E.translateMap g R.val - R.val) * c.representation a =
        u • ((c.E.translateMap g F.val - F.val) * c.representation a) := by
      change (c.E.translateMap g (u • F.val + v • S.val) - (u • F.val + v • S.val)) *
        c.representation a = _
      rw [map_add, map_smul, map_smul, hEq, add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc]
    exact h.symm ▸ c.E.hilbert.compactOperators.smul_mem u (c.compact_equivariance g a)

def rotationPath (S : c.E.hilbert.adjointable)
    (hOdd : c.grading * S = -(S * c.grading)) (hSelf : IsSelfAdjoint S) (hSq : S * S = 1)
    (hComm : ∀ a, S.val * c.representation a = c.representation a * S.val)
    (hEq : ∀ g, c.E.translateMap g S.val = S.val) (hAnti : c.operator * S + S * c.operator = 0) :
    Path c.operatorPoint ⟨S, (rotationOperator_one c S) ▸
      admissibleRotationOperator c S hOdd hSelf hSq hComm hEq hAnti 1⟩ where
  toContinuousMap :=
    ⟨fun t => ⟨rotationOperator c S t, admissibleRotationOperator c S hOdd hSelf hSq hComm hEq hAnti t⟩,
      (continuous_rotationOperator c S).subtype_mk _⟩
  source' := Subtype.ext (rotationOperator_zero c S)
  target' := Subtype.ext (rotationOperator_one c S)

end Rotation

section RotationHomotopy

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)

omit [CStarRing A] in
theorem exists_rotationHomotopy (S : c.E.hilbert.adjointable)
    (hOdd : c.grading * S = -(S * c.grading)) (hSelf : IsSelfAdjoint S) (hSq : S * S = 1)
    (hComm : ∀ a, S.val * c.representation a = c.representation a * S.val)
    (hEq : ∀ g, c.E.translateMap g S.val = S.val) (hAnti : c.operator * S + S * c.operator = 0) :
    ∃ d : ContinuousKasparovCycle α β,
      Nonempty (ContinuousKasparovHomotopy c d) ∧ d.toKasparovCycle.Degenerate := by
  let p := rotationPath c.toKasparovCycle S hOdd hSelf hSq hComm hEq hAnti
  have hJoint (a : A) : Continuous fun q : G × I =>
      (c.E.translateMap q.1 (p q.2).val.val - (p q.2).val.val) * c.representation a := by
    refine (((continuous_rotCos (𝕜 := 𝕜)).comp continuous_snd).smul
      ((c.continuous_equivariance_defect a).comp continuous_fst)).congr ?_
    intro q
    change rotCos (𝕜 := 𝕜) q.2 • ((c.E.translateMap q.1 c.operator.val - c.operator.val) * c.representation a) =
      (c.E.translateMap q.1 (rotCos (𝕜 := 𝕜) q.2 • c.operator.val + rotSin (𝕜 := 𝕜) q.2 • S.val) -
        (rotCos (𝕜 := 𝕜) q.2 • c.operator.val + rotSin (𝕜 := 𝕜) q.2 • S.val)) * c.representation a
    rw [map_add, map_smul, map_smul, hEq, add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc]
  let P := realizeContinuousOperatorPath c p hJoint
  let d : ContinuousKasparovCycle α β :=
    { toKasparovCycle := c.toKasparovCycle.ofOperator (p 1)
      continuous_domain := c.continuous_domain
      continuous_codomain := c.continuous_codomain
      continuous_module := c.continuous_module
      continuous_equivariance_defect := fun a =>
        ((hJoint a).comp (continuous_id.prodMk continuous_const)).congr (fun _ => rfl) }
  have h₀ : KasparovFiberEvaluation P.toKasparovCycle 0 c.toKasparovCycle := by
    have h := realizeOperatorEvaluation c.toKasparovCycle p 0
    rw [p.source, KasparovCycle.ofOperator_operatorPoint] at h
    exact h
  have h₁ : KasparovFiberEvaluation P.toKasparovCycle 1 d.toKasparovCycle :=
    realizeOperatorEvaluation c.toKasparovCycle p 1
  have hOp : (p 1).val = S := congrArg Subtype.val p.target
  refine ⟨d, ⟨⟨P, h₀, h₁⟩⟩, fun a => ?_, fun a => ?_, fun a => ?_, fun g a => ?_⟩
  · change (p 1).val.val * c.representation a = c.representation a * (p 1).val.val
    rw [hOp, hComm]
  · change (((p 1).val * (p 1).val).val - 1) * c.representation a = 0
    rw [hOp, hSq]
    simp
  · change ((p 1).val.val - (star (p 1).val).val) * c.representation a = 0
    rw [hOp, hSelf.star_eq, sub_self, zero_mul]
  · change (c.E.translateMap g (p 1).val.val - (p 1).val.val) * c.representation a = 0
    rw [hOp, hEq, sub_self, zero_mul]

omit [CStarRing A] in
theorem exists_oppositeSum_degenerate :
    ∃ e : ContinuousKasparovCycle α β,
      Nonempty (ContinuousKasparovHomotopy (sumCycleC c c.opposite) e) ∧
        e.toKasparovCycle.Degenerate := by
  let D := sumCycleC c c.opposite
  let U : D.E.hilbert.adjointable := swapAdj c.E.hilbert
  have hOdd : D.grading * U = -(U * D.grading) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    apply SumSpace.ext
    · change c.grading.val z.2 = -(-c.grading.val z.2)
      rw [neg_neg]
    · rfl
  have hSelf : IsSelfAdjoint U := swapAdj_star c.E.hilbert
  have hSq : U * U = 1 := swapAdj_square c.E.hilbert
  have hComm (a : A) : U.val * D.representation a = D.representation a * U.val :=
    ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  have hEq (g : G) : D.E.translateMap g U.val = U.val :=
    ContinuousLinearMap.ext fun z => SumSpace.ext (c.E.act_inv g z.2) (c.E.act_inv g z.1)
  have hAnti : D.operator * U + U * D.operator = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    apply SumSpace.ext
    · change c.operator.val z.2 + -c.operator.val z.2 = 0
      exact add_neg_cancel _
    · change -c.operator.val z.1 + c.operator.val z.1 = 0
      exact neg_add_cancel _
  exact exists_rotationHomotopy D U hOdd hSelf hSq hComm hEq hAnti

end RotationHomotopy

end Bost.KK.Group
