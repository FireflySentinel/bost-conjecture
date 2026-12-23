module

public import Bost.KK.Uniqueness.LocalQuotient
public import Bost.LocallyCompact.CompactMultiplierContinuity
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public noncomputable section

open ContinuousLinearMap Filter Set
open scoped Topology unitInterval

namespace Bost.KK.Uniqueness

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "K" => c.E.hilbert.compactOperators
local notation "L" => (c.E.hilbert.V →L[𝕜] c.E.hilbert.V)

local instance : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]


def localDefect (T : D) (a : A) (g : G) : L :=
  (c.E.translateMap g T.val - T.val) * c.representation a

def IsLocallyEquivariant (T : D) : Prop :=
  ∀ a, (∀ g, localDefect c T a g ∈ K) ∧ Continuous (localDefect c T a)

omit [IsTopologicalGroup G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem localDefect_dist_le (a : A) (g : G) (T S : D) :
    dist (localDefect c T a g) (localDefect c S a g) ≤
      (2 * ‖c.representation a‖) * dist T S := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : localDefect c T a g - localDefect c S a g = localDefect c (T-S) a g := by
    unfold localDefect
    change (c.E.translateMap g T.val - T.val) * c.representation a -
      (c.E.translateMap g S.val - S.val) * c.representation a =
      (c.E.translateMap g (T.val-S.val)-(T.val-S.val)) * c.representation a
    simp only [map_sub, sub_mul]
    abel
  rw [he]
  unfold localDefect
  calc _ ≤ ‖c.E.translateMap g (T - S).val - (T - S).val‖ * ‖c.representation a‖ := norm_mul_le _ _
    _ ≤ (2 * ‖T - S‖) * ‖c.representation a‖ :=
      mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (by rw [two_mul]; exact add_le_add (c.E.norm_translateMap_apply_le g _) le_rfl)) (norm_nonneg _)
    _ = _ := by ring

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
private theorem continuous_translate_mul_compact_prod (T : D) :
    Continuous (fun p : G × K => c.E.translateMap p.1 T.val * p.2.val) := by
  let : c.E.StronglyContinuous := c.continuous_module
  apply continuous_prod_of_continuous_lipschitzWith' _ ‖T‖₊
  · intro g
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    change dist (c.E.translateMap g T.val * a.val) (c.E.translateMap g T.val * b.val) ≤ ‖T‖ * dist a b
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (c.E.norm_translateMap_apply_le g T.val) (norm_nonneg _))
  · intro a
    exact (M).continuous_compact_mul_left (fun g => c.E.translate g T) (norm_nonneg T)
      (fun g => c.E.norm_translateMap_apply_le g T.val) (c.E.continuous_translate_apply T.val) a.property

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem continuous_translate_mul_compact (T : D) (k : G → L)
    (hK : ∀ g, k g ∈ K) (hk : Continuous k) :
    Continuous fun g => c.E.translateMap g T.val * k g := by
  have h := (continuous_translate_mul_compact_prod c T).comp (continuous_id.prodMk (hk.subtype_mk hK))
  exact h.congr fun _ => rfl

omit [IsTopologicalGroup G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem localDefect_mul (T S : D) (a : A) (g : G) :
    localDefect c (T*S) a g =
      c.E.translateMap g T.val * localDefect c S a g +
      (c.E.translateMap g T.val - T.val) * (S.val*c.representation a-c.representation a*S.val) +
      localDefect c T a g * S.val := by
  unfold localDefect
  change (c.E.translateMap g (T.val*S.val)-T.val*S.val)*c.representation a = _
  rw [c.E.translateMap_mul]
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem locallyEquivariant_mul {T S : D} (hT : IsLocallyEquivariant c T) (hS : IsLocallyEquivariant c S)
    (hSp : S ∈ pseudolocal c.toKasparovCycle) : IsLocallyEquivariant c (T*S) := by
  intro a
  have hcomm : S.val*c.representation a-c.representation a*S.val ∈ K := hSp a
  refine ⟨fun g => ?_, ?_⟩
  · rw [localDefect_mul]
    exact (K).add_mem ((K).add_mem ((M).adjointable_mul_mem_compact (c.E.translate g T) ((hS a).1 g))
      ((M).adjointable_mul_mem_compact (c.E.translate g T-T) hcomm))
      ((M).mul_adjointable_mem_compact S ((hT a).1 g))
  · have h₁ := continuous_translate_mul_compact c T (localDefect c S a) (hS a).1 (hS a).2
    have h₂ := continuous_translate_mul_compact c T (fun _ => S.val*c.representation a-c.representation a*S.val)
      (fun _ => hcomm) continuous_const
    have h₃ : Continuous fun g : G =>
        (c.E.translateMap g T.val-T.val)*(S.val*c.representation a-c.representation a*S.val) := by
      have he (g : G) : (c.E.translateMap g T.val-T.val)*(S.val*c.representation a-c.representation a*S.val) =
          c.E.translateMap g T.val*(S.val*c.representation a-c.representation a*S.val) -
            T.val*(S.val*c.representation a-c.representation a*S.val) := sub_mul _ _ _
      exact (h₂.sub continuous_const).congr (fun g => (he g).symm)
    exact ((h₁.add h₃).add ((hT a).2.mul continuous_const)).congr (fun g => (localDefect_mul c T S a g).symm)

omit [IsTopologicalGroup G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem localDefect_add (T S : D) (a : A) (g : G) :
    localDefect c (T+S) a g = localDefect c T a g + localDefect c S a g := by
  unfold localDefect
  change (c.E.translateMap g (T.val+S.val)-(T.val+S.val))*c.representation a = _
  simp only [map_add, sub_mul, add_mul]
  abel

omit [IsTopologicalGroup G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem localDefect_algebraMap (r : ℝ) (a : A) (g : G) :
    localDefect c (algebraMap ℝ D r) a g = 0 := by
  have h : (algebraMap ℝ D r).val = (r : 𝕜) • (1 : L) := by
    change (algebraMap 𝕜 D (algebraMap ℝ 𝕜 r)).val = _
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have h1 : c.E.translateMap g (1 : L) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change c.E.act g (c.E.act g⁻¹ x) = x
    exact c.E.act_inv g x
  rw [localDefect, h, map_smul, h1, sub_self, zero_mul]

def equivariantPseudolocal : Subalgebra ℝ D where
  carrier := {T | T ∈ pseudolocal c.toKasparovCycle ∧ IsLocallyEquivariant c T}
  add_mem' hT hS := by
    refine ⟨(pseudolocal c.toKasparovCycle).add_mem hT.1 hS.1, fun a => ⟨fun g => ?_, ?_⟩⟩
    · rw [localDefect_add]
      exact (K).add_mem ((hT.2 a).1 g) ((hS.2 a).1 g)
    · exact ((hT.2 a).2.add (hS.2 a).2).congr fun g => (localDefect_add c _ _ a g).symm
  mul_mem' hT hS := ⟨(pseudolocal c.toKasparovCycle).mul_mem hT.1 hS.1,
    locallyEquivariant_mul c hT.2 hS.2 hS.1⟩
  algebraMap_mem' r := by
    refine ⟨(pseudolocal c.toKasparovCycle).algebraMap_mem r, fun a => ⟨fun g => ?_, ?_⟩⟩
    · rw [localDefect_algebraMap]
      exact (K).zero_mem
    · exact continuous_const.congr fun g => (localDefect_algebraMap c r a g).symm

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem mem_equivariantPseudolocal (T : D) :
    T ∈ equivariantPseudolocal c ↔ T ∈ pseudolocal c.toKasparovCycle ∧ IsLocallyEquivariant c T :=
  Iff.rfl

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem isClosed_equivariantPseudolocal : IsClosed (equivariantPseudolocal c : Set D) := by
  apply isSeqClosed_iff_isClosed.mp
  intro T S hT hS
  refine ⟨(isClosed_pseudolocal c.toKasparovCycle).mem_of_tendsto hS
    (Eventually.of_forall fun n => (hT n).1), fun a => ⟨fun g => ?_, ?_⟩⟩
  · have hcont : Continuous fun U : D => localDefect c U a g := by
      unfold localDefect
      exact ((((c.E.translateMap g).continuous.comp continuous_subtype_val).sub continuous_subtype_val).mul continuous_const)
    exact (M).isClosed_compactOperators.mem_of_tendsto (hcont.continuousAt.tendsto.comp hS)
      (Eventually.of_forall fun n => ((hT n).2 a).1 g)
  · have hu : TendstoUniformly (fun n => localDefect c (T n) a) (localDefect c S a) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      let C := 2 * ‖c.representation a‖
      have hC : 0 ≤ C := by dsimp [C]; positivity
      filter_upwards [Metric.tendsto_nhds.mp hS (ε/(C+1)) (by positivity)] with n hn g
      refine (localDefect_dist_le c a g S (T n)).trans_lt ?_
      rw [dist_comm S (T n)]
      have h := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) (dist_nonneg (x := T n) (y := S))
      calc C * dist (T n) S ≤ (C+1) * dist (T n) S := h
        _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hn
    exact hu.continuous (Eventually.of_forall fun n => ((hT n).2 a).2).frequently

instance equivariantPseudolocalNormedAlgebra : NormedAlgebra ℝ (equivariantPseudolocal c) :=
  inferInstance

instance equivariantPseudolocalComplete : CompleteSpace (equivariantPseudolocal c) :=
  (isClosed_equivariantPseudolocal c).completeSpace_coe

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem operator_mem_equivariantPseudolocal : c.operator ∈ equivariantPseudolocal c :=
  ⟨fun a => c.compact_commutator a, fun a => ⟨fun g => c.compact_equivariance g a,
    c.continuous_equivariance_defect a⟩⟩

omit [IsTopologicalGroup G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
private theorem localDefect_eq_sub (T : D) (a : A) (g : G) :
    c.E.translateMap g (T.val*c.representation (α g⁻¹ a)) - T.val*c.representation a =
      localDefect c T a g := by
  rw [localDefect, sub_mul, c.E.translateMap_mul, c.representation_equivariant,
    ← α.mul_apply, mul_inv_cancel, α.one_apply]

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
private theorem continuous_representation_orbit (T : D) (a : A)
    (h : ∀ b, T.val*c.representation b ∈ K) :
    Continuous fun g : G => (⟨T.val*c.representation (α g⁻¹ a), h (α g⁻¹ a)⟩ : K) := by
  let : α.StronglyContinuous := c.continuous_domain
  apply Continuous.subtype_mk
  exact continuous_const.mul ((AddMonoidHomClass.continuous_of_bound c.representation 1
    (fun b => by rw [one_mul]; exact c.representation_bound b)).comp
      ((IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp continuous_inv))

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
private theorem continuous_localDefect_of_compact (T : D) (a : A)
    (h : ∀ b, T.val*c.representation b ∈ K) : Continuous (localDefect c T a) := by
  let : c.E.StronglyContinuous := c.continuous_module
  have hg := c.E.continuous_translate_compact_uncurry.comp
    (continuous_id.prodMk (continuous_representation_orbit c T a h))
  have hg' : Continuous fun g : G => c.E.translateMap g (T.val*c.representation (α g⁻¹ a)) :=
    hg.congr fun _ => rfl
  have hs := hg'.sub (continuous_const (y := T.val*c.representation a))
  exact hs.congr fun g => localDefect_eq_sub c T a g

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem locallyCompact_mem_equivariantPseudolocal (T : pseudolocal c.toKasparovCycle)
    (hT : T ∈ (locallyCompactIdeal c.toKasparovCycle).ideal) : T.val ∈ equivariantPseudolocal c := by
  let : c.E.StronglyContinuous := c.continuous_module
  let : α.StronglyContinuous := c.continuous_domain
  have h := (mem_locallyCompactIdeal c.toKasparovCycle T).mp hT
  refine ⟨T.property, fun a => ⟨fun g => ?_, ?_⟩⟩
  · have hg : c.E.translateMap g (T.val.val*c.representation (α g⁻¹ a)) =
        c.E.translateMap g T.val.val*c.representation a := by
      rw [c.E.translateMap_mul, c.representation_equivariant, ← α.mul_apply, mul_inv_cancel, α.one_apply]
    have hk := c.E.translate_mem_compact g ((h (α g⁻¹ a)).1)
    change c.E.translateMap g (T.val.val*c.representation (α g⁻¹ a)) ∈ K at hk
    rw [hg] at hk
    rw [localDefect, sub_mul]
    exact (K).sub_mem hk ((h a).1)
  · exact continuous_localDefect_of_compact c T.val a fun b => (h b).1

def equivariantToPseudolocal : equivariantPseudolocal c →ₐ[ℝ] pseudolocal c.toKasparovCycle where
  toFun T := ⟨T.val, T.property.1⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  commutes' _ := Subtype.ext rfl

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
@[simp] theorem norm_equivariantToPseudolocal (T : equivariantPseudolocal c) :
    ‖equivariantToPseudolocal c T‖ = ‖T‖ := rfl

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem continuous_equivariantToPseudolocal : Continuous (equivariantToPseudolocal c) :=
  continuous_subtype_val.subtype_mk _

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem continuous_defect_path (f : C(I, equivariantPseudolocal c)) (a : A) :
    Continuous fun z : G × I => localDefect c (f z.2).val a z.1 := by
  let q : I → D := fun t => (f t).val
  have hq : Continuous q := continuous_subtype_val.comp f.continuous
  change Continuous fun z : G × I => localDefect c (q z.2) a z.1
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  let C := 2 * ‖c.representation a‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq' : Continuous fun z : G × I => q z.2 := hq.comp continuous_snd
  have hcont : Continuous fun z : G × I => localDefect c (q p.2) a z.1 :=
    ((f p.2).property.2 a).2.comp continuous_fst
  have hδ : 0 < ε / (2 * (C+1)) := by positivity
  filter_upwards [Metric.continuousAt_iff'.mp (hq'.continuousAt (x := p)) _ hδ,
    Metric.continuousAt_iff'.mp (hcont.continuousAt (x := p)) _ (half_pos hε)] with z hz hs
  have hn : C * dist (q z.2) (q p.2) < ε / 2 := by
    calc C * dist (q z.2) (q p.2) ≤ (C+1) * dist (q z.2) (q p.2) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ε / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2*(C+1))).mp hz
        linarith
  have h₁ := localDefect_dist_le c a z.1 (q z.2) (q p.2)
  have h₂ := dist_triangle (localDefect c (q z.2) a z.1) (localDefect c (q p.2) a z.1) (localDefect c (q p.2) a p.1)
  exact h₂.trans_lt ((add_lt_add (h₁.trans_lt hn) hs).trans_eq (add_halves ε))

end Bost.KK.Uniqueness
