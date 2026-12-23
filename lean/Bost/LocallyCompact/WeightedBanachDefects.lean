module

public import Bost.LocallyCompact.HaarPairedCovariant
public import Bost.LocallyCompact.BanachPairCompactAction

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Topology
open Bost.Analytic BanachPair

namespace Bost.LocallyCompact.WeightedPairedCovariance

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {L : ContinuousLength G}
    {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E)

def sourceOperator (a : A) : E.Operator := (P.left a, P.right.representation a)

private def sourceOperatorCLM : A →L[𝕜] E.Operator := P.left.prod P.right.representationCLM

theorem sourceOperator_norm_le (a : A) : ‖P.sourceOperator a‖ ≤ ‖a‖ := by
  change max ‖P.left a‖ ‖P.right.representation a‖ ≤ _
  exact max_le (P.left_bound a) (P.right.representation_bound a)

private theorem action_cancel {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (U : WeightedAction (𝕜 := 𝕜) L V) (g : G) (x : V) : U.action g (U.action g⁻¹ x) = x := by
  change (U.action g * U.action g⁻¹) x = x
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

theorem translate_compose (g : G) (T S : E.Operator) :
    P.group.translate g (composeOperator T S) = composeOperator (P.group.translate g T) (P.group.translate g S) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · simp only [WeightedBanachPairAction.translate_left, composeOperator, mul_apply_eq_comp]
    rw [show P.group.leftAction.action g⁻¹ (P.group.leftAction.action g _) = _ from by
      simpa only [inv_inv] using action_cancel P.group.leftAction g⁻¹ _]
  · simp only [WeightedBanachPairAction.translate_right, composeOperator, mul_apply_eq_comp]
    rw [show P.group.rightAction.action g⁻¹ (P.group.rightAction.action g _) = _ from by
      simpa only [inv_inv] using action_cancel P.group.rightAction g⁻¹ _]

theorem translate_sourceOperator (g : G) (a : A) :
    P.group.translate g (P.sourceOperator a) = P.sourceOperator (α g a) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · simp only [WeightedBanachPairAction.translate_left, sourceOperator, P.left_covariance,
      action_cancel P.group.leftAction]
  · simp only [WeightedBanachPairAction.translate_right, sourceOperator, ← P.right_group,
      P.right.covariant, action_cancel P.right.action]

structure HasCompactDefects (T : E.Operator) : Prop where
  commutator (a : A) : composeOperator T (P.sourceOperator a) - composeOperator (P.sourceOperator a) T ∈ E.compactOperators
  localizedConjugate (g : G) (a : A) :
    composeOperator (P.group.translate g T - T) (P.sourceOperator a) ∈ E.compactOperators
  continuous_localizedConjugate (a : A) :
    Continuous fun g => composeOperator (P.group.translate g T - T) (P.sourceOperator a)

def twistedCommutator (T : E.Operator) (g : G) (a : A) : E.Operator :=
  composeOperator T (P.sourceOperator a) - composeOperator (P.sourceOperator a) (P.group.translate g T)

theorem twistedCommutator_decompose (T : E.Operator) (g : G) (a : A) :
    P.twistedCommutator T g a =
      P.group.translate g (composeOperator T (P.sourceOperator (α g⁻¹ a)) -
        composeOperator (P.sourceOperator (α g⁻¹ a)) T) -
          composeOperator (P.group.translate g T - T) (P.sourceOperator a) := by
  rw [twistedCommutator, map_sub, P.translate_compose, P.translate_compose, P.translate_sourceOperator,
    ← α.mul_apply, mul_inv_cancel, α.one_apply]
  have he (X Y Z : E.Operator) : composeOperator (X - Y) Z = composeOperator X Z - composeOperator Y Z := by
    apply Prod.ext
    · exact mul_sub _ _ _
    · exact sub_mul _ _ _
  rw [he]
  abel

theorem twistedCommutator_mem_compact {T : E.Operator} (hT : P.HasCompactDefects T) (g : G) (a : A) :
    P.twistedCommutator T g a ∈ E.compactOperators := by
  rw [P.twistedCommutator_decompose]
  exact E.compactOperators.sub_mem (P.group.translate_mem_compact g (hT.commutator (α g⁻¹ a)))
    (hT.localizedConjugate g a)

theorem twistedCommutator_norm_le (T : E.Operator) (g : G) (a : A) :
    ‖P.twistedCommutator T g a‖ ≤ (1 + L.weight g ^ 2) * ‖T‖ * ‖a‖ := by
  have h₁ := (composeOperator_norm_le T (P.sourceOperator a)).trans
    (mul_le_mul_of_nonneg_left (P.sourceOperator_norm_le a) (norm_nonneg _))
  have h₂ := (composeOperator_norm_le (P.sourceOperator a) (P.group.translate g T)).trans
    (mul_le_mul (P.sourceOperator_norm_le a) (P.group.translate_norm_le g T) (norm_nonneg _) (norm_nonneg _))
  calc
    ‖P.twistedCommutator T g a‖ ≤ ‖composeOperator T (P.sourceOperator a)‖ +
        ‖composeOperator (P.sourceOperator a) (P.group.translate g T)‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖a‖ + ‖a‖ * (L.weight g ^ 2 * ‖T‖) := add_le_add h₁ h₂
    _ = _ := by ring

private def twistedCommutatorCLM (T : E.Operator) (g : G) : A →L[𝕜] E.Operator :=
  ((composeOperatorLeft T) - (composeOperatorRight (P.group.translate g T))).comp P.sourceOperatorCLM

variable [IsTopologicalGroup G] [α.StronglyContinuous]

theorem continuous_twistedCommutator {T : E.Operator} (hT : P.HasCompactDefects T) (a : A) :
    Continuous fun g => P.twistedCommutator T g a := by
  let F : A →L[𝕜] E.Operator := ((composeOperatorLeft T) - (composeOperatorRight T)).comp P.sourceOperatorCLM
  have hf : Continuous fun g => F (α g⁻¹ a) := F.continuous.comp
    (α.continuous_uncurry.comp (continuous_inv.prodMk continuous_const))
  let f (g : G) : E.compactOperators := ⟨F (α g⁻¹ a), hT.commutator (α g⁻¹ a)⟩
  have hf' : Continuous f := hf.subtype_mk _
  have h := P.group.continuous_translate_compact_uncurry.comp (continuous_id.prodMk hf')
  refine (h.sub (hT.continuous_localizedConjugate a)).congr ?_
  intro g
  exact (P.twistedCommutator_decompose T g a).symm

theorem continuous_twistedCommutator_uncurry {T : E.Operator} (hT : P.HasCompactDefects T) :
    Continuous fun z : G × A => P.twistedCommutator T z.1 z.2 := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hw : ContinuousAt (fun z : G × A => (1 + L.weight z.1 ^ 2) * ‖T‖) p :=
    ((continuous_const.add (((Real.continuous_exp.comp L.continuous_toFun).pow 2).comp continuous_fst)).mul
      continuous_const).continuousAt
  have hn : Tendsto (fun z : G × A => ‖z.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun z : G × A => ‖z.2 - p.2‖) := (continuous_snd.sub continuous_const).norm
    simpa only [sub_self, norm_zero] using (hc.continuousAt (x := p)).tendsto
  have hb : Tendsto (fun z : G × A => (1 + L.weight z.1 ^ 2) * ‖T‖ * ‖z.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    simpa only [mul_zero] using hw.tendsto.mul hn
  have hzero : Tendsto (fun z : G × A => P.twistedCommutator T z.1 (z.2 - p.2)) (𝓝 p) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun z => P.twistedCommutator_norm_le T z.1 _) hb)
  have ho := ((P.continuous_twistedCommutator hT p.2).comp continuous_fst).continuousAt (x := p)
  have he (z : G × A) : P.twistedCommutator T z.1 (z.2 - p.2) + P.twistedCommutator T z.1 p.2 =
      P.twistedCommutator T z.1 z.2 := by
    change P.twistedCommutatorCLM T z.1 (z.2 - p.2) + P.twistedCommutatorCLM T z.1 p.2 = _
    rw [← map_add, sub_add_cancel]
    rfl
  change Tendsto (fun z : G × A => P.twistedCommutator T z.1 z.2) (𝓝 p)
    (𝓝 (P.twistedCommutator T p.1 p.2))
  simpa only [Function.comp_apply, he, zero_add] using hzero.add ho.tendsto

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]

omit [IsScalarTower ℝ 𝕜 A] in
theorem integrable_compact_twistedCommutator {T : E.Operator} (hT : P.HasCompactDefects T) {f : G → A}
    (hf : AEStronglyMeasurable f μ) (hfw : Integrable (weightedRepresentative (L.scale 2 (by norm_num)) f) μ) :
    Integrable (fun g => (⟨P.twistedCommutator T g (f g), P.twistedCommutator_mem_compact hT g (f g)⟩ :
      E.compactOperators)) μ := by
  let c (z : G × A) : E.compactOperators := ⟨P.twistedCommutator T z.1 z.2, P.twistedCommutator_mem_compact hT z.1 z.2⟩
  have hc : Continuous c := (P.continuous_twistedCommutator_uncurry hT).subtype_mk
    (fun z => P.twistedCommutator_mem_compact hT z.1 z.2)
  have hg : AEStronglyMeasurable (fun g : G => (g, f g)) μ :=
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : G → G) μ).prodMk hf
  change Integrable (fun g => c (g, f g)) μ
  refine (hfw.norm.const_mul (2 * ‖T‖)).mono'
    (hc.comp_aestronglyMeasurable hg) (ae_of_all _ fun g => ?_)
  have hW : (L.scale 2 (by norm_num)).weight g = L.weight g ^ 2 := by
    change Real.exp (2 * L g) = (Real.exp (L g)) ^ 2
    rw [two_mul, Real.exp_add, pow_two]
  have hW₁ : 1 ≤ L.weight g ^ 2 := by
    rw [← hW]
    exact Real.one_le_exp_iff.mpr ((L.scale 2 (by norm_num)).nonneg g)
  change ‖P.twistedCommutator T g (f g)‖ ≤ 2 * ‖T‖ * ‖(L.scale 2 (by norm_num)).weight g • f g‖
  rw [norm_smul, Real.norm_eq_abs, hW, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (1 + L.weight g ^ 2) * ‖T‖ * ‖f g‖ := P.twistedCommutator_norm_le T g (f g)
    _ ≤ (2 * L.weight g ^ 2) * ‖T‖ * ‖f g‖ := by gcongr; linarith
    _ = _ := by ring

omit [IsScalarTower ℝ 𝕜 A] in
theorem integrable_weightedCompactCommutator
    (M : ContinuousLength G) {T : E.Operator} (hT : P.HasCompactDefects T) {f : G → A}
    (hf : AEStronglyMeasurable f μ)
    (hw : Integrable (weightedRepresentative (M.add (L.scale 3 (by norm_num))) f) μ) :
    Integrable (fun g => algebraMap ℝ 𝕜 ((M.add L).weight g) •
      (⟨P.twistedCommutator T g (f g), P.twistedCommutator_mem_compact hT g (f g)⟩ : E.compactOperators)) μ := by
  let c (z : G × A) : E.compactOperators := ⟨P.twistedCommutator T z.1 z.2, P.twistedCommutator_mem_compact hT z.1 z.2⟩
  have hc : Continuous c := (P.continuous_twistedCommutator_uncurry hT).subtype_mk _
  have hg : AEStronglyMeasurable (fun g : G => (g, f g)) μ :=
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : G → G) μ).prodMk hf
  have hM : Continuous (fun g => algebraMap ℝ 𝕜 ((M.add L).weight g)) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp (Real.continuous_exp.comp (M.add L).continuous_toFun)
  change Integrable (fun g => algebraMap ℝ 𝕜 ((M.add L).weight g) • c (g, f g)) μ
  refine (hw.norm.const_mul (2 * ‖T‖)).mono'
    (hM.aestronglyMeasurable.smul (hc.comp_aestronglyMeasurable hg)) (ae_of_all _ fun g => ?_)
  have h3 : (L.scale 3 (by norm_num)).weight g = L.weight g ^ 3 := by
    change Real.exp (3 * L g) = (Real.exp (L g)) ^ 3
    rw [show (3 : ℝ) * L g = L g + (L g + L g) by ring, Real.exp_add, Real.exp_add]
    ring
  have h1 : 1 ≤ L.weight g := Real.one_le_exp_iff.mpr (L.nonneg g)
  have hL : 1 ≤ L.weight g ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1 2
  have hp : ∀ N : ContinuousLength G, 0 ≤ N.weight g := fun N => (Real.exp_pos (N g)).le
  change ‖algebraMap ℝ 𝕜 ((M.add L).weight g) • c (g, f g)‖ ≤
    2 * ‖T‖ * ‖(M.add (L.scale 3 (by norm_num))).weight g • f g‖
  rw [norm_smul, norm_smul, (algebraMap_isometry ℝ 𝕜).norm_map_of_map_zero (map_zero _),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp _), abs_of_nonneg (hp _)]
  rw [ContinuousLength.weight_add, ContinuousLength.weight_add, h3]
  change (M.weight g * L.weight g) * ‖P.twistedCommutator T g (f g)‖ ≤
    2 * ‖T‖ * ((M.weight g * L.weight g ^ 3) * ‖f g‖)
  calc
    _ ≤ (M.weight g * L.weight g) * ((1 + L.weight g ^ 2) * ‖T‖ * ‖f g‖) :=
      mul_le_mul_of_nonneg_left (P.twistedCommutator_norm_le T g (f g)) (mul_nonneg (hp M) (hp L))
    _ ≤ (M.weight g * L.weight g) * ((2 * L.weight g ^ 2) * ‖T‖ * ‖f g‖) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp M) (hp L))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

section CrossedProduct

variable [IsMulLeftInvariant μ] [SFinite μ] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

def unweightSource (M : ContinuousLength G)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) : G → A :=
  WeightedHaarCrossedProduct.unweight (M.add (L.scale 3 (by norm_num))) (fun g => a g)

omit [IsTopologicalGroup G] [α.StronglyContinuous] [SecondCountableTopology G]
    [IsScalarTower ℝ 𝕜 A] [μ.IsMulLeftInvariant] [SFinite μ] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private theorem integrable_unweightSource (M : ContinuousLength G)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    Integrable (unweightSource (L := L) μ M a) μ :=
  WeightedHaarCrossedProduct.integrable_unweight
    (L := M.add (L.scale 3 (by norm_num))) (f := fun g => a g) a.integrable

omit [IsTopologicalGroup G] [α.StronglyContinuous] [SecondCountableTopology G] [BorelSpace G]
    [IsScalarTower ℝ 𝕜 A] [μ.IsMulLeftInvariant] [SFinite μ] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private theorem integrable_weighted_unweightSource (M : ContinuousLength G)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    Integrable (weightedRepresentative (M.add (L.scale 3 (by norm_num))) (unweightSource (L := L) μ M a)) μ := by
  unfold unweightSource
  rw [WeightedHaarCrossedProduct.weightedRepresentative_unweight]
  exact a.integrable

def actualL1 {V : Type*} [NormedAddCommGroup V] (f : G → V) (hf : Integrable f μ) : Lp V 1 μ :=
  (memLp_one_iff_integrable.mpr hf).toLp f

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem actualL1_ae {V : Type*} [NormedAddCommGroup V] (f : G → V) (hf : Integrable f μ) :
    actualL1 μ f hf =ᵐ[μ] f := MemLp.coeFn_toLp _

def compactCommutatorCoefficient (M : ContinuousLength G) {T : E.Operator}
    (hT : P.HasCompactDefects T) (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num))))
    (g : G) : E.compactOperators :=
  algebraMap ℝ 𝕜 ((M.add L).weight g) •
    ⟨P.twistedCommutator T g (unweightSource (L := L) μ M a g), P.twistedCommutator_mem_compact hT g _⟩

omit [IsScalarTower ℝ 𝕜 A] [μ.IsMulLeftInvariant] [SFinite μ] [CompleteSpace A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] in
theorem integrable_compactCommutatorCoefficient (M : ContinuousLength G) {T : E.Operator}
    (hT : P.HasCompactDefects T) (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    Integrable (P.compactCommutatorCoefficient μ M hT a) μ :=
  P.integrable_weightedCompactCommutator μ M hT (integrable_unweightSource (L := L) μ M a).1
    (integrable_weighted_unweightSource (L := L) μ M a)

def compactCommutatorL1 (M : ContinuousLength G) {T : E.Operator}
    (hT : P.HasCompactDefects T) (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    Lp E.compactOperators 1 μ :=
  actualL1 μ (P.compactCommutatorCoefficient μ M hT a) (P.integrable_compactCommutatorCoefficient μ M hT a)

omit [IsScalarTower ℝ 𝕜 A] [μ.IsMulLeftInvariant] [SFinite μ] [CompleteSpace A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] in
theorem compactCommutatorL1_ae (M : ContinuousLength G) {T : E.Operator}
    (hT : P.HasCompactDefects T) (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    P.compactCommutatorL1 μ M hT a =ᵐ[μ] P.compactCommutatorCoefficient μ M hT a :=
  actualL1_ae μ _ _

end CrossedProduct

end Bost.LocallyCompact.WeightedPairedCovariance
