module

public import Bost.LocallyCompact.KasparovCycle
public import Bost.LocallyCompact.CompactMultiplierContinuity

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [StarRing B] [CStarRing B] {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

theorem translateMap_mul (g : G) (S R : E.hilbert.V →L[𝕜] E.hilbert.V) :
    E.translateMap g (S*R) = E.translateMap g S * E.translateMap g R := by
  ext x
  simp only [mul_apply_eq_comp, E.translateMap_apply, ← E.act_mul, inv_mul_cancel, E.act_one]

theorem norm_translateMap_apply_le (g : G) (R : E.hilbert.V →L[𝕜] E.hilbert.V) : ‖E.translateMap g R‖ ≤ ‖R‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [E.translateMap_apply, LinearIsometryEquiv.norm_map, ← (E.act g⁻¹).norm_map x]
  exact R.le_opNorm _

theorem norm_translateMap_le (g : G) : ‖E.translateMap g‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun R => (E.norm_translateMap_apply_le g R).trans_eq (one_mul _).symm)

theorem translateMap_inv (g : G) (R : E.hilbert.V →L[𝕜] E.hilbert.V) :
    E.translateMap g⁻¹ (E.translateMap g R) = R := by
  ext x
  simp only [E.translateMap_apply, inv_inv, ← E.act_mul, inv_mul_cancel, E.act_one]

theorem norm_translateMap_apply (g : G) (R : E.hilbert.V →L[𝕜] E.hilbert.V) : ‖E.translateMap g R‖ = ‖R‖ :=
  le_antisymm (E.norm_translateMap_apply_le g R)
    ((congrArg norm (E.translateMap_inv g R)).symm.le.trans (E.norm_translateMap_apply_le g⁻¹ _))

variable [TopologicalSpace G] [E.StronglyContinuous] [StarModule 𝕜 B]

theorem continuous_translate_compact {R : E.hilbert.V →L[𝕜] E.hilbert.V}
    (hR : R ∈ E.hilbert.compactOperators) : Continuous fun g => E.translateMap g R := by
  refine E.hilbert.continuous_compact_image E.translateMap zero_le_one E.norm_translateMap_le (fun x y => ?_) hR
  simp only [E.translate_rankOne]
  let F := (ContinuousLinearMap.compL 𝕜 E.hilbert.V B E.hilbert.V)
  exact (((F.continuous.comp (E.hilbert.right.flip.continuous.comp (StronglyContinuous.continuous_orbit x))).clm_apply
    (E.hilbert.pairingCLM.continuous.comp (StronglyContinuous.continuous_orbit y))) :
      Continuous fun g => (E.hilbert.right.flip (E.act g x)).comp (E.hilbert.innerCLM (E.act g y)))

theorem continuous_translate_compact_uncurry :
    Continuous fun z : G × E.hilbert.compactOperators => E.translateMap z.1 z.2.val := by
  let U (g : G) : E.hilbert.compactOperators →ₗ[𝕜] E.hilbert.compactOperators :=
    ((E.translateMap g).toLinearMap.comp E.hilbert.compactOperators.subtype).codRestrict _
      (fun x => E.translate_mem_compact g x.property)
  have hi (g : G) : Isometry (U g) := AddMonoidHomClass.isometry_of_norm _ (fun x => E.norm_translateMap_apply g x.val)
  have hc (x : E.hilbert.compactOperators) : Continuous fun g => U g x :=
    (E.continuous_translate_compact x.property).subtype_mk _
  exact continuous_subtype_val.comp (continuous_uncurry_isometric (fun g x => U g x) hi hc)

end Bost.Analytic.EquivariantHilbertModule

namespace Bost.Analytic.ContinuousKasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)

local notation "V" => c.E.hilbert.V

def haarTwistedCommutator (g : G) (a : A) : V →L[𝕜] V :=
  c.operator.val * c.representation a - c.representation a * c.E.translateMap g c.operator.val

omit [IsTopologicalGroup G] [CStarRing A] in
private theorem haarTwistedCommutator_eq (g : G) (a : A) :
    c.haarTwistedCommutator g a = c.E.translateMap g (c.operator.val * c.representation (α g⁻¹ a) -
      c.representation (α g⁻¹ a) * c.operator.val) -
      (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a := by
  rw [haarTwistedCommutator, map_sub, c.E.translateMap_mul, c.E.translateMap_mul, c.representation_equivariant,
    ← α.mul_apply, mul_inv_cancel, α.one_apply, sub_mul]
  abel

omit [IsTopologicalGroup G] [CStarRing A] in
theorem haarTwistedCommutator_mem_compact (g : G) (a : A) : c.haarTwistedCommutator g a ∈ c.E.hilbert.compactOperators := by
  rw [c.haarTwistedCommutator_eq]
  exact c.E.hilbert.compactOperators.sub_mem (c.E.translate_mem_compact g (c.compact_commutator _)) (c.compact_equivariance g a)

def representationCLM : A →L[𝕜] (V →L[𝕜] V) :=
  ({ toFun := c.representation
     map_add' := map_add c.representation
     map_smul' := map_smul c.representation } : A →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous 1
    (fun a => (c.representation_bound a).trans_eq (one_mul _).symm)

omit [IsTopologicalGroup G] [CStarRing A] in
private theorem continuous_localEquivarianceDefect : Continuous fun z : G × A =>
    (c.E.translateMap z.1 c.operator.val - c.operator.val) * c.representation z.2 := by
  let F (g : G) := (ContinuousLinearMap.mul 𝕜 _ (c.E.translateMap g c.operator.val - c.operator.val)).comp c.representationCLM
  have hF (g : G) : ‖F g‖ ≤ 2 * ‖c.operator.val‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro a
    change ‖(c.E.translateMap g c.operator.val - c.operator.val) * c.representation a‖ ≤ _
    have h : ‖c.E.translateMap g c.operator.val - c.operator.val‖ ≤ ‖c.operator.val‖ + ‖c.operator.val‖ := by
      calc
        _ ≤ ‖c.E.translateMap g c.operator.val‖ + ‖c.operator.val‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (c.E.norm_translateMap_apply_le g c.operator.val) le_rfl
    exact (norm_mul_le _ _).trans ((mul_le_mul h (c.representation_bound a) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let C := 1 + 2 * ‖c.operator.val‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hx : ∀ᶠ w : G × A in 𝓝 z, dist w.2 z.2 < ε / (2*C) :=
    Metric.continuousAt_iff'.mp continuous_snd.continuousAt _ (div_pos hε (by positivity))
  have hg : ∀ᶠ w : G × A in 𝓝 z, dist (F w.1 z.2) (F z.1 z.2) < ε/2 :=
    Metric.continuousAt_iff'.mp ((c.continuous_equivariance_defect z.2).comp continuous_fst).continuousAt _ (half_pos hε)
  filter_upwards [hx,hg] with w hw hgw
  change dist (F w.1 w.2) (F z.1 z.2) < ε
  have hh : dist (F w.1 w.2) (F w.1 z.2) < ε/2 := by
    rw [dist_eq_norm, ← map_sub]
    have hb : ‖w.2-z.2‖ < ε / (2*C) := by simpa only [dist_eq_norm] using hw
    refine ((F w.1).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right ((hF w.1).trans (by dsimp [C]; linarith))
      (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hb hC).trans_eq ?_))
    field_simp
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hh hgw).trans_eq (add_halves ε))

omit [CStarRing A] in
theorem continuous_haarTwistedCommutator : Continuous fun z : G × A => c.haarTwistedCommutator z.1 z.2 := by
  let : α.StronglyContinuous := c.continuous_domain
  let : c.E.StronglyContinuous := c.continuous_module
  let F (a : A) := c.operator.val * c.representation a - c.representation a * c.operator.val
  have hF : Continuous F := (continuous_const.mul c.representationCLM.continuous).sub
    (c.representationCLM.continuous.mul continuous_const)
  have ha : Continuous fun z : G × A => α z.1⁻¹ z.2 := α.continuous_uncurry.comp
    (continuous_fst.inv.prodMk continuous_snd)
  let Q (z : G × A) : c.E.hilbert.compactOperators := ⟨F (α z.1⁻¹ z.2), c.compact_commutator _⟩
  have hQ : Continuous Q := (hF.comp ha).subtype_mk _
  have h := (c.E.continuous_translate_compact_uncurry.comp (continuous_fst.prodMk hQ)).sub
    c.continuous_localEquivarianceDefect
  exact h.congr fun z => (c.haarTwistedCommutator_eq z.1 z.2).symm

omit [IsTopologicalGroup G] [CStarRing A] in
theorem norm_haarTwistedCommutator_le (g : G) (a : A) : ‖c.haarTwistedCommutator g a‖ ≤ (2 * ‖c.operator.val‖) * ‖a‖ := by
  rw [haarTwistedCommutator]
  calc
    _ ≤ ‖c.operator.val * c.representation a‖ + ‖c.representation a * c.E.translateMap g c.operator.val‖ := norm_sub_le _ _
    _ ≤ ‖c.operator.val‖ * ‖a‖ + ‖a‖ * ‖c.operator.val‖ := add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (c.representation_bound a) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (c.representation_bound a) (c.E.norm_translateMap_apply_le g _) (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [StarRing A] [CStarRing A] in
theorem integrable_jointKernel {Y : Type*} [NormedAddCommGroup Y]
    (μ : Measure G) {f : G → A} (hf : Integrable f μ) {K : G × A → Y} (hK : Continuous K)
    {C : ℝ} (hbound : ∀ g a, ‖K (g,a)‖ ≤ C * ‖a‖) :
    Integrable (fun g => K (g, f g)) μ := by
  have hg : AEStronglyMeasurable (fun g : G => g) μ := measurable_id.aestronglyMeasurable
  have hf' : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  exact (hf.norm.const_mul C).mono' (hK.comp_aestronglyMeasurable (hg.prodMk hf'))
    (ae_of_all μ fun g => hbound g (f g))

omit [CStarRing A] in
theorem integrable_haarTwistedCommutator (μ : Measure G) {f : G → A} (hf : Integrable f μ) :
    Integrable (fun g => c.haarTwistedCommutator g (f g)) μ :=
  integrable_jointKernel μ hf c.continuous_haarTwistedCommutator c.norm_haarTwistedCommutator_le

def haarCompactCommutatorL1 (μ : Measure G) (f : G → A) (hf : Integrable f μ) :
    Lp c.E.hilbert.compactOperators 1 μ := by
  let H (z : G × A) : c.E.hilbert.compactOperators :=
    ⟨c.haarTwistedCommutator z.1 z.2, c.haarTwistedCommutator_mem_compact z.1 z.2⟩
  have hH : Continuous H := c.continuous_haarTwistedCommutator.subtype_mk _
  have hbound (g : G) (a : A) : ‖H (g, a)‖ ≤ (2 * ‖c.operator.val‖) * ‖a‖ :=
    c.norm_haarTwistedCommutator_le g a
  exact (memLp_one_iff_integrable.mpr (integrable_jointKernel μ hf hH hbound)).toLp (fun g => H (g, f g))

omit [CStarRing A] in
theorem haarCompactCommutatorL1_ae (μ : Measure G) (f : G → A) (hf : Integrable f μ) :
    (fun g => (Lp.instCoeFun.coe (c.haarCompactCommutatorL1 μ f hf) g).val) =ᵐ[μ]
      fun g => c.haarTwistedCommutator g (f g) := by
  unfold haarCompactCommutatorL1
  exact (MemLp.coeFn_toLp _).fun_comp Subtype.val

def haarFixedDefectL1 (R : V →L[𝕜] V) (hR : ∀ a, R * c.representation a ∈ c.E.hilbert.compactOperators)
    (μ : Measure G) (f : G → A) (hf : Integrable f μ) : Lp c.E.hilbert.compactOperators 1 μ := by
  let F : A →L[𝕜] (V →L[𝕜] V) := (ContinuousLinearMap.mul 𝕜 (V →L[𝕜] V) R).comp c.representationCLM
  let H (z : G × A) : c.E.hilbert.compactOperators := ⟨F z.2, hR z.2⟩
  have hH : Continuous H := (F.continuous.comp continuous_snd).subtype_mk _
  have hbound (g : G) (a : A) : ‖H (g,a)‖ ≤ ‖F‖ * ‖a‖ := F.le_opNorm a
  exact (memLp_one_iff_integrable.mpr (integrable_jointKernel μ hf hH hbound)).toLp (fun g => H (g, f g))

omit [CStarRing A] in
theorem haarFixedDefectL1_ae (R : V →L[𝕜] V) (hR : ∀ a, R * c.representation a ∈ c.E.hilbert.compactOperators)
    (μ : Measure G) (f : G → A) (hf : Integrable f μ) :
    (fun g => (Lp.instCoeFun.coe (c.haarFixedDefectL1 R hR μ f hf) g).val) =ᵐ[μ]
      fun g => R*c.representation (f g) := by
  unfold haarFixedDefectL1
  exact (MemLp.coeFn_toLp _).fun_comp Subtype.val

def haarCompactSquareDefectL1 (μ : Measure G) (f : G → A) (hf : Integrable f μ) :
    Lp c.E.hilbert.compactOperators 1 μ :=
  c.haarFixedDefectL1 (c.operator.val*c.operator.val - 1) c.compact_square μ f hf

omit [CStarRing A] in
theorem haarCompactSquareDefectL1_ae (μ : Measure G) (f : G → A) (hf : Integrable f μ) :
    (fun g => (Lp.instCoeFun.coe (c.haarCompactSquareDefectL1 μ f hf) g).val) =ᵐ[μ]
      fun g => (c.operator.val*c.operator.val - 1)*c.representation (f g) := by
  unfold haarCompactSquareDefectL1 haarFixedDefectL1
  exact (MemLp.coeFn_toLp _).fun_comp Subtype.val

def haarCompactAdjointDefectL1 (μ : Measure G) (f : G → A) (hf : Integrable f μ) :
    Lp c.E.hilbert.compactOperators 1 μ :=
  c.haarFixedDefectL1 (c.operator.val - (star c.operator).val) c.compact_adjoint μ f hf

omit [CStarRing A] in
theorem haarCompactAdjointDefectL1_ae (μ : Measure G) (f : G → A) (hf : Integrable f μ) :
    (fun g => (Lp.instCoeFun.coe (c.haarCompactAdjointDefectL1 μ f hf) g).val) =ᵐ[μ]
      fun g => (c.operator.val - (star c.operator).val)*c.representation (f g) := by
  unfold haarCompactAdjointDefectL1 haarFixedDefectL1
  exact (MemLp.coeFn_toLp _).fun_comp Subtype.val

end Bost.Analytic.ContinuousKasparovCycle
