module

public import Bost.Criterion.Haar.GreenDensity
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK

universe u v

section Sum

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def leftInclusion : E →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp (inl ℂ E F)

def rightInclusion : F →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp (inr ℂ E F)

def leftProjection : WithLp 2 (E × F) →L[ℂ] E :=
  (fst ℂ E F).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

def rightProjection : WithLp 2 (E × F) →L[ℂ] F :=
  (snd ℂ E F).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

variable {E F}

omit [CompleteSpace E] [CompleteSpace F] in
theorem leftProjection_leftInclusion :
    (leftProjection E F).comp (leftInclusion E F) = ContinuousLinearMap.id ℂ E := rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem rightProjection_rightInclusion :
    (rightProjection E F).comp (rightInclusion E F) = ContinuousLinearMap.id ℂ F := rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem leftProjection_rightInclusion : (leftProjection E F).comp (rightInclusion E F) = 0 := rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem rightProjection_leftInclusion : (rightProjection E F).comp (leftInclusion E F) = 0 := rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem inclusion_projection_sum :
    (leftInclusion E F).comp (leftProjection E F) + (rightInclusion E F).comp (rightProjection E F) =
      ContinuousLinearMap.id ℂ (WithLp 2 (E × F)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  apply WithLp.ofLp_injective 2
  change (x.fst + 0, 0 + x.snd) = x.ofLp
  rw [add_zero, zero_add]
  rfl

theorem adjoint_leftInclusion : adjoint (leftInclusion E F) = leftProjection E F := by
  symm
  refine (eq_adjoint_iff _ _).mpr fun x y => ?_
  rw [WithLp.prod_inner_apply]
  change ⟪x.fst, y⟫_ℂ = ⟪x.fst, y⟫_ℂ + ⟪x.snd, (0 : F)⟫_ℂ
  rw [inner_zero_right, add_zero]

theorem adjoint_rightInclusion : adjoint (rightInclusion E F) = rightProjection E F := by
  symm
  refine (eq_adjoint_iff _ _).mpr fun x y => ?_
  rw [WithLp.prod_inner_apply]
  change ⟪x.snd, y⟫_ℂ = ⟪x.fst, (0 : E)⟫_ℂ + ⟪x.snd, y⟫_ℂ
  rw [inner_zero_right, zero_add]

theorem adjoint_leftProjection : adjoint (leftProjection E F) = leftInclusion E F := by
  rw [← adjoint_leftInclusion, adjoint_adjoint]

theorem adjoint_rightProjection : adjoint (rightProjection E F) = rightInclusion E F := by
  rw [← adjoint_rightInclusion, adjoint_adjoint]

omit [CompleteSpace E] [CompleteSpace F] in
theorem block_decomposition (z : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) :
    z = (leftInclusion E F).comp (((leftProjection E F).comp (z.comp (leftInclusion E F))).comp
          (leftProjection E F)) +
      (leftInclusion E F).comp (((leftProjection E F).comp (z.comp (rightInclusion E F))).comp
          (rightProjection E F)) +
      (rightInclusion E F).comp (((rightProjection E F).comp (z.comp (leftInclusion E F))).comp
          (leftProjection E F)) +
      (rightInclusion E F).comp (((rightProjection E F).comp (z.comp (rightInclusion E F))).comp
          (rightProjection E F)) := by
  have h (w : WithLp 2 (E × F)) : leftInclusion E F (leftProjection E F w) +
      rightInclusion E F (rightProjection E F w) = w :=
    DFunLike.congr_fun (inclusion_projection_sum (E := E) (F := F)) w
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply]
  have h₁ : z x = z (leftInclusion E F (leftProjection E F x)) +
      z (rightInclusion E F (rightProjection E F x)) := by
    rw [← map_add, h]
  rw [h₁]
  conv_lhs => rw [← h (z (leftInclusion E F (leftProjection E F x))),
    ← h (z (rightInclusion E F (rightProjection E F x)))]
  change _ = leftInclusion E F (leftProjection E F (z (leftInclusion E F (leftProjection E F x)))) +
    leftInclusion E F (leftProjection E F (z (rightInclusion E F (rightProjection E F x)))) +
    rightInclusion E F (rightProjection E F (z (leftInclusion E F (leftProjection E F x)))) +
    rightInclusion E F (rightProjection E F (z (rightInclusion E F (rightProjection E F x))))
  abel

omit [CompleteSpace E] [CompleteSpace F] in
theorem block_product {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (p : WithLp 2 (E × F) →L[ℂ] E') (q : F' →L[ℂ] WithLp 2 (E × F))
    (z w : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) :
    p.comp ((z * w).comp q) =
      (p.comp (z.comp (leftInclusion E F))).comp ((leftProjection E F).comp (w.comp q)) +
        (p.comp (z.comp (rightInclusion E F))).comp ((rightProjection E F).comp (w.comp q)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h (y : WithLp 2 (E × F)) : leftInclusion E F (leftProjection E F y) +
      rightInclusion E F (rightProjection E F y) = y :=
    DFunLike.congr_fun (inclusion_projection_sum (E := E) (F := F)) y
  change p (z (w (q x))) = p (z (leftInclusion E F (leftProjection E F (w (q x))))) +
    p (z (rightInclusion E F (rightProjection E F (w (q x)))))
  rw [← map_add, ← map_add, h]

theorem mem_of_mem_closure_span {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (g : ι → W) (P : W → Prop) (hP : IsClosed {w | P w}) (hg : ∀ i, P (g i)) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (r : ℂ) a, P a → P (r • a))
    (w : W) (hw : w ∈ (Submodule.span ℂ (range g)).topologicalClosure) : P w := by
  refine closure_minimal (s := (Submodule.span ℂ (range g) : Set W)) (t := {w | P w})
    (fun v hv => ?_) hP hw
  refine Submodule.span_induction (p := fun v _ => P v) ?_ h0 (fun a b _ _ => hadd a b)
    (fun r a _ => hsmul r a) hv
  rintro _ ⟨i, rfl⟩
  exact hg i

omit [CompleteSpace E] [CompleteSpace F] in
theorem comp_mem_closure_span_right {ι : Type*} (g : ι → E →L[ℂ] F) (a : E →L[ℂ] E)
    (hg : ∀ i, (g i).comp a ∈ (Submodule.span ℂ (range g)).topologicalClosure)
    (x : E →L[ℂ] F) (hx : x ∈ (Submodule.span ℂ (range g)).topologicalClosure) :
    x.comp a ∈ (Submodule.span ℂ (range g)).topologicalClosure := by
  refine mem_of_mem_closure_span g
    (fun x => x.comp a ∈ (Submodule.span ℂ (range g)).topologicalClosure)
    ((Submodule.isClosed_topologicalClosure _).preimage (continuous_id.clm_comp continuous_const))
    hg ?_ (fun c d hc hd => ?_) (fun r c hc => ?_) x hx
  · rw [ContinuousLinearMap.zero_comp]
    exact zero_mem _
  · rw [ContinuousLinearMap.add_comp]
    exact add_mem hc hd
  · rw [ContinuousLinearMap.smul_comp]
    exact Submodule.smul_mem _ _ hc

omit [CompleteSpace E] [CompleteSpace F] in
theorem comp_mem_closure_span_left {ι : Type*} (g : ι → E →L[ℂ] F) (c : F →L[ℂ] F)
    (hg : ∀ i, c.comp (g i) ∈ (Submodule.span ℂ (range g)).topologicalClosure)
    (x : E →L[ℂ] F) (hx : x ∈ (Submodule.span ℂ (range g)).topologicalClosure) :
    c.comp x ∈ (Submodule.span ℂ (range g)).topologicalClosure := by
  refine mem_of_mem_closure_span g
    (fun x => c.comp x ∈ (Submodule.span ℂ (range g)).topologicalClosure)
    ((Submodule.isClosed_topologicalClosure _).preimage (continuous_const.clm_comp continuous_id))
    hg ?_ (fun a b ha hb => ?_) (fun r a ha => ?_) x hx
  · rw [ContinuousLinearMap.comp_zero]
    exact zero_mem _
  · rw [ContinuousLinearMap.comp_add]
    exact add_mem ha hb
  · rw [ContinuousLinearMap.comp_smul]
    exact Submodule.smul_mem _ _ ha

theorem adjoint_comp_mem_of_generators {ι : Type*} (g : ι → E →L[ℂ] F)
    (A : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E)) (hA : IsClosed (A : Set (E →L[ℂ] E)))
    (hg : ∀ i j, (adjoint (g i)).comp (g j) ∈ A) (y z : E →L[ℂ] F)
    (hy : y ∈ (Submodule.span ℂ (range g)).topologicalClosure)
    (hz : z ∈ (Submodule.span ℂ (range g)).topologicalClosure) : (adjoint y).comp z ∈ A := by
  have hleft (i : ι) : (adjoint (g i)).comp z ∈ A := by
    refine mem_of_mem_closure_span g (fun z => (adjoint (g i)).comp z ∈ A)
      (hA.preimage (continuous_const.clm_comp continuous_id)) (hg i) ?_ (fun a b ha hb => ?_)
      (fun r a ha => ?_) z hz
    · rw [ContinuousLinearMap.comp_zero]
      exact zero_mem _
    · rw [ContinuousLinearMap.comp_add]
      exact add_mem ha hb
    · rw [ContinuousLinearMap.comp_smul]
      exact SMulMemClass.smul_mem r ha
  refine mem_of_mem_closure_span g (fun y => (adjoint y).comp z ∈ A)
    (hA.preimage ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := F)).continuous.clm_comp
      continuous_const)) hleft ?_ (fun a b ha hb => ?_) (fun r a ha => ?_) y hy
  · rw [map_zero, ContinuousLinearMap.zero_comp]
    exact zero_mem _
  · rw [map_add, ContinuousLinearMap.add_comp]
    exact add_mem ha hb
  · rw [LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.smul_comp]
    exact SMulMemClass.smul_mem _ ha

theorem comp_adjoint_mem_of_generators {ι : Type*} (g : ι → E →L[ℂ] F)
    (C : NonUnitalStarSubalgebra ℂ (F →L[ℂ] F)) (hC : IsClosed (C : Set (F →L[ℂ] F)))
    (hg : ∀ i j, (g i).comp (adjoint (g j)) ∈ C) (y z : E →L[ℂ] F)
    (hy : y ∈ (Submodule.span ℂ (range g)).topologicalClosure)
    (hz : z ∈ (Submodule.span ℂ (range g)).topologicalClosure) : y.comp (adjoint z) ∈ C := by
  have hleft (i : ι) : (g i).comp (adjoint z) ∈ C := by
    refine mem_of_mem_closure_span g (fun z => (g i).comp (adjoint z) ∈ C)
      (hC.preimage (continuous_const.clm_comp
        (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := F)).continuous))
      (hg i) ?_ (fun a b ha hb => ?_) (fun r a ha => ?_) z hz
    · rw [map_zero, ContinuousLinearMap.comp_zero]
      exact zero_mem _
    · rw [map_add, ContinuousLinearMap.comp_add]
      exact add_mem ha hb
    · rw [LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.comp_smul]
      exact SMulMemClass.smul_mem _ ha
  refine mem_of_mem_closure_span g (fun y => y.comp (adjoint z) ∈ C)
    (hC.preimage (continuous_id.clm_comp continuous_const)) hleft ?_ (fun a b ha hb => ?_)
    (fun r a ha => ?_) y hy
  · rw [ContinuousLinearMap.zero_comp]
    exact zero_mem _
  · rw [ContinuousLinearMap.add_comp]
    exact add_mem ha hb
  · rw [ContinuousLinearMap.smul_comp]
    exact SMulMemClass.smul_mem r ha

def blockAlgebra (A : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E))
    (C : NonUnitalStarSubalgebra ℂ (F →L[ℂ] F)) (V : Submodule ℂ (E →L[ℂ] F))
    (h₁ : ∀ y ∈ V, ∀ z ∈ V, (adjoint y).comp z ∈ A) (h₂ : ∀ x ∈ V, ∀ a ∈ A, x.comp a ∈ V)
    (h₃ : ∀ c ∈ C, ∀ x ∈ V, c.comp x ∈ V) (h₄ : ∀ y ∈ V, ∀ z ∈ V, y.comp (adjoint z) ∈ C) :
    NonUnitalStarSubalgebra ℂ (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) where
  carrier := {z | (leftProjection E F).comp (z.comp (leftInclusion E F)) ∈ A ∧
    (rightProjection E F).comp (z.comp (leftInclusion E F)) ∈ V ∧
    adjoint ((leftProjection E F).comp (z.comp (rightInclusion E F))) ∈ V ∧
    (rightProjection E F).comp (z.comp (rightInclusion E F)) ∈ C}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact zero_mem _
    · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact zero_mem _
    · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, map_zero]
      exact zero_mem _
    · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact zero_mem _
  add_mem' {z w} hz hw := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact add_mem hz.1 hw.1
    · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact add_mem hz.2.1 hw.2.1
    · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add]
      exact add_mem hz.2.2.1 hw.2.2.1
    · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact add_mem hz.2.2.2 hw.2.2.2
  smul_mem' r {z} hz := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      exact SMulMemClass.smul_mem r hz.1
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      exact Submodule.smul_mem _ r hz.2.1
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, LinearIsometryEquiv.map_smulₛₗ]
      exact Submodule.smul_mem _ _ hz.2.2.1
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      exact SMulMemClass.smul_mem r hz.2.2.2
  mul_mem' {z w} hz hw := by
    have hz₁₂ : (leftProjection E F).comp (z.comp (rightInclusion E F)) = adjoint (adjoint ((leftProjection E F).comp (z.comp (rightInclusion E F)))) :=
      (adjoint_adjoint _).symm
    have hw₁₂ : (leftProjection E F).comp (w.comp (rightInclusion E F)) = adjoint (adjoint ((leftProjection E F).comp (w.comp (rightInclusion E F)))) :=
      (adjoint_adjoint _).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [block_product, hz₁₂]
      exact add_mem (mul_mem hz.1 hw.1) (h₁ _ hz.2.2.1 _ hw.2.1)
    · rw [block_product]
      exact add_mem (h₂ _ hz.2.1 _ hw.1)
        (h₃ _ hz.2.2.2 _ hw.2.1)
    · rw [block_product, map_add, adjoint_comp ((leftProjection E F).comp (z.comp (leftInclusion E F))) ((leftProjection E F).comp (w.comp (rightInclusion E F))),
        adjoint_comp ((leftProjection E F).comp (z.comp (rightInclusion E F))) ((rightProjection E F).comp (w.comp (rightInclusion E F)))]
      refine add_mem (h₂ _ hw.2.2.1 _ ?_)
        (h₃ _ ?_ _ hz.2.2.1)
      · exact star_mem hz.1
      · exact star_mem hw.2.2.2
    · rw [block_product, hw₁₂]
      exact add_mem (h₄ _ hz.2.1 _ hw.2.2.1)
        (mul_mem hz.2.2.2 hw.2.2.2)
  star_mem' {z} hz := by
    have g₁ : (leftProjection E F).comp ((star z).comp (leftInclusion E F)) = star ((leftProjection E F).comp (z.comp (leftInclusion E F))) := by
      rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftInclusion,
        adjoint_leftProjection, ContinuousLinearMap.comp_assoc]
    have g₂ : (rightProjection E F).comp ((star z).comp (leftInclusion E F)) = adjoint ((leftProjection E F).comp (z.comp (rightInclusion E F))) := by
      rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_rightInclusion,
        adjoint_leftProjection, ContinuousLinearMap.comp_assoc]
    have g₃ : adjoint ((leftProjection E F).comp ((star z).comp (rightInclusion E F))) = (rightProjection E F).comp (z.comp (leftInclusion E F)) := by
      rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_rightInclusion,
        adjoint_leftProjection, ContinuousLinearMap.comp_assoc]
    have g₄ : (rightProjection E F).comp ((star z).comp (rightInclusion E F)) = star ((rightProjection E F).comp (z.comp (rightInclusion E F))) := by
      rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_rightInclusion,
        adjoint_rightProjection, ContinuousLinearMap.comp_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [g₁]
      exact star_mem hz.1
    · rw [g₂]
      exact hz.2.2.1
    · rw [g₃]
      exact hz.2.1
    · rw [g₄]
      exact star_mem hz.2.2.2

theorem exists_selfAdjoint_unit {E : Type*} [NonUnitalCStarAlgebra E] (b : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : E, IsSelfAdjoint e ∧ ‖e‖ ≤ 1 ∧ ‖b * e - b‖ ≤ ε ∧ ‖e * b - b‖ ≤ ε := by
  let : PartialOrder E := CStarAlgebra.spectralOrder E
  let : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  have hu := CStarAlgebra.increasingApproximateUnit E
  have := hu.neBot
  have h₁ := Metric.tendsto_nhds.mp (hu.tendsto_mul_left b) ε hε
  have h₂ := Metric.tendsto_nhds.mp (hu.tendsto_mul_right b) ε hε
  obtain ⟨e, ⟨⟨hs, hn⟩, h₁⟩, h₂⟩ :=
    (((hu.eventually_isSelfAdjoint.and hu.eventually_norm).and h₁).and h₂).exists
  rw [dist_eq_norm] at h₁ h₂
  exact ⟨e, hs, hn, h₁.le, h₂.le⟩

theorem norm_comp_sub_le_of_unit {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (x : E →L[ℂ] F) (e : E →L[ℂ] E) (he : adjoint e = e) (hn : ‖e‖ ≤ 1) :
    ‖x.comp e - x‖ ^ 2 ≤ 2 * ‖((adjoint x).comp x).comp e - (adjoint x).comp x‖ := by
  set b := (adjoint x).comp x with hb
  have h : (adjoint (x.comp e - x)).comp (x.comp e - x) = e.comp (b.comp e - b) - (b.comp e - b) := by
    rw [map_sub, adjoint_comp, he]
    refine ContinuousLinearMap.ext fun y => ?_
    simp only [hb, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub]
    abel
  have hsq : ‖x.comp e - x‖ ^ 2 = ‖(adjoint (x.comp e - x)).comp (x.comp e - x)‖ := by
    rw [norm_adjoint_comp_self, pow_two]
  rw [hsq, h, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

theorem exists_unit_comp {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : NonUnitalStarSubalgebra ℂ (G →L[ℂ] G)) (hA : IsClosed (A : Set (G →L[ℂ] G)))
    (x : G →L[ℂ] K) (hx : (adjoint x).comp x ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : A, IsSelfAdjoint e ∧ ‖x.comp e.val - x‖ ≤ ε := by
  let : NonUnitalCStarAlgebra A := closedSubalgebraCStar A hA
  let b : A := ⟨_, hx⟩
  obtain ⟨e, hs, hn, h, -⟩ := exists_selfAdjoint_unit b (show 0 < ε ^ 2 / 2 by positivity)
  refine ⟨e, hs, ?_⟩
  have he : adjoint e.val = e.val := by
    rw [← star_eq_adjoint]
    exact congrArg Subtype.val hs.star_eq
  have h' := norm_comp_sub_le_of_unit x e.val he hn
  have h'' : ‖((adjoint x).comp x).comp e.val - (adjoint x).comp x‖ ≤ ε ^ 2 / 2 := h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp (h'.trans ?_)
  linarith

section Block

variable (A : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E)) (C : NonUnitalStarSubalgebra ℂ (F →L[ℂ] F))
  (V : Submodule ℂ (E →L[ℂ] F)) (h₁ : ∀ y ∈ V, ∀ z ∈ V, (adjoint y).comp z ∈ A)
  (h₂ : ∀ x ∈ V, ∀ a ∈ A, x.comp a ∈ V) (h₃ : ∀ c ∈ C, ∀ x ∈ V, c.comp x ∈ V)
  (h₄ : ∀ y ∈ V, ∀ z ∈ V, y.comp (adjoint z) ∈ C)

theorem block_mem_left (a : E →L[ℂ] E) (ha : a ∈ A) :
    (leftInclusion E F).comp (a.comp (leftProjection E F)) ∈ blockAlgebra A C V h₁ h₂ h₃ h₄ := by
  have g₁ : (leftProjection E F).comp (((leftInclusion E F).comp (a.comp (leftProjection E F))).comp (leftInclusion E F)) = a := rfl
  have g₂ : (rightProjection E F).comp (((leftInclusion E F).comp (a.comp (leftProjection E F))).comp (leftInclusion E F)) = 0 := rfl
  have g₃ : (leftProjection E F).comp (((leftInclusion E F).comp (a.comp (leftProjection E F))).comp (rightInclusion E F)) = 0 :=
    ContinuousLinearMap.ext fun x => map_zero a
  have g₄ : (rightProjection E F).comp (((leftInclusion E F).comp (a.comp (leftProjection E F))).comp (rightInclusion E F)) = 0 := rfl
  refine ⟨g₁.symm ▸ ha, g₂.symm ▸ zero_mem _, ?_, g₄.symm ▸ zero_mem _⟩
  rw [g₃, map_zero]
  exact zero_mem _

theorem block_mem_right (c : F →L[ℂ] F) (hc : c ∈ C) :
    (rightInclusion E F).comp (c.comp (rightProjection E F)) ∈ blockAlgebra A C V h₁ h₂ h₃ h₄ := by
  have g₁ : (leftProjection E F).comp (((rightInclusion E F).comp (c.comp (rightProjection E F))).comp (leftInclusion E F)) = 0 := rfl
  have g₂ : (rightProjection E F).comp (((rightInclusion E F).comp (c.comp (rightProjection E F))).comp (leftInclusion E F)) = 0 :=
    ContinuousLinearMap.ext fun x => map_zero c
  have g₃ : (leftProjection E F).comp (((rightInclusion E F).comp (c.comp (rightProjection E F))).comp (rightInclusion E F)) = 0 := rfl
  have g₄ : (rightProjection E F).comp (((rightInclusion E F).comp (c.comp (rightProjection E F))).comp (rightInclusion E F)) = c := rfl
  refine ⟨g₁.symm ▸ zero_mem _, g₂.symm ▸ zero_mem _, ?_, g₄.symm ▸ hc⟩
  rw [g₃, map_zero]
  exact zero_mem _

theorem block_mem_vector (x : E →L[ℂ] F) (hx : x ∈ V) :
    (rightInclusion E F).comp (x.comp (leftProjection E F)) ∈ blockAlgebra A C V h₁ h₂ h₃ h₄ := by
  have g₁ : (leftProjection E F).comp (((rightInclusion E F).comp (x.comp (leftProjection E F))).comp (leftInclusion E F)) = 0 := rfl
  have g₂ : (rightProjection E F).comp (((rightInclusion E F).comp (x.comp (leftProjection E F))).comp (leftInclusion E F)) = x := rfl
  have g₃ : (leftProjection E F).comp (((rightInclusion E F).comp (x.comp (leftProjection E F))).comp (rightInclusion E F)) = 0 := rfl
  have g₄ : (rightProjection E F).comp (((rightInclusion E F).comp (x.comp (leftProjection E F))).comp (rightInclusion E F)) = 0 :=
    ContinuousLinearMap.ext fun y => map_zero x
  refine ⟨g₁.symm ▸ zero_mem _, g₂.symm ▸ hx, ?_, g₄.symm ▸ zero_mem _⟩
  rw [g₃, map_zero]
  exact zero_mem _

def blockCornerLeft : A →⋆ₙₐ[ℂ] blockAlgebra A C V h₁ h₂ h₃ h₄ where
  toFun a := ⟨(leftInclusion E F).comp (a.val.comp (leftProjection E F)), block_mem_left A C V h₁ h₂ h₃ h₄ a.val a.property⟩
  map_smul' r a := Subtype.ext (ContinuousLinearMap.ext fun x => map_smul (leftInclusion E F) r (a.val ((leftProjection E F) x)))
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => map_zero (leftInclusion E F))
  map_add' a b := Subtype.ext (ContinuousLinearMap.ext fun x => map_add (leftInclusion E F) (a.val ((leftProjection E F) x)) (b.val ((leftProjection E F) x)))
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  map_star' a := Subtype.ext (by
    change (leftInclusion E F).comp ((star a.val).comp (leftProjection E F)) = star ((leftInclusion E F).comp (a.val.comp (leftProjection E F)))
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftInclusion,
      adjoint_leftProjection, ContinuousLinearMap.comp_assoc])

def blockCornerRight : C →⋆ₙₐ[ℂ] blockAlgebra A C V h₁ h₂ h₃ h₄ where
  toFun c := ⟨(rightInclusion E F).comp (c.val.comp (rightProjection E F)), block_mem_right A C V h₁ h₂ h₃ h₄ c.val c.property⟩
  map_smul' r c := Subtype.ext (ContinuousLinearMap.ext fun x => map_smul (rightInclusion E F) r (c.val ((rightProjection E F) x)))
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => map_zero (rightInclusion E F))
  map_add' a b := Subtype.ext (ContinuousLinearMap.ext fun x => map_add (rightInclusion E F) (a.val ((rightProjection E F) x)) (b.val ((rightProjection E F) x)))
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  map_star' c := Subtype.ext (by
    change (rightInclusion E F).comp ((star c.val).comp (rightProjection E F)) = star ((rightInclusion E F).comp (c.val.comp (rightProjection E F)))
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_rightInclusion,
      adjoint_rightProjection, ContinuousLinearMap.comp_assoc])

def blockVector (x : V) : blockAlgebra A C V h₁ h₂ h₃ h₄ :=
  ⟨(rightInclusion E F).comp (x.val.comp (leftProjection E F)), block_mem_vector A C V h₁ h₂ h₃ h₄ x.val x.property⟩

def blockColumnSpan (S : Set (blockAlgebra A C V h₁ h₂ h₃ h₄)) :
    Submodule ℂ (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) :=
  (Submodule.span ℂ (image2 (fun u v : blockAlgebra A C V h₁ h₂ h₃ h₄ => (u * star v).val) S S)).topologicalClosure

theorem mem_blockColumnSpan_left (hAc : IsClosed (A : Set (E →L[ℂ] E)))
    {ι : Type*} (g : ι → E →L[ℂ] F) (hg : ∀ i, g i ∈ V)
    (hdense : ∀ c ∈ C, c ∈
      (Submodule.span ℂ (range fun p : ι × ι => (g p.1).comp (adjoint (g p.2)))).topologicalClosure)
    (z : blockAlgebra A C V h₁ h₂ h₃ h₄) :
    z.val ∈ blockColumnSpan A C V h₁ h₂ h₃ h₄
      (range (blockCornerLeft A C V h₁ h₂ h₃ h₄) ∪ range (blockVector A C V h₁ h₂ h₃ h₄)) := by
  set S := range (blockCornerLeft A C V h₁ h₂ h₃ h₄) ∪ range (blockVector A C V h₁ h₂ h₃ h₄) with hS
  change z.val ∈ blockColumnSpan A C V h₁ h₂ h₃ h₄ S
  set W := blockColumnSpan A C V h₁ h₂ h₃ h₄ S with hW
  have hcl : IsClosed (W : Set (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F))) :=
    Submodule.isClosed_topologicalClosure _
  have hgen (u v : blockAlgebra A C V h₁ h₂ h₃ h₄) (hu : u ∈ S)
      (hv : v ∈ S) : (u * star v).val ∈ W :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)
  have hbase (e : A) : blockCornerLeft A C V h₁ h₂ h₃ h₄ e ∈ S :=
    Or.inl ⟨e, rfl⟩
  have hvec (x : V) : blockVector A C V h₁ h₂ h₃ h₄ x ∈ S :=
    Or.inr ⟨x, rfl⟩
  have hsa (e : A) (he : IsSelfAdjoint e) : adjoint e.val = e.val := by
    rw [← star_eq_adjoint]
    exact congrArg Subtype.val he.star_eq
  have hA (a : E →L[ℂ] E) (ha : a ∈ A) :
      (leftInclusion E F).comp (a.comp (leftProjection E F)) ∈ W := by
    refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    let a' : A := ⟨a, ha⟩
    obtain ⟨e, hs, -, h, -⟩ := exists_selfAdjoint_unit a'
      (show 0 < ε / (‖leftInclusion E F‖ * ‖leftProjection E F‖ + 1) by positivity)
    refine ⟨_, hgen _ _ (hbase a') (hbase e), ?_⟩
    have he : (blockCornerLeft A C V h₁ h₂ h₃ h₄ a' * star (blockCornerLeft A C V h₁ h₂ h₃ h₄ e)).val =
        (leftInclusion E F).comp ((a.comp e.val).comp (leftProjection E F)) := by
      rw [← map_star, ← map_mul, hs.star_eq]
      rfl
    rw [dist_comm, dist_eq_norm, he]
    have hd : (leftInclusion E F).comp ((a.comp e.val).comp (leftProjection E F)) - (leftInclusion E F).comp (a.comp (leftProjection E F)) =
        (leftInclusion E F).comp ((a.comp e.val - a).comp (leftProjection E F)) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [hd]
    have h' : ‖a.comp e.val - a‖ ≤ ε / (‖leftInclusion E F‖ * ‖leftProjection E F‖ + 1) := h
    refine lt_of_le_of_lt ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _)))
      (norm_nonneg _))) ?_
    rw [mul_left_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (leftInclusion E F), norm_nonneg (leftProjection E F)]
  have hX (x : E →L[ℂ] F) (hx : x ∈ V) :
      (rightInclusion E F).comp (x.comp (leftProjection E F)) ∈ W ∧ (leftInclusion E F).comp ((adjoint x).comp (rightProjection E F)) ∈ W := by
    have happ (ε : ℝ) (hε : 0 < ε) := exists_unit_comp A hAc x (h₁ x hx x hx) hε
    constructor
    · refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
      obtain ⟨e, hs, h⟩ := happ (ε / (‖rightInclusion E F‖ * ‖leftProjection E F‖ + 1)) (by positivity)
      refine ⟨_, hgen _ _ (hvec ⟨x, hx⟩) (hbase e), ?_⟩
      have he : (blockVector A C V h₁ h₂ h₃ h₄ ⟨x, hx⟩ * star (blockCornerLeft A C V h₁ h₂ h₃ h₄ e)).val =
          (rightInclusion E F).comp ((x.comp e.val).comp (leftProjection E F)) := by
        rw [← map_star, hs.star_eq]
        rfl
      rw [dist_comm, dist_eq_norm, he]
      have hd : (rightInclusion E F).comp ((x.comp e.val).comp (leftProjection E F)) - (rightInclusion E F).comp (x.comp (leftProjection E F)) =
          (rightInclusion E F).comp ((x.comp e.val - x).comp (leftProjection E F)) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      rw [hd]
      have h' : ‖x.comp e.val - x‖ ≤ ε / (‖rightInclusion E F‖ * ‖leftProjection E F‖ + 1) := h
      refine lt_of_le_of_lt ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _)))
        (norm_nonneg _))) ?_
      rw [mul_left_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (rightInclusion E F), norm_nonneg (leftProjection E F)]
    · refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
      obtain ⟨e, hs, h⟩ := happ (ε / (‖leftInclusion E F‖ * ‖rightProjection E F‖ + 1)) (by positivity)
      refine ⟨_, hgen _ _ (hbase e) (hvec ⟨x, hx⟩), ?_⟩
      have he : (blockCornerLeft A C V h₁ h₂ h₃ h₄ e * star (blockVector A C V h₁ h₂ h₃ h₄ ⟨x, hx⟩)).val =
          (leftInclusion E F).comp ((adjoint (x.comp e.val)).comp (rightProjection E F)) := by
        change ((leftInclusion E F).comp (e.val.comp (leftProjection E F))).comp (star ((rightInclusion E F).comp (x.comp (leftProjection E F)))) = _
        rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_leftProjection,
          adjoint_rightInclusion, hsa e hs]
        rfl
      rw [dist_comm, dist_eq_norm, he]
      have hd : (leftInclusion E F).comp ((adjoint (x.comp e.val)).comp (rightProjection E F)) - (leftInclusion E F).comp ((adjoint x).comp (rightProjection E F)) =
          (leftInclusion E F).comp ((adjoint (x.comp e.val - x)).comp (rightProjection E F)) := by
        rw [map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      rw [hd]
      have h' : ‖adjoint (x.comp e.val - x)‖ ≤ ε / (‖leftInclusion E F‖ * ‖rightProjection E F‖ + 1) := by
        rw [LinearIsometryEquiv.norm_map]
        exact h
      refine lt_of_le_of_lt ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _)))
        (norm_nonneg _))) ?_
      rw [mul_left_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (leftInclusion E F), norm_nonneg (rightProjection E F)]
  have hC (c : F →L[ℂ] F) (hc : c ∈ C) :
      (rightInclusion E F).comp (c.comp (rightProjection E F)) ∈ W := by
    refine mem_of_mem_closure_span (fun p : ι × ι => (g p.1).comp (adjoint (g p.2)))
      (fun c => (rightInclusion E F).comp ((c).comp (rightProjection E F)) ∈ W)
      (hcl.preimage (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)))
      (fun p => ?_) ?_ (fun a b ha hb => ?_) (fun r a ha => ?_) c (hdense c hc)
    · have h := hgen _ _ (hvec ⟨_, hg p.1⟩) (hvec ⟨_, hg p.2⟩)
      have he : (blockVector A C V h₁ h₂ h₃ h₄ ⟨_, hg p.1⟩ *
          star (blockVector A C V h₁ h₂ h₃ h₄ ⟨_, hg p.2⟩)).val =
          (rightInclusion E F).comp (((g p.1).comp (adjoint (g p.2))).comp (rightProjection E F)) := by
        change ((rightInclusion E F).comp ((g p.1).comp (leftProjection E F))).comp
          (star ((rightInclusion E F).comp ((g p.2).comp (leftProjection E F)))) = _
        rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftProjection,
          adjoint_rightInclusion]
        rfl
      exact he ▸ h
    · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact zero_mem _
    · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact add_mem ha hb
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      exact Submodule.smul_mem _ _ ha
  have hz := z.property
  have h₁ := hA _ hz.1
  have h₂ := (hX _ hz.2.1).1
  have h₃ := (hX _ hz.2.2.1).2
  rw [adjoint_adjoint] at h₃
  have h₄ := hC _ hz.2.2.2
  rw [block_decomposition z.val]
  exact add_mem (add_mem (add_mem h₁ h₃) h₂) h₄

theorem mem_blockColumnSpan_right (hCc : IsClosed (C : Set (F →L[ℂ] F)))
    {ι : Type*} (g : ι → E →L[ℂ] F) (hg : ∀ i, g i ∈ V)
    (hdense : ∀ a ∈ A, a ∈
      (Submodule.span ℂ (range fun p : ι × ι => (adjoint (g p.1)).comp (g p.2))).topologicalClosure)
    (z : blockAlgebra A C V h₁ h₂ h₃ h₄) :
    z.val ∈ blockColumnSpan A C V h₁ h₂ h₃ h₄
      (range (blockCornerRight A C V h₁ h₂ h₃ h₄) ∪
        range fun x => star (blockVector A C V h₁ h₂ h₃ h₄ x)) := by
  set S := range (blockCornerRight A C V h₁ h₂ h₃ h₄) ∪
        range fun x => star (blockVector A C V h₁ h₂ h₃ h₄ x) with hS
  change z.val ∈ blockColumnSpan A C V h₁ h₂ h₃ h₄ S
  set W := blockColumnSpan A C V h₁ h₂ h₃ h₄ S with hW
  have hcl : IsClosed (W : Set (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F))) :=
    Submodule.isClosed_topologicalClosure _
  have hgen (u v : blockAlgebra A C V h₁ h₂ h₃ h₄) (hu : u ∈ S)
      (hv : v ∈ S) : (u * star v).val ∈ W :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)
  have hind (e : C) :
      blockCornerRight A C V h₁ h₂ h₃ h₄ e ∈ S :=
    Or.inl ⟨e, rfl⟩
  have hvec (x : V) :
      star (blockVector A C V h₁ h₂ h₃ h₄ x) ∈ S :=
    Or.inr ⟨x, rfl⟩
  have hsa (e : C) (he : IsSelfAdjoint e) : adjoint e.val = e.val := by
    rw [← star_eq_adjoint]
    exact congrArg Subtype.val he.star_eq
  have hC (c : F →L[ℂ] F) (hc : c ∈ C) :
      (rightInclusion E F).comp (c.comp (rightProjection E F)) ∈ W := by
    refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    let c' : C := ⟨c, hc⟩
    obtain ⟨e, hs, -, h, -⟩ := exists_selfAdjoint_unit c'
      (show 0 < ε / (‖rightInclusion E F‖ * ‖rightProjection E F‖ + 1) by positivity)
    refine ⟨_, hgen _ _ (hind c') (hind e), ?_⟩
    have he : (blockCornerRight A C V h₁ h₂ h₃ h₄ c' * star (blockCornerRight A C V h₁ h₂ h₃ h₄ e)).val =
        (rightInclusion E F).comp ((c.comp e.val).comp (rightProjection E F)) := by
      rw [← map_star, ← map_mul, hs.star_eq]
      rfl
    rw [dist_comm, dist_eq_norm, he]
    have hd : (rightInclusion E F).comp ((c.comp e.val).comp (rightProjection E F)) - (rightInclusion E F).comp (c.comp (rightProjection E F)) =
        (rightInclusion E F).comp ((c.comp e.val - c).comp (rightProjection E F)) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [hd]
    have h' : ‖c.comp e.val - c‖ ≤ ε / (‖rightInclusion E F‖ * ‖rightProjection E F‖ + 1) := h
    refine lt_of_le_of_lt ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _)))
      (norm_nonneg _))) ?_
    rw [mul_left_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (rightInclusion E F), norm_nonneg (rightProjection E F)]
  have hX (x : E →L[ℂ] F) (hx : x ∈ V) :
      (rightInclusion E F).comp (x.comp (leftProjection E F)) ∈ W ∧ (leftInclusion E F).comp ((adjoint x).comp (rightProjection E F)) ∈ W := by
    have happ (ε : ℝ) (hε : 0 < ε) := exists_unit_comp C hCc (adjoint x)
      (by
        rw [adjoint_adjoint]
        exact h₄ x hx x hx) hε
    constructor
    · refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
      obtain ⟨e, hs, h⟩ := happ (ε / (‖rightInclusion E F‖ * ‖leftProjection E F‖ + 1)) (by positivity)
      refine ⟨_, hgen _ _ (hind e) (hvec ⟨x, hx⟩), ?_⟩
      have he : (blockCornerRight A C V h₁ h₂ h₃ h₄ e * star (star (blockVector A C V h₁ h₂ h₃ h₄ ⟨x, hx⟩))).val =
          (rightInclusion E F).comp ((e.val.comp x).comp (leftProjection E F)) := by
        rw [star_star]
        rfl
      rw [dist_comm, dist_eq_norm, he]
      have hd : (rightInclusion E F).comp ((e.val.comp x).comp (leftProjection E F)) - (rightInclusion E F).comp (x.comp (leftProjection E F)) =
          (rightInclusion E F).comp ((e.val.comp x - x).comp (leftProjection E F)) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      rw [hd]
      have h' : ‖e.val.comp x - x‖ ≤ ε / (‖rightInclusion E F‖ * ‖leftProjection E F‖ + 1) := by
        rw [← LinearIsometryEquiv.norm_map (adjoint (𝕜 := ℂ) (E := E) (F := F)),
          map_sub, adjoint_comp, hsa e hs]
        exact h
      refine lt_of_le_of_lt ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _)))
        (norm_nonneg _))) ?_
      rw [mul_left_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (rightInclusion E F), norm_nonneg (leftProjection E F)]
    · refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
      obtain ⟨e, hs, h⟩ := happ (ε / (‖leftInclusion E F‖ * ‖rightProjection E F‖ + 1)) (by positivity)
      refine ⟨_, hgen _ _ (hvec ⟨x, hx⟩) (hind e), ?_⟩
      have he : (star (blockVector A C V h₁ h₂ h₃ h₄ ⟨x, hx⟩) * star (blockCornerRight A C V h₁ h₂ h₃ h₄ e)).val =
          (leftInclusion E F).comp (((adjoint x).comp e.val).comp (rightProjection E F)) := by
        rw [← map_star, hs.star_eq]
        change (star ((rightInclusion E F).comp (x.comp (leftProjection E F)))).comp ((rightInclusion E F).comp (e.val.comp (rightProjection E F))) = _
        rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftProjection,
          adjoint_rightInclusion]
        rfl
      rw [dist_comm, dist_eq_norm, he]
      have hd : (leftInclusion E F).comp (((adjoint x).comp e.val).comp (rightProjection E F)) - (leftInclusion E F).comp ((adjoint x).comp (rightProjection E F)) =
          (leftInclusion E F).comp (((adjoint x).comp e.val - adjoint x).comp (rightProjection E F)) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      rw [hd]
      have h' : ‖(adjoint x).comp e.val - adjoint x‖ ≤ ε / (‖leftInclusion E F‖ * ‖rightProjection E F‖ + 1) := h
      refine lt_of_le_of_lt ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _)))
        (norm_nonneg _))) ?_
      rw [mul_left_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (leftInclusion E F), norm_nonneg (rightProjection E F)]
  have hA (a : E →L[ℂ] E) (ha : a ∈ A) :
      (leftInclusion E F).comp (a.comp (leftProjection E F)) ∈ W := by
    refine mem_of_mem_closure_span (fun p : ι × ι => (adjoint (g p.1)).comp (g p.2))
      (fun a => (leftInclusion E F).comp ((a).comp (leftProjection E F)) ∈ W)
      (hcl.preimage (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)))
      (fun p => ?_) ?_ (fun a b ha hb => ?_) (fun r a ha => ?_) a (hdense a ha)
    · have h := hgen _ _ (hvec ⟨_, hg p.1⟩) (hvec ⟨_, hg p.2⟩)
      have he : (star (blockVector A C V h₁ h₂ h₃ h₄ ⟨_, hg p.1⟩) *
          star (star (blockVector A C V h₁ h₂ h₃ h₄ ⟨_, hg p.2⟩))).val =
          (leftInclusion E F).comp (((adjoint (g p.1)).comp (g p.2)).comp (leftProjection E F)) := by
        rw [star_star]
        change (star ((rightInclusion E F).comp ((g p.1).comp (leftProjection E F)))).comp
          ((rightInclusion E F).comp ((g p.2).comp (leftProjection E F))) = _
        rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_leftProjection,
          adjoint_rightInclusion]
        rfl
      exact he ▸ h
    · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact zero_mem _
    · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact add_mem ha hb
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      exact Submodule.smul_mem _ _ ha
  have hz := z.property
  have h₁ := hA _ hz.1
  have h₂ := (hX _ hz.2.1).1
  have h₃ := (hX _ hz.2.2.1).2
  rw [adjoint_adjoint] at h₃
  have h₄ := hC _ hz.2.2.2
  rw [block_decomposition z.val]
  exact add_mem (add_mem (add_mem h₁ h₃) h₂) h₄

end Block

end Sum

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [CompactSpace L]

local instance linkingCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]
  {D : Type u} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local instance inducedStronglyContinuous : (inducedAction L β).StronglyContinuous :=
  inferInstance

abbrev baseAlgebra : NonUnitalStarSubalgebra ℂ (Lp H 2 ν →L[ℂ] Lp H 2 ν) :=
  reducedHaarStarSubalgebra β ν π.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le π)
    (map_star π)

abbrev inducedAlgebra : NonUnitalStarSubalgebra ℂ (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  reducedHaarStarSubalgebra (inducedAction L β) μ (pointRepresentation L β π 1).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (pointRepresentation L β π 1))
    (map_star (pointRepresentation L β π 1))

def vectorSpace : Submodule ℂ (Lp H 2 ν →L[ℂ] Lp H 2 μ) :=
  (Submodule.span ℂ (range (creation μ L ν β π))).topologicalClosure

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure ν] in
theorem isClosed_baseAlgebra : IsClosed (baseAlgebra L ν β π : Set (Lp H 2 ν →L[ℂ] Lp H 2 ν)) :=
  isClosed_closure

omit [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
theorem isClosed_inducedAlgebra :
    IsClosed (inducedAlgebra μ L β π : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) :=
  isClosed_closure

omit [LocallyCompactSpace G] [IsProbabilityMeasure ν] [ν.InnerRegular] [β.PreservesStar] [InnerRegular μ] in
theorem isClosed_vectorSpace :
    IsClosed (vectorSpace μ L ν β π : Set (Lp H 2 ν →L[ℂ] Lp H 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure ν] in
theorem baseIntegrated_mem (f : HaarCrossedProduct β ν) :
    baseIntegrated L ν β π f ∈ baseAlgebra L ν β π :=
  subset_closure ⟨f, rfl⟩

omit [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
theorem inducedIntegrated_mem (f : HaarCrossedProduct (inducedAction L β) μ) :
    inducedIntegrated μ L β π f ∈ inducedAlgebra μ L β π :=
  subset_closure ⟨f, rfl⟩

omit [LocallyCompactSpace G] [IsProbabilityMeasure ν] [ν.InnerRegular] [β.PreservesStar] [InnerRegular μ] in
theorem creation_mem (ξ : C_c(G, D)) : creation μ L ν β π ξ ∈ vectorSpace μ L ν β π :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, rfl⟩)

omit [MeasurableSpace G] [BorelSpace G] [ν.InnerRegular] [β.PreservesStar] in
theorem denseRange_baseElement : DenseRange (baseElement L ν β : C(L, D) → HaarCrossedProduct β ν) := by
  have h := ContinuousMap.toLp_denseRange (α := L) (E := D) (p := 1) ν ℂ ENNReal.one_ne_top
  have he : (baseElement L ν β : C(L, D) → HaarCrossedProduct β ν) =
      fun f => (ContinuousMap.toLp (E := D) 1 ν ℂ f : Lp D 1 ν) := by
    funext f
    refine HaarCrossedProduct.ext ?_
    exact (HaarCrossedProduct.coe_ofIntegrable _ _).trans
      (ContinuousMap.coeFn_toLp (E := D) (p := 1) ν (𝕜 := ℂ) f).symm
  rw [he]
  exact h

omit [μ.InnerRegular] [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
theorem denseRange_inducedElement :
    DenseRange (inducedElement μ L β : C_c(G, Induced L β) →
      HaarCrossedProduct (inducedAction L β) μ) := by
  intro f
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  obtain ⟨g, hg, hsub, hgc, hgi⟩ :=
    (HaarCrossedProduct.integrable f).exists_hasCompactSupport_integral_sub_le (half_pos hε)
  refine ⟨_, ⟨⟨⟨g, hgc⟩, hg⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, HaarCrossedProduct.norm_eq]
  refine lt_of_le_of_lt (le_of_eq_of_le (integral_congr_ae ?_) hsub) (half_lt_self hε)
  have hs : ((f - inducedElement μ L β ⟨⟨g, hgc⟩, hg⟩ :
      HaarCrossedProduct (inducedAction L β) μ) : G → Induced L β) =ᵐ[μ]
      fun x => f x - inducedElement μ L β ⟨⟨g, hgc⟩, hg⟩ x :=
    Lp.coeFn_sub (show Lp (Induced L β) 1 μ from f)
      (show Lp (Induced L β) 1 μ from inducedElement μ L β ⟨⟨g, hgc⟩, hg⟩)
  have hae : (inducedElement μ L β ⟨⟨g, hgc⟩, hg⟩ : G → Induced L β) =ᵐ[μ] g :=
    HaarCrossedProduct.coe_ofIntegrable _ _
  filter_upwards [hs, hae] with x h₁ h₂
  rw [h₁, h₂]

omit [InnerRegular μ] in
theorem adjoint_comp_mem_baseAlgebra {y z : Lp H 2 ν →L[ℂ] Lp H 2 μ}
    (hy : y ∈ vectorSpace μ L ν β π) (hz : z ∈ vectorSpace μ L ν β π) :
    (adjoint y).comp z ∈ baseAlgebra L ν β π :=
  adjoint_comp_mem_of_generators (creation μ L ν β π) (baseAlgebra L ν β π)
    (isClosed_baseAlgebra L ν β π) (fun ξ η => by
      rw [adjoint_creation_comp_creation]
      exact baseIntegrated_mem L ν β π _) y z hy hz

omit [μ.InnerRegular] in
theorem comp_mem_vectorSpace_right {x : Lp H 2 ν →L[ℂ] Lp H 2 μ} {a : Lp H 2 ν →L[ℂ] Lp H 2 ν}
    (hx : x ∈ vectorSpace μ L ν β π) (ha : a ∈ baseAlgebra L ν β π) :
    x.comp a ∈ vectorSpace μ L ν β π := by
  have hgen (ξ : C_c(G, D)) (f : HaarCrossedProduct β ν) :
      (creation μ L ν β π ξ).comp (baseIntegrated L ν β π f) ∈ vectorSpace μ L ν β π := by
    refine (denseRange_baseElement L ν β).induction_on
      (p := fun f => (creation μ L ν β π ξ).comp (baseIntegrated L ν β π f) ∈
        vectorSpace μ L ν β π) f ?_ fun g => ?_
    · exact (isClosed_vectorSpace μ L ν β π).preimage (continuous_const.clm_comp
        ((baseCovariant L ν β π).integratedHaar ν).continuous)
    · rw [creation_comp_integrated]
      exact creation_mem μ L ν β π _
  have hleft (ξ : C_c(G, D)) : (creation μ L ν β π ξ).comp a ∈ vectorSpace μ L ν β π := by
    refine closure_minimal (t := {a | (creation μ L ν β π ξ).comp a ∈ vectorSpace μ L ν β π})
      ?_ ((isClosed_vectorSpace μ L ν β π).preimage (continuous_const.clm_comp continuous_id)) ha
    rintro _ ⟨f, rfl⟩
    exact hgen ξ f
  exact comp_mem_closure_span_right (creation μ L ν β π) a hleft x hx

omit [ν.InnerRegular] in
theorem comp_mem_vectorSpace_left {c : Lp H 2 μ →L[ℂ] Lp H 2 μ} {x : Lp H 2 ν →L[ℂ] Lp H 2 μ}
    (hc : c ∈ inducedAlgebra μ L β π) (hx : x ∈ vectorSpace μ L ν β π) :
    c.comp x ∈ vectorSpace μ L ν β π := by
  have hgen (ξ : C_c(G, D)) (f : HaarCrossedProduct (inducedAction L β) μ) :
      (inducedIntegrated μ L β π f).comp (creation μ L ν β π ξ) ∈ vectorSpace μ L ν β π := by
    refine (denseRange_inducedElement μ L β).induction_on
      (p := fun f => (inducedIntegrated μ L β π f).comp (creation μ L ν β π ξ) ∈
        vectorSpace μ L ν β π) f ?_ fun Φ => ?_
    · exact (isClosed_vectorSpace μ L ν β π).preimage
        (((inducedCovariant μ L β π).integratedHaar μ).continuous.clm_comp continuous_const)
    · rw [integrated_comp_creation]
      exact creation_mem μ L ν β π _
  have hright (ξ : C_c(G, D)) : c.comp (creation μ L ν β π ξ) ∈ vectorSpace μ L ν β π := by
    refine closure_minimal (t := {d : Lp H 2 μ →L[ℂ] Lp H 2 μ |
        d.comp (creation μ L ν β π ξ) ∈ vectorSpace μ L ν β π})
      ?_ ((isClosed_vectorSpace μ L ν β π).preimage
        (show Continuous fun c : Lp H 2 μ →L[ℂ] Lp H 2 μ => c.comp (creation μ L ν β π ξ) from
          continuous_id.clm_comp continuous_const)) hc
    rintro _ ⟨f, rfl⟩
    exact hgen ξ f
  exact comp_mem_closure_span_left (creation μ L ν β π) c hright x hx

omit [ν.InnerRegular] in
theorem comp_adjoint_mem_inducedAlgebra {y z : Lp H 2 ν →L[ℂ] Lp H 2 μ}
    (hy : y ∈ vectorSpace μ L ν β π) (hz : z ∈ vectorSpace μ L ν β π) :
    y.comp (adjoint z) ∈ inducedAlgebra μ L β π :=
  comp_adjoint_mem_of_generators (creation μ L ν β π) (inducedAlgebra μ L β π)
    (isClosed_inducedAlgebra μ L β π) (fun ξ η => by
      rw [creation_comp_adjoint_creation]
      exact inducedIntegrated_mem μ L β π _) y z hy hz

abbrev LinkingSpace := WithLp 2 (Lp H 2 ν × Lp H 2 μ)

local notation "J₁" => leftInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "J₂" => rightInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "P₁" => leftProjection (Lp H 2 ν) (Lp H 2 μ)
local notation "P₂" => rightProjection (Lp H 2 ν) (Lp H 2 μ)

def linkingAlgebra : NonUnitalStarSubalgebra ℂ
    (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) :=
  blockAlgebra (baseAlgebra L ν β π) (inducedAlgebra μ L β π) (vectorSpace μ L ν β π)
    (fun _ hy _ hz => adjoint_comp_mem_baseAlgebra μ L ν β π hy hz)
    (fun _ hx _ ha => comp_mem_vectorSpace_right μ L ν β π hx ha)
    (fun _ hc _ hx => comp_mem_vectorSpace_left μ L ν β π hc hx)
    (fun _ hy _ hz => comp_adjoint_mem_inducedAlgebra μ L ν β π hy hz)

theorem isClosed_linkingAlgebra : IsClosed (linkingAlgebra μ L ν β π :
    Set (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H))) := by
  have h₁ : Continuous fun z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) =>
      (P₁).comp (z.comp J₁) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have h₂ : Continuous fun z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) =>
      (P₂).comp (z.comp J₁) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have h₃ : Continuous fun z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) =>
      adjoint ((P₁).comp (z.comp J₂)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Lp H 2 μ) (F := Lp H 2 ν)).continuous.comp
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have h₄ : Continuous fun z : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) =>
      (P₂).comp (z.comp J₂) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact ((isClosed_baseAlgebra L ν β π).preimage h₁).inter
    (((isClosed_vectorSpace μ L ν β π).preimage h₂).inter
      (((isClosed_vectorSpace μ L ν β π).preimage h₃).inter
        ((isClosed_inducedAlgebra μ L β π).preimage h₄)))

theorem base_block_mem (a : Lp H 2 ν →L[ℂ] Lp H 2 ν) (ha : a ∈ baseAlgebra L ν β π) :
    (J₁).comp (a.comp P₁) ∈ linkingAlgebra μ L ν β π :=
  block_mem_left _ _ _ _ _ _ _ a ha

theorem induced_block_mem (c : Lp H 2 μ →L[ℂ] Lp H 2 μ) (hc : c ∈ inducedAlgebra μ L β π) :
    (J₂).comp (c.comp P₂) ∈ linkingAlgebra μ L ν β π :=
  block_mem_right _ _ _ _ _ _ _ c hc

theorem vector_block_mem (x : Lp H 2 ν →L[ℂ] Lp H 2 μ) (hx : x ∈ vectorSpace μ L ν β π) :
    (J₂).comp (x.comp P₁) ∈ linkingAlgebra μ L ν β π :=
  block_mem_vector _ _ _ _ _ _ _ x hx

abbrev Linking := linkingAlgebra μ L ν β π

def baseCornerMap : baseAlgebra L ν β π →⋆ₙₐ[ℂ] Linking μ L ν β π :=
  blockCornerLeft _ _ _ _ _ _ _

def inducedCornerMap : inducedAlgebra μ L β π →⋆ₙₐ[ℂ] Linking μ L ν β π :=
  blockCornerRight _ _ _ _ _ _ _

def vectorElement (x : vectorSpace μ L ν β π) : Linking μ L ν β π :=
  blockVector _ _ _ _ _ _ _ x

def baseProjectionOperator :
    LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) :=
  (J₁).comp P₁

def inducedProjectionOperator :
    LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) :=
  (J₂).comp P₂

def baseColumns : Set (Linking μ L ν β π) :=
  range (baseCornerMap μ L ν β π) ∪ range (vectorElement μ L ν β π)

def inducedColumns : Set (Linking μ L ν β π) :=
  range (inducedCornerMap μ L ν β π) ∪ range fun x => star (vectorElement μ L ν β π x)

local instance baseAlgebraCStar : NonUnitalCStarAlgebra (baseAlgebra L ν β π) :=
  closedSubalgebraCStar _ (isClosed_baseAlgebra L ν β π)

local instance inducedAlgebraCStar : NonUnitalCStarAlgebra (inducedAlgebra μ L β π) :=
  closedSubalgebraCStar _ (isClosed_inducedAlgebra μ L β π)

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure ν] in
theorem mem_closure_comp_base_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (x : Lp H 2 ν →L[ℂ] F) (hx : (adjoint x).comp x ∈ baseAlgebra L ν β π)
    {ε : ℝ} (hε : 0 < ε) : ∃ e : baseAlgebra L ν β π, IsSelfAdjoint e ∧ ‖x.comp e.val - x‖ ≤ ε :=
  exists_unit_comp (baseAlgebra L ν β π) (isClosed_baseAlgebra L ν β π) x hx hε

omit [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
theorem mem_closure_comp_induced_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (x : Lp H 2 μ →L[ℂ] F) (hx : (adjoint x).comp x ∈ inducedAlgebra μ L β π)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : inducedAlgebra μ L β π, IsSelfAdjoint e ∧ ‖x.comp e.val - x‖ ≤ ε :=
  exists_unit_comp (inducedAlgebra μ L β π) (isClosed_inducedAlgebra μ L β π) x hx hε

def columnSpan (S : Set (Linking μ L ν β π)) : Submodule ℂ
    (LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H)) :=
  (Submodule.span ℂ (image2 (fun u v : Linking μ L ν β π => (u * star v).val) S S)).topologicalClosure

theorem linking_mem_baseColumnSpan (z : Linking μ L ν β π) :
    z.val ∈ columnSpan μ L ν β π (baseColumns μ L ν β π) := by
  refine mem_blockColumnSpan_left (baseAlgebra L ν β π) (inducedAlgebra μ L β π)
    (vectorSpace μ L ν β π) _ _ _ _ (isClosed_baseAlgebra L ν β π)
    (creation μ L ν β π) (creation_mem μ L ν β π) (fun c hc => ?_) z
  change c ∈ (inducedSpan μ L ν β π).topologicalClosure
  refine closure_minimal (t := {c | c ∈ (inducedSpan μ L ν β π).topologicalClosure}) ?_
    (Submodule.isClosed_topologicalClosure _) hc
  rintro _ ⟨f, rfl⟩
  refine (denseRange_inducedElement μ L β).induction_on
    (p := fun f => inducedIntegrated μ L β π f ∈ (inducedSpan μ L ν β π).topologicalClosure) f
    ?_ fun Φ => inducedIntegrated_mem_closure μ L ν β π Φ
  exact (Submodule.isClosed_topologicalClosure _).preimage
    ((inducedCovariant μ L β π).integratedHaar μ).continuous

theorem linking_mem_inducedColumnSpan (z : Linking μ L ν β π) :
    z.val ∈ columnSpan μ L ν β π (inducedColumns μ L ν β π) := by
  refine mem_blockColumnSpan_right (baseAlgebra L ν β π) (inducedAlgebra μ L β π)
    (vectorSpace μ L ν β π) _ _ _ _ (isClosed_inducedAlgebra μ L β π)
    (creation μ L ν β π) (creation_mem μ L ν β π) (fun a ha => ?_) z
  change a ∈ (baseSpan μ L ν β π).topologicalClosure
  refine closure_minimal (t := {a | a ∈ (baseSpan μ L ν β π).topologicalClosure}) ?_
    (Submodule.isClosed_topologicalClosure _) ha
  rintro _ ⟨f, rfl⟩
  refine (denseRange_baseElement L ν β).induction_on
    (p := fun f => baseIntegrated L ν β π f ∈ (baseSpan μ L ν β π).topologicalClosure) f
    ?_ fun g => baseIntegrated_mem_closure μ L ν β π g
  exact (Submodule.isClosed_topologicalClosure _).preimage
    ((baseCovariant L ν β π).integratedHaar ν).continuous

end Bost.Criterion.Haar.Green
