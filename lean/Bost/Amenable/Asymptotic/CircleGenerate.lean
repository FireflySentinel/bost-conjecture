module

public import Bost.Amenable.Asymptotic.CircleFunction
public import Bost.Amenable.Asymptotic.RangeIdeal
public import Bost.Analytic.C0CoefficientTensor
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement OAI.Pureness

theorem mem_elemental_circleGenerator (f : C₀(openCube 1, ℂ)) :
    f ∈ NonUnitalStarAlgebra.elemental ℂ circleGenerator := by
  have : IsStarNormal circleGenerator := ⟨(mul_comm _ _ : star circleGenerator * circleGenerator =
    circleGenerator * star circleGenerator)⟩
  have hsph (x : openCube 1) : circleGenerator x + 1 ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, circleGenerator_apply, sub_add_cancel, Complex.norm_exp]
    simp
  let h : ℂ → ℂ := fun z => circleFunction f (z + 1)
  have hh0 : h 0 = 0 := by
    change circleFunction f (0 + 1) = 0
    have e := circleFunction_exp f (r := 0) ⟨le_rfl, zero_lt_one⟩
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, circleProfile_zero] at e
    rwa [zero_add]
  have hhc : ContinuousOn h (quasispectrum ℂ circleGenerator) := by
    refine (continuousOn_circleFunction f).comp (continuous_add_const 1).continuousOn
      fun z hz => ?_
    have hsub : quasispectrum ℂ circleGenerator ⊆ {z : ℂ | z + 1 ∈ Metric.sphere (0 : ℂ) 1} := by
      intro w hw
      by_contra hn
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hn (by
          change (0 : ℂ) + 1 ∈ Metric.sphere (0 : ℂ) 1
          rw [zero_add, mem_sphere_zero_iff_norm, norm_one])
      apply hw (IsUnit.mk0 w hw0)
      have hd (x : openCube 1) : (1 : ℂ) - w⁻¹ * circleGenerator x ≠ 0 := by
        intro h0
        apply hn
        have h1 : circleGenerator x = w := by
          have h2 := congrArg (w * ·) (sub_eq_zero.mp h0)
          simp only [mul_one, mul_inv_cancel_left₀ hw0] at h2
          exact h2.symm
        change w + 1 ∈ Metric.sphere (0 : ℂ) 1
        rw [← h1]
        exact hsph x
      have hbc : ContinuousOn (fun z : ℂ => z / (w - z)) (range circleGenerator ∪ {0}) := by
        refine continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun z hz => ?_
        refine sub_ne_zero.mpr fun e => ?_
        rcases hz with ⟨x, rfl⟩ | hz
        · apply hd x
          change w = circleGenerator x at e
          rw [← e, inv_mul_cancel₀ hw0, sub_self]
        · exact hw0 (e.trans hz)
      let q : C₀(openCube 1, ℂ) :=
        ⟨⟨fun x => circleGenerator x / (w - circleGenerator x),
          hbc.comp_continuous circleGenerator.continuous fun x => Or.inl (mem_range_self x)⟩, by
          have h := ((hbc.continuousWithinAt (Or.inr rfl)).tendsto).comp
            (tendsto_nhdsWithin_iff.mpr ⟨zero_at_infty circleGenerator,
              Eventually.of_forall fun x => Or.inl (mem_range_self x)⟩)
          rwa [zero_div] at h⟩
      have key (x : openCube 1) : (1 - w⁻¹ * circleGenerator x) * (1 + q x) = 1 := by
        have hwg : w - circleGenerator x ≠ 0 := by
          refine sub_ne_zero.mpr fun e => hd x ?_
          rw [← e, inv_mul_cancel₀ hw0, sub_self]
        change (1 - w⁻¹ * circleGenerator x) *
          (1 + circleGenerator x / (w - circleGenerator x)) = 1
        field_simp
        ring
      have hu (x : openCube 1) :
          (-((IsUnit.mk0 w hw0).unit⁻¹ • circleGenerator) : C₀(openCube 1, ℂ)) x =
            -(w⁻¹ * circleGenerator x) := by
        change -((((IsUnit.mk0 w hw0).unit⁻¹ : ℂˣ) : ℂ) * circleGenerator x) = _
        rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
      refine isQuasiregular_iff.mpr ⟨q, ?_, ?_⟩
      all_goals
        refine ZeroAtInftyContinuousMap.ext fun x => ?_
        have hk := key x
      · change q x + (-((IsUnit.mk0 w hw0).unit⁻¹ • circleGenerator) : C₀(openCube 1, ℂ)) x +
          (-((IsUnit.mk0 w hw0).unit⁻¹ • circleGenerator) : C₀(openCube 1, ℂ)) x * q x = 0
        rw [hu]
        linear_combination hk
      · change (-((IsUnit.mk0 w hw0).unit⁻¹ • circleGenerator) : C₀(openCube 1, ℂ)) x + q x +
          q x * (-((IsUnit.mk0 w hw0).unit⁻¹ • circleGenerator) : C₀(openCube 1, ℂ)) x = 0
        rw [hu]
        linear_combination hk
    exact hsub hz
  have hf : cfcₙ h circleGenerator = f := by
    refine ZeroAtInftyContinuousMap.ext fun x => ?_
    let ev : C₀(openCube 1, ℂ) →⋆ₙₐ[ℂ] ℂ :=
      { toFun := fun k => k x
        map_smul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        map_star' := fun _ => rfl }
    have hevc : Continuous ev := (continuous_eval_const x).comp
      (ZeroAtInftyContinuousMap.isometry_toBCF.continuous)
    have hn : IsStarNormal (ev circleGenerator) := ⟨mul_comm _ _⟩
    have hsubx : quasispectrum ℂ (circleGenerator x) ⊆ {z : ℂ | z + 1 ∈ Metric.sphere (0 : ℂ) 1} := by
      intro z hz
      rw [quasispectrum_eq_spectrum_union_zero] at hz
      rcases hz with hz | hz
      · have hz' : z = circleGenerator x := by
          have h2 : spectrum ℂ (circleGenerator x) = {circleGenerator x} :=
            spectrum.scalar_eq (circleGenerator x)
          rwa [h2] at hz
        rw [hz']
        exact hsph x
      · rw [hz]
        change (0 : ℂ) + 1 ∈ Metric.sphere (0 : ℂ) 1
        rw [zero_add, mem_sphere_zero_iff_norm, norm_one]
    have e := NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) ev h circleGenerator hhc hh0 hevc
      inferInstance hn
    change ev (cfcₙ h circleGenerator) = f x
    rw [e]
    have hcx : ContinuousOn h (quasispectrum ℂ (circleGenerator x)) :=
      (continuousOn_circleFunction f).comp (continuous_add_const 1).continuousOn hsubx
    have e2 : cfcₙ h (ev circleGenerator) = h (circleGenerator x) := by
      change cfcₙ h (circleGenerator x) = _
      rw [cfcₙ_eq_cfc (hf := hcx) (hf0 := hh0)]
      rw [show (circleGenerator x : ℂ) = algebraMap ℂ ℂ (circleGenerator x) from rfl,
        cfc_algebraMap]
      rfl
    rw [e2]
    change circleFunction f (circleGenerator x + 1) = f x
    rw [circleGenerator_apply, sub_add_cancel, circleFunction_exp f
      ⟨(openCube_one_coord x).1.le, (openCube_one_coord x).2⟩]
    exact extendZero_apply cubeCoordinate isOpenEmbedding_cubeCoordinate f x
  rw [← hf]
  exact cfcₙ_mem_elemental h circleGenerator

theorem eq_of_eq_on_circleGenerator {A Q : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (Φ Ψ : C₀(openCube 1, A) →⋆ₙₐ[ℂ] Q)
    (h : ∀ a, Φ (scalarCoefficientSection circleGenerator a) =
      Ψ (scalarCoefficientSection circleGenerator a)) : Φ = Ψ := by
  have : LocallyCompactSpace (openCube 1) := isOpen_openCube_one.locallyCompactSpace
  have hΦc : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le Φ x).trans_eq (one_mul _).symm
  have hΨc : Continuous Ψ := AddMonoidHomClass.continuous_of_bound Ψ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le Ψ x).trans_eq (one_mul _).symm
  have hsc (a : A) : Continuous fun f : C₀(openCube 1, ℂ) => scalarCoefficientSection f a := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖a‖₊) fun f g => ?_).continuous
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _)
      dist_nonneg)).mpr fun x => ?_
    change dist (f x • a) (g x • a) ≤ ‖a‖ * dist f.toBCF g.toBCF
    rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x) (norm_nonneg _)
  let E (a : A) : C₀(openCube 1, ℂ) → Prop := fun f =>
    Φ (scalarCoefficientSection f a) = Ψ (scalarCoefficientSection f a)
  let : PartialOrder A := CStarAlgebra.spectralOrder _
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  let e := CStarAlgebra.approximateUnit A
  have he := CStarAlgebra.increasingApproximateUnit A
  have : e.NeBot := he.neBot
  let F : NonUnitalStarSubalgebra ℂ C₀(openCube 1, ℂ) :=
    { carrier := {f | ∀ a, E a f}
      add_mem' := fun {f g} hf hg a => by
        have hs : scalarCoefficientSection (f + g) a =
            scalarCoefficientSection f a + scalarCoefficientSection g a :=
          ZeroAtInftyContinuousMap.ext fun x => add_smul _ _ _
        change Φ _ = Ψ _
        rw [hs, map_add, map_add, hf a, hg a]
      zero_mem' := fun a => by
        have hs : scalarCoefficientSection (0 : C₀(openCube 1, ℂ)) a = 0 :=
          ZeroAtInftyContinuousMap.ext fun x => zero_smul _ _
        change Φ _ = Ψ _
        rw [hs, map_zero, map_zero]
      smul_mem' := fun c f hf a => by
        have hs : scalarCoefficientSection (c • f) a = c • scalarCoefficientSection f a := by
          refine ZeroAtInftyContinuousMap.ext fun x => ?_
          change (c • f x) • a = c • f x • a
          exact smul_assoc _ _ _
        change Φ _ = Ψ _
        rw [hs, map_smul, map_smul, hf a]
      mul_mem' := fun {f g} hf hg a => by
        have hprod (b : A) : E (b * a) (f * g) := by
          have hs : scalarCoefficientSection (f * g) (b * a) =
              scalarCoefficientSection f b * scalarCoefficientSection g a :=
            ZeroAtInftyContinuousMap.ext fun x => (smul_mul_smul_comm (f x) b (g x) a).symm
          change Φ _ = Ψ _
          rw [hs, map_mul, map_mul, hf b, hg a]
        have hc : IsClosed {b : A | E b (f * g)} := by
          have hb : Continuous fun b : A => scalarCoefficientSection (f * g) b := by
            refine (LipschitzWith.of_dist_le_mul (K := ‖f * g‖₊) fun b b' => ?_).continuous
            rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
            refine (BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _)
              dist_nonneg)).mpr fun x => ?_
            change dist ((f * g) x • b) ((f * g) x • b') ≤ ‖f * g‖ * dist b b'
            rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right ((f * g).toBCF.norm_coe_le_norm x) dist_nonneg
          exact isClosed_eq (hΦc.comp hb) (hΨc.comp hb)
        exact hc.mem_of_tendsto (he.tendsto_mul_right a)
          (Eventually.of_forall fun b => hprod b)
      star_mem' := fun {f} hf a => by
        have hs : scalarCoefficientSection (star f) a =
            star (scalarCoefficientSection f (star a)) := by
          refine ZeroAtInftyContinuousMap.ext fun x => ?_
          change star (f x) • a = star (f x • star a)
          rw [star_smul, star_star]
        change Φ _ = Ψ _
        rw [hs, map_star, map_star, hf (star a)] }
  have hFc : IsClosed (F : Set C₀(openCube 1, ℂ)) := by
    have h : (F : Set C₀(openCube 1, ℂ)) = ⋂ a, {f | E a f} := by
      ext f
      exact (mem_iInter (s := fun a => {f | E a f})).symm
    rw [h]
    exact isClosed_iInter fun a => isClosed_eq (hΦc.comp (hsc a)) (hΨc.comp (hsc a))
  have hall (f : C₀(openCube 1, ℂ)) : f ∈ F :=
    NonUnitalStarAlgebra.elemental.le_of_mem hFc h (mem_elemental_circleGenerator f)
  refine NonUnitalStarAlgHom.ext fun x => ?_
  refine (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := openCube 1) (V := A)).induction_on
    (p := fun x => Φ x = Ψ x) x (isClosed_eq hΦc hΨc) fun w => ?_
  induction w using TensorProduct.inductionOn with
  | tmul f a =>
    rw [c0CoefficientTensor_tmul]
    exact hall f a
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

theorem sub_mem_range_of_circleGenerator {J M A : Type*} [NonUnitalCStarAlgebra J]
    [CStarAlgebra M] [NonUnitalCStarAlgebra A] (ι : J →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι)
    (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k) (s s' : C₀(openCube 1, A) → M)
    (hmul : ∀ x y, s (x * y) - s x * s y ∈ range ι)
    (hadd : ∀ x y, s (x + y) - (s x + s y) ∈ range ι)
    (hsmul : ∀ (c : ℂ) x, s (c • x) - c • s x ∈ range ι)
    (hstar : ∀ x, s (star x) - star (s x) ∈ range ι)
    (hmul' : ∀ x y, s' (x * y) - s' x * s' y ∈ range ι)
    (hadd' : ∀ x y, s' (x + y) - (s' x + s' y) ∈ range ι)
    (hsmul' : ∀ (c : ℂ) x, s' (c • x) - c • s' x ∈ range ι)
    (hstar' : ∀ x, s' (star x) - star (s' x) ∈ range ι)
    (hgen : ∀ a, s (scalarCoefficientSection circleGenerator a) -
      s' (scalarCoefficientSection circleGenerator a) ∈ range ι) :
    ∀ x, s x - s' x ∈ range ι := by
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  obtain ⟨K, hK⟩ := exists_rangeIdeal ι hι hideal
  let q := K.quotientStarHom
  have hq {x y : M} (h : x - y ∈ range ι) : q x = q y := by
    rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero]
    exact (hK _).mpr h
  have hq' {x y : M} (h : q x = q y) : x - y ∈ range ι := by
    rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero] at h
    exact (hK _).mp h
  have hom (t : C₀(openCube 1, A) → M) (hm : ∀ x y, t (x * y) - t x * t y ∈ range ι)
      (ha : ∀ x y, t (x + y) - (t x + t y) ∈ range ι)
      (hs : ∀ (c : ℂ) x, t (c • x) - c • t x ∈ range ι)
      (ht : ∀ x, t (star x) - star (t x) ∈ range ι) :
      ∃ T : C₀(openCube 1, A) →⋆ₙₐ[ℂ] K.Quotient, ∀ x, T x = q (t x) := by
    refine ⟨{ toFun := fun x => q (t x)
              map_smul' := fun c x => (hq (hs c x)).trans (map_smul q c _)
              map_zero' := by
                have h := hs 0 0
                rw [zero_smul, zero_smul] at h
                exact (hq h).trans (map_zero q)
              map_add' := fun x y => (hq (ha x y)).trans (map_add q _ _)
              map_mul' := fun x y => (hq (hm x y)).trans (map_mul q _ _)
              map_star' := fun x => (hq (ht x)).trans (map_star q _) }, fun x => rfl⟩
  obtain ⟨T, hT⟩ := hom s hmul hadd hsmul hstar
  obtain ⟨T', hT'⟩ := hom s' hmul' hadd' hsmul' hstar'
  have h : T = T' := eq_of_eq_on_circleGenerator T T' fun a => by
    rw [hT, hT']
    exact hq (hgen a)
  intro x
  refine hq' ?_
  rw [← hT, ← hT', h]

end Bost.Asymptotic
