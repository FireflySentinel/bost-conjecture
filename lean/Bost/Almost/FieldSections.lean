module

public import Bost.Lafforgue.Homotopy.FieldPair
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.BanachField

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (F : BanachField Z)

theorem approx_le_sections : F.approx ≤ F.sections := by
  intro σ hσ
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hnear (z : Z) : ∃ c : F.Core, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, ‖σ w-F.emb w c‖ < ε/2 := by
    obtain ⟨c,hc⟩ := F.mem_approx.mp hσ z (ε/2) (half_pos hε)
    obtain ⟨U,hsub,hU,hz⟩ := mem_nhds_iff.mp hc
    exact ⟨c,U,hU,hz,hsub⟩
  choose c U hU hz hclose using hnear
  have hcov : (univ : Set Z) ⊆ ⋃ z, U z := fun z _ => mem_iUnion.mpr ⟨z,hz z⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ (fun i : t => U i.val)
    (fun i => hU i.val) (locallyFinite_of_finite _) (by intro w hw; obtain ⟨z,hz',hw'⟩ := mem_iUnion₂.1 (ht hw); exact mem_iUnion.2 ⟨⟨z,hz'⟩,hw'⟩)
  let f (i : t) : C(Z,ℂ) := ⟨fun z => (φ i z : ℂ),Complex.continuous_ofReal.comp (φ i).continuous⟩
  let τ : F.Bounded := ∑ i : t, F.gen (f i) (c i.val)
  have htau : τ ∈ Submodule.span ℂ (range fun p : C(Z,ℂ) × F.Core => F.gen p.1 p.2) :=
    Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(f i,c i.val),rfl⟩
  have h1 (z : Z) : ∑ i : t, (f i z) = 1 := by
    change ∑ i : t, (φ i z : ℂ) = 1
    rw [← Complex.ofReal_sum,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ z),Complex.ofReal_one]
  refine ⟨τ,htau,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (F.norm_le_of_forall (by positivity) (fun z => ?_)) (half_lt_self hε)
  have he : (σ-τ) z = ∑ i : t, f i z • (σ z-F.emb z (c i.val)) := by
    change σ z-(∑ i : t, F.gen (f i) (c i.val)) z = _
    simp only [lp.coeFn_sum,Finset.sum_apply,gen_apply,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
  rw [he]
  calc ‖∑ i : t, f i z • (σ z-F.emb z (c i.val))‖ ≤ ∑ i : t, ‖f i z • (σ z-F.emb z (c i.val))‖ := norm_sum_le _ _
    _ ≤ ∑ i : t, φ i z * (ε/2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      change ‖(φ i z : ℂ)‖*‖σ z-F.emb z (c i.val)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg i z)]
      by_cases hz0 : φ i z = 0
      · simp [hz0]
      · have hU' : z ∈ U i.val := hφ i (subset_tsupport (φ i) (Function.mem_support.2 hz0))
        exact mul_le_mul_of_nonneg_left (hclose i.val z hU').le (φ.nonneg i z)
    _ = ε/2 := by rw [← Finset.sum_mul,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ z),one_mul]

theorem sections_eq_approx : F.sections = F.approx := le_antisymm F.sections_le_approx F.approx_le_sections

def boundedFieldOp {H : BanachField Z} (T : ∀ z, F.Fiber z →L[ℂ] H.Fiber z) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ z, ‖T z‖ ≤ C) : F.Bounded →L[ℂ] H.Bounded :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun z => T z (x z),memℓp_infty ⟨C*‖x‖,by rintro _ ⟨z,rfl⟩; exact ((T z).le_opNorm _).trans (mul_le_mul (hT z) (F.norm_apply_le x z) (norm_nonneg _) hC)⟩⟩
      map_add' x y := lp.ext (funext fun z => map_add (T z) (x z) (y z))
      map_smul' c x := lp.ext (funext fun z => map_smul (T z) c (x z)) }
    C (fun x => H.norm_le_of_forall (mul_nonneg hC (norm_nonneg x)) (fun z => ((T z).le_opNorm _).trans (mul_le_mul (hT z) (F.norm_apply_le x z) (norm_nonneg _) hC)))

omit [T2Space Z] [CompactSpace Z] in
@[simp] theorem boundedFieldOp_apply {H : BanachField Z} (T : ∀ z,F.Fiber z →L[ℂ] H.Fiber z) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ z, ‖T z‖ ≤ C) (x : F.Bounded) (z : Z) :
    (F.boundedFieldOp T C hC hT x) z = T z (x z) := rfl

theorem boundedFieldOp_mem {H : BanachField Z} (T : ∀ z,F.Fiber z →L[ℂ] H.Fiber z) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ z, ‖T z‖ ≤ C)
    (hcore : ∀ c, ∀ z₀ ε, 0 < ε → ∃ d : H.Core, ∀ᶠ z in 𝓝 z₀, ‖T z (F.emb z c)-H.emb z d‖ < ε)
    {x : F.Bounded} (hx : x ∈ F.sections) : F.boundedFieldOp T C hC hT x ∈ H.sections := by
  apply H.approx_le_sections
  apply H.mem_approx.mpr
  intro z₀ ε hε
  obtain ⟨c,hc⟩ := F.mem_approx.mp (F.sections_le_approx hx) z₀ (ε/(2*(C+1))) (by positivity)
  obtain ⟨d,hd⟩ := hcore c z₀ (ε/2) (half_pos hε)
  refine ⟨d,(hc.and hd).mono fun z hz => ?_⟩
  rw [boundedFieldOp_apply]
  have h₁ : ‖T z (x z)-T z (F.emb z c)‖ ≤ C*‖x z-F.emb z c‖ := by
    rw [← map_sub]
    exact ((T z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT z) (norm_nonneg _))
  have h₂ : C*‖x z-F.emb z c‖ < ε/2 := by
    calc C*‖x z-F.emb z c‖ ≤ (C+1)*‖x z-F.emb z c‖ := by gcongr; linarith
      _ < (C+1)*(ε/(2*(C+1))) := mul_lt_mul_of_pos_left hz.1 (by positivity)
      _ = ε/2 := by field_simp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith [hz.2,h₁,h₂])

def fieldOp {H : BanachField Z} (T : ∀ z,F.Fiber z →L[ℂ] H.Fiber z) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ z, ‖T z‖ ≤ C)
    (hcore : ∀ c, ∀ z₀ ε, 0 < ε → ∃ d : H.Core, ∀ᶠ z in 𝓝 z₀, ‖T z (F.emb z c)-H.emb z d‖ < ε) : F.sections →L[ℂ] H.sections :=
  ((F.boundedFieldOp T C hC hT).comp F.sections.subtypeL).codRestrict H.sections
    (fun x => F.boundedFieldOp_mem T C hC hT hcore x.property)

theorem fieldEval_preimage_bound (h : ∀ z, DenseRange (F.emb z)) (z : Z) (y : F.Fiber z) :
    ∃ x, F.evalSec z x=y ∧ ‖x‖≤2*‖y‖ := by
  have ha : ∀ y : F.Fiber z, ∃ x : F.sections, ‖x‖ ≤ ‖y‖ ∧ ‖y-F.evalSec z x‖ ≤ 1/2*‖y‖ := by
    intro y
    by_cases hy : y = 0
    · subst y; exact ⟨0,by simp⟩
    have hp := norm_pos_iff.mpr hy
    obtain ⟨_,⟨c,rfl⟩,hc⟩ := Metric.mem_closure_iff.mp (h z ((3/4:ℂ) • y)) (‖y‖/8) (by positivity)
    rw [dist_eq_norm] at hc
    have hn : ‖F.emb z c‖ < ‖y‖ := by
      have hh := norm_le_norm_add_norm_sub' (F.emb z c) ((3/4:ℂ) • y)
      rw [norm_sub_rev,norm_smul, norm_div,Complex.norm_ofNat,Complex.norm_ofNat] at hh
      linarith
    let U : Set Z := {w | ‖F.emb w c‖ < ‖y‖}
    have hU : IsOpen U := isOpen_lt (F.continuous_norm c) continuous_const
    obtain ⟨φ,hφ1,hφ0,-,hφ⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := z)) hU.isClosed_compl
      (disjoint_singleton_left.mpr (by simpa only [Set.mem_compl_iff,not_not] using (show z ∈ U from hn)))
    let f : C(Z,ℂ) := ⟨fun w => (φ w : ℂ),Complex.continuous_ofReal.comp φ.continuous⟩
    refine ⟨⟨F.gen f c,F.gen_mem f c⟩,F.norm_le_of_forall (norm_nonneg _) (fun w => ?_),?_⟩
    · change ‖(φ w : ℂ) • F.emb w c‖ ≤ ‖y‖
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ w).1]
      by_cases hw : w ∈ U
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hφ w).2).trans (show ‖F.emb w c‖ < ‖y‖ from hw).le
      · have he : φ w = 0 := hφ0 hw
        rw [he,zero_mul]; exact norm_nonneg _
    · change ‖y-(φ z:ℂ) • F.emb z c‖ ≤ _
      have he : φ z = 1 := hφ1 (mem_singleton z)
      rw [he,Complex.ofReal_one,one_smul]
      have hh := norm_sub_le_norm_sub_add_norm_sub y ((3/4:ℂ) • y) (F.emb z c)
      have he : y-(3/4:ℂ) • y = (1/4:ℂ) • y := by module
      rw [he,norm_smul,norm_div,norm_one,Complex.norm_ofNat] at hh
      linarith
  exact Bost.Analytic.exists_preimage_of_approx (F.evalSec z) ha y

theorem fieldEval_surjective (h : ∀ z, DenseRange (F.emb z)) (z : Z) : Function.Surjective (F.evalSec z) :=
  fun y => let ⟨x,hx,_⟩ := F.fieldEval_preimage_bound h z y; ⟨x,hx⟩

theorem fieldEval_cutoff (z : Z) (x : F.sections) (hx : F.evalSec z x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(Z,ℂ), f z = 0 ∧ ‖x-F.secMul f x‖ ≤ ε := by
  let U : Set Z := {w | ‖x.val w‖ < ε}
  have hU : IsOpen U := isOpen_lt (F.continuous_norm_of_mem x.property) continuous_const
  have hz : z ∈ U := by change ‖F.evalSec z x‖ < ε; rw [hx,norm_zero]; exact hε
  obtain ⟨φ,hφ1,hφ0,-,hφ⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton hU.isClosed_compl
    (disjoint_singleton_left.mpr (by simpa using hz))
  let f : C(Z,ℂ) := ⟨fun w => ((1-φ w:ℝ):ℂ),Complex.continuous_ofReal.comp (continuous_const.sub φ.continuous)⟩
  refine ⟨f,?_,?_⟩
  · change ((1-φ z:ℝ):ℂ) = 0
    have he : φ z = 1 := hφ1 (mem_singleton z)
    rw [he,sub_self,Complex.ofReal_zero]
  · change ‖x.val-F.mulFun f x.val‖ ≤ ε
    apply F.norm_le_of_forall hε.le
    intro w
    change ‖x.val w-((1-φ w:ℝ):ℂ) • x.val w‖ ≤ ε
    have he : x.val w-((1-φ w:ℝ):ℂ) • x.val w = (φ w:ℂ) • x.val w := by push_cast; module
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ w).1]
    by_cases hw : w ∈ U
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hφ w).2).trans (show ‖x.val w‖ < ε from hw).le
    · have he : φ w = 0 := hφ0 hw
      rw [he,zero_mul]; exact hε.le

end Bost.Lafforgue.BanachField
