module

public import Bost.Almost.GraphInterpolationCompact
public import Bost.Almost.HilbertFiniteApprox

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : 0 ≤ P) (hI : Function.Injective P)

local notation "H" => graphWeightRatio P

include hP hI in
theorem compact_sandwich_tendsto (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
    Tendsto (fun t : I => H t*T*H t) (𝓝 0) (𝓝 T) := by
  have hleft := (graphWeightRatio_mul_compact_continuous P hP hI T hT).tendsto 0
  rw [graphWeightRatio_zero P hP,one_mul] at hleft
  have hright : Tendsto (fun t => T*H t) (𝓝 0) (𝓝 T) := by
    have h := ((graphWeightRatio_mul_compact_continuous P hP hI (star T) (compact_adjoint_of_compact hT)).star).tendsto 0
    have hs (t : I) : star (H t)=H t := (cfc_predicate (graphWeightRatioFun t) P).star_eq
    simpa only [star_mul,star_star,hs,graphWeightRatio_zero P hP,star_one,mul_one] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hleft (ε/2) (half_pos hε),Metric.tendsto_nhds.mp hright (ε/2) (half_pos hε)] with t ht₁ ht₂
  rw [dist_eq_norm] at ht₁ ht₂ ⊢
  have he : H t*T*H t-T=H t*(T*H t-T)+(H t*T-T) := by noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  have hb : ‖H t*(T*H t-T)‖ ≤ ‖T*H t-T‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (graphWeightRatio_norm P hP t))
  linarith

private theorem exists_pos_near_zero (W : Set I) (hW : W ∈ 𝓝 0) : ∃ t ∈ W, 0 < t.val := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hW
  let r := min (δ/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  let t : I := ⟨r,hr.le,(min_le_right _ _).trans (by norm_num)⟩
  refine ⟨t,hsub ?_,hr⟩
  change dist t 0 < δ
  rw [Subtype.dist_eq,Real.dist_eq,show (0:I).val=0 from rfl,sub_zero,abs_of_pos hr]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

include hP in
theorem graphWeightRatio_factor (t : I) (ht : 0 < t.val) :
    let J := (1-t.val) • graphWeightInterpInverse P t
    J*P=H t ∧ P*J=H t ∧ IsSelfAdjoint J := by
  let J := (1-t.val) • graphWeightInterpInverse P t
  let W := graphWeightInterp P t
  have hJ : IsSelfAdjoint (graphWeightInterpInverse P t) := cfc_predicate _ _
  have hW : IsSelfAdjoint W := by
    change IsSelfAdjoint (graphWeightInterp P t)
    rw [graphWeightInterp_cfc P hP t]
    exact cfc_predicate _ _
  have hJ' : graphWeightInterpInverse P t*W=1 := graphWeightInterpInverse_mul P hP t ht
  have hJJ : W*graphWeightInterpInverse P t=1 := by
    have h := congrArg star hJ'
    simpa only [star_mul,hW.star_eq,hJ.star_eq,star_one] using h
  have hPj : Commute P (graphWeightInterpInverse P t) := ((Commute.refl P).cfc_real _).symm
  have he : H t = P*J := by
    calc
      _ = H t*(W*graphWeightInterpInverse P t) := by rw [hJJ,mul_one]
      _ = (1-t.val) • P*graphWeightInterpInverse P t := by rw [← mul_assoc,graphWeightRatio_mul_interp P hP t]
      _ = _ := by rw [smul_mul_assoc,mul_smul_comm]
  change J*P=H t ∧ P*J=H t ∧ IsSelfAdjoint J
  refine ⟨?_,he.symm,?_⟩
  · rw [he]
    change ((1-t.val) • graphWeightInterpInverse P t)*P=P*((1-t.val) • graphWeightInterpInverse P t)
    rw [smul_mul_assoc,mul_smul_comm,hPj.eq]
  · change IsSelfAdjoint ((1-t.val) • graphWeightInterpInverse P t)
    change star ((1-t.val) • graphWeightInterpInverse P t)=(1-t.val) • graphWeightInterpInverse P t
    rw [star_smul,star_trivial,hJ.star_eq]

include hP hI in
theorem compact_compatible_finiteApprox (S T : E →L[ℂ] E) (hS : IsCompactOperator S) (hT : IsCompactOperator T)
    (hST : star S*P=P*T) (ε : ℝ) (hε : 0 < ε) :
    ∃ S' T' : E →L[ℂ] E, star S'*P=P*T' ∧ ‖S-S'‖ < ε ∧ ‖T-T'‖ < ε ∧
      ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ ∀ x, T' x ∈ W := by
  have h₁ := Metric.tendsto_nhds.mp (compact_sandwich_tendsto P hP hI S hS) (ε/2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp (compact_sandwich_tendsto P hP hI T hT) (ε/2) (half_pos hε)
  obtain ⟨t,ht,htpos⟩ := exists_pos_near_zero {t | dist (H t*S*H t) S < ε/2 ∧ dist (H t*T*H t) T < ε/2} (h₁.and h₂)
  obtain ⟨htS,htT⟩ := ht
  rw [dist_eq_norm,norm_sub_rev] at htS htT
  let J := (1-t.val) • graphWeightInterpInverse P t
  obtain ⟨hJP,hPJ,hJ⟩ := graphWeightRatio_factor P hP t htpos
  change J*P=H t at hJP
  change P*J=H t at hPJ
  change IsSelfAdjoint J at hJ
  have hH : IsSelfAdjoint (H t) := cfc_predicate _ _
  have hHP : Commute (H t) P := (Commute.refl P).cfc_real _
  have hPTS : P*S=star T*P := by
    have hh := congrArg star hST
    simpa only [star_mul,star_star,(IsSelfAdjoint.of_nonneg hP).star_eq] using hh
  let δ := ε/(2*(‖J‖*‖P‖+1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨A,hA,W,hWF,hAW⟩ := compact_finiteRangeApprox T hT δ hδ
  let T' := H t*A*H t
  let S' := J*star A*P*H t
  refine ⟨S',T',?_,?_,?_,?_⟩
  · change star (J*star A*P*H t)*P=P*(H t*A*H t)
    rw [star_mul,star_mul,star_mul,hH.star_eq,(IsSelfAdjoint.of_nonneg hP).star_eq,star_star,hJ.star_eq]
    calc
      _ = H t*P*A*(J*P) := by noncomm_ring
      _ = _ := by rw [hJP,hHP.eq]; noncomm_ring
  · have he : S-S'=(S-H t*S*H t)+J*star (T-A)*P*H t := by
      have he' : J*star T*P*H t=H t*S*H t := by rw [mul_assoc J _ P,← hPTS,← mul_assoc J P S,hJP]
      change _ = _
      rw [star_sub,mul_sub,sub_mul,sub_mul,he']
      abel
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    have hN : ‖J*star (T-A)*P*H t‖ ≤ (‖J‖*‖P‖)*‖T-A‖ := by
      calc
        _ ≤ ‖J*star (T-A)*P‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (graphWeightRatio_norm P hP t))
        _ ≤ (‖J‖*‖star (T-A)‖)*‖P‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = _ := by rw [norm_star]; ring
    have hb : (‖J‖*‖P‖)*‖T-A‖ < ε/2 := by
      calc
        _ ≤ (‖J‖*‖P‖+1)*‖T-A‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖J‖*‖P‖+1)*δ := mul_lt_mul_of_pos_left hA (by positivity)
        _ = ε/2 := by dsimp only [δ]; field_simp
    linarith
  · have he : T-T'=(T-H t*T*H t)+H t*(T-A)*H t := by noncomm_ring
    rw [he]
    have hN : ‖H t*(T-A)*H t‖ ≤ ‖T-A‖ := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (graphWeightRatio_norm P hP t)).trans
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (graphWeightRatio_norm P hP t))))
    have hb : δ ≤ ε/2 := by
      dsimp only [δ]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (norm_nonneg J) (norm_nonneg P)]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · let W' := W.map (H t).toLinearMap
    let : FiniteDimensional ℂ W := hWF
    let : FiniteDimensional ℂ W' := inferInstance
    exact ⟨W',inferInstance,fun x => ⟨A (H t x),hAW _,rfl⟩⟩

end Bost.Lafforgue.Dirac
