module

public import Bost.Amenable.HigsonKasparovCoherent
public import Bost.Amenable.HigsonKasparovDeformationSection
public import Bost.Amenable.HigsonKasparovSchrodingerSymmetry
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public noncomputable section

open Set Filter Topology Metric ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

section Isometries

variable {A E F : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem continuous_isometry_of_dense (U : A → E →ₗᵢ[ℂ] F) {s : Set E}
    (hs : Dense (Submodule.span ℂ s : Set E)) (h : ∀ x ∈ s,Continuous fun a => U a x) (x : E) :
    Continuous fun a => U a x := by
  have h₀ : ∀ y ∈ Submodule.span ℂ s,Continuous fun a => U a y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero =>
      simp only [map_zero]
      exact continuous_const
    | add y z _ _ hy hz =>
      simp only [map_add]
      exact hy.add hz
    | smul c y _ hy =>
      simp only [map_smul]
      exact hy.const_smul c
  refine continuous_iff_continuousAt.mpr fun b => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hs x) (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp ((h₀ y hy).tendsto b) (ε/3) (by positivity)] with a ha
  have h₁ (c : A) : dist (U c x) (U c y)<ε/3 := by rwa [(U c).dist_map]
  have h₂ := dist_triangle4 (U a x) (U a y) (U b y) (U b x)
  have h₃ := h₁ b
  rw [dist_comm] at h₃
  linarith [h₁ a]

theorem continuous_symm_apply (U : A → E ≃ₗᵢ[ℂ] F) (h : ∀ x,Continuous fun a => U a x) (y : F) :
    Continuous fun a => (U a).symm y := by
  refine continuous_iff_continuousAt.mpr fun b => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp ((h ((U b).symm y)).tendsto b)
  refine h₁.congr fun a => ?_
  rw [LinearIsometryEquiv.apply_symm_apply,← (U a).norm_map ((U a).symm y-(U b).symm y),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

omit [TopologicalSpace A] in
theorem tendsto_norm_sub_comp_compact {l : Filter A} (U : A → E →ₗᵢ[ℂ] F) (V : E →ₗᵢ[ℂ] F)
    (h : ∀ x,Tendsto (fun a => U a x) l (𝓝 (V x))) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (T : G →L[ℂ] E) (hT : IsCompactOperator T) :
    Tendsto (fun a => ‖(U a).toContinuousLinearMap.comp T-V.toContinuousLinearMap.comp T‖) l
      (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hK : TotallyBounded (T '' closedBall 0 1) :=
    (hT.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨t,ht,hcov⟩ := Metric.totallyBounded_iff.mp hK (ε/8) (by positivity)
  have h₁ : ∀ᶠ a in l,∀ y ∈ t,‖U a y-V y‖<ε/8 := by
    refine (ht.eventually_all).mpr fun y _ => ?_
    have := tendsto_iff_norm_sub_tendsto_zero.mp (h y)
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h₁] with a ha
  rw [dist_zero_right,norm_norm]
  refine lt_of_le_of_lt (b:=ε/2) ?_ (half_lt_self hε)
  refine opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  have hx' : T x ∈ T '' closedBall 0 1 := ⟨x,by rw [mem_closedBall_zero_iff,hx],rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx')
  rw [mem_ball,dist_eq_norm] at hxy
  change ‖U a (T x)-V (T x)‖ ≤ ε/2
  have h₂ : U a (T x)-V (T x)=U a (T x-y)+(U a y-V y)+V (y-T x) := by
    rw [map_sub,map_sub]
    abel
  rw [h₂]
  refine (norm_add₃_le).trans ?_
  rw [(U a).norm_map,V.norm_map,norm_sub_rev y]
  linarith [ha y hy]

variable [CompleteSpace E] [CompleteSpace F]

theorem continuous_conj_compact (U : A → E ≃ₗᵢ[ℂ] F) (h : ∀ x,Continuous fun a => U a x)
    (S : A → E →L[ℂ] E) (hS : Continuous S) (hc : ∀ a,IsCompactOperator (S a)) :
    Continuous fun a => (U a).conjStarAlgEquiv (S a) := by
  refine continuous_iff_continuousAt.mpr fun b => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let V (a : A) : E →ₗᵢ[ℂ] F := (U a).toLinearIsometry
  have hb (a : A) (T : E →L[ℂ] E) : (U a).conjStarAlgEquiv T=
      (V a).toContinuousLinearMap.comp (T.comp (adjoint (V a).toContinuousLinearMap)) := by
    have h₁ : adjoint (V a).toContinuousLinearMap=
        (U a).symm.toLinearIsometry.toContinuousLinearMap := by
      refine ((eq_adjoint_iff _ _).mpr fun x y => ?_).symm
      change ⟪(U a).symm x,y⟫_ℂ=⟪x,U a y⟫_ℂ
      rw [← (U a).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
    rw [h₁]
    rfl
  have h₁ (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
      Tendsto (fun a => ‖(U a).conjStarAlgEquiv T-(U b).conjStarAlgEquiv T‖) (𝓝 b) (𝓝 0) := by
    have h₂ := tendsto_norm_sub_comp_compact (l:=𝓝 b) V (V b) (fun x => (h x).tendsto b) T hT
    have h₃ := tendsto_norm_sub_comp_compact (l:=𝓝 b) V (V b) (fun x => (h x).tendsto b)
      (adjoint T) (Deformation.compact_star hT)
    have h₄ := (h₂.add h₃)
    rw [add_zero] at h₄
    refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h₄
    let P (a : A) := (V a).toContinuousLinearMap
    have h₅ : (U a).conjStarAlgEquiv T-(U b).conjStarAlgEquiv T=
        (P a-P b).comp (T.comp (adjoint (P a)))+
          (P b).comp (adjoint ((P a-P b).comp (adjoint T))) := by
      rw [hb,hb,adjoint_comp,adjoint_adjoint,map_sub,comp_sub,sub_comp,comp_sub]
      abel
    rw [h₅]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← comp_assoc]
      refine (opNorm_comp_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      refine (mul_le_of_le_one_right (norm_nonneg _) (V a).norm_toContinuousLinearMap_le).trans ?_
      rw [sub_comp]
    · refine (opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (V b).norm_toContinuousLinearMap_le).trans ?_
      rw [LinearIsometryEquiv.norm_map,sub_comp]
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.mp (hS.tendsto b)).add (h₁ (S b) (hc b))
  rw [add_zero] at h₂
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((U a).conjStarAlgEquiv (S b)) _).trans ?_
  refine add_le_add ?_ le_rfl
  rw [← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le ((U a).conjStarAlgEquiv).toStarAlgHom.toNonUnitalStarAlgHom _

theorem eventually_norm_conj_sub_le (U : A → E ≃ₗᵢ[ℂ] F) (h : ∀ x,Continuous fun a => U a x)
    (S : A → ℝ → E →L[ℂ] E) (b : A) (hS : ∀ ε>0,∀ᶠ a in 𝓝 b,∀ x,‖S a x-S b x‖<ε)
    (hSc : Continuous (S b)) (hSz : Tendsto (S b) (cocompact ℝ) (𝓝 0))
    (hK : ∀ x,IsCompactOperator (S b x)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ a in 𝓝 b,∀ x,‖(U a).conjStarAlgEquiv (S a x)-(U b).conjStarAlgEquiv (S b x)‖ ≤ ε := by
  have hle (a : A) (y y' : E →L[ℂ] E) :
      ‖(U a).conjStarAlgEquiv y-(U a).conjStarAlgEquiv y'‖ ≤ ‖y-y'‖ := by
    rw [← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le (U a).conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom _
  have htb : TotallyBounded (range (S b)) :=
    (hSz.isCompact_insert_range_of_cocompact hSc).totallyBounded.subset (subset_insert _ _)
  obtain ⟨t,hts,htf,hcov⟩ := finite_approx_of_totallyBounded htb (ε/4) (by positivity)
  have ht : ∀ᶠ a in 𝓝 b,∀ y ∈ t,‖(U a).conjStarAlgEquiv y-(U b).conjStarAlgEquiv y‖<ε/4 := by
    refine htf.eventually_all.mpr fun y hy => ?_
    obtain ⟨x,rfl⟩ := hts hy
    have h₁ := continuous_conj_compact U h (fun _ => S b x) continuous_const fun _ => hK x
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (h₁.tendsto b)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hS (ε/4) (by positivity),ht] with a ha₁ ha₂ x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (mem_range_self x))
  rw [mem_ball,dist_eq_norm] at hxy
  have h₁ : (U a).conjStarAlgEquiv (S b x)-(U b).conjStarAlgEquiv (S b x)=
      ((U a).conjStarAlgEquiv (S b x)-(U a).conjStarAlgEquiv y)+
        ((U a).conjStarAlgEquiv y-(U b).conjStarAlgEquiv y)+
          ((U b).conjStarAlgEquiv y-(U b).conjStarAlgEquiv (S b x)) := by abel
  have h₂ : ‖(U a).conjStarAlgEquiv (S b x)-(U b).conjStarAlgEquiv (S b x)‖ ≤ ε/4+ε/4+ε/4 := by
    rw [h₁]
    refine norm_add₃_le.trans (add_le_add (add_le_add ((hle a _ _).trans hxy.le) (ha₂ y hy).le) ?_)
    rw [norm_sub_rev] at hxy
    exact (hle b _ _).trans hxy.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((U a).conjStarAlgEquiv (S b x)) _).trans ?_
  refine (add_le_add ((hle a _ _).trans (ha₁ x).le) h₂).trans ?_
  linarith

omit [TopologicalSpace A] [CompleteSpace E] [CompleteSpace F] in
theorem compact_conjStarAlgEquiv (U : E ≃ₗᵢ[ℂ] F) [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) : IsCompactOperator (U.conjStarAlgEquiv T) :=
  (hT.comp_clm U.symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    U.toContinuousLinearEquiv.toContinuousLinearMap

end Isometries

theorem continuousAt_zeroAtInfty_of_eventually {A G : Type*} [TopologicalSpace A]
    [NormedAddCommGroup G] (f : A → C₀(ℝ,G)) (b : A)
    (h : ∀ ε>0,∀ᶠ a in 𝓝 b,∀ x,‖f a x-f b x‖ ≤ ε) : ContinuousAt f b := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε)] with a ha
  rw [dist_eq_norm,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  exact ha x

namespace FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem continuous_coherent {l : ℕ} (v : Fin l → H) : Continuous fun a : H => coherent a v := by
  refine continuous_iff_continuousAt.mpr fun b => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h (a : H) : ‖coherent a v-coherent b v‖^2=
      (2-2*Real.exp (-(‖a-b‖^2/4)))*fermionForm v v := by
    have h₁ (c d : H) : ⟪coherent c v,coherent d v⟫_ℂ=
        ((Real.exp (-(‖c-d‖^2/4))*fermionForm v v : ℝ) : ℂ) := inner_coherent c d v v
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),inner_sub_left,inner_sub_right,inner_sub_right,h₁,h₁,h₁,h₁,
      sub_self,sub_self,norm_zero,norm_sub_rev b a]
    simp only [RCLike.re_to_complex,Complex.sub_re,Complex.ofReal_re,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,zero_div,neg_zero,Real.exp_zero,one_mul]
    ring
  have h₂ : Tendsto (fun a : H => Real.sqrt ((2-2*Real.exp (-(‖a-b‖^2/4)))*fermionForm v v))
      (𝓝 b) (𝓝 0) := by
    have h₃ : Continuous fun a : H => Real.sqrt ((2-2*Real.exp (-(‖a-b‖^2/4)))*fermionForm v v) := by
      fun_prop
    have h₄ := h₃.tendsto b
    rw [sub_self,norm_zero,zero_pow two_ne_zero,zero_div,neg_zero,Real.exp_zero,mul_one,sub_self,
      zero_mul,Real.sqrt_zero] at h₄
    exact h₄
  refine h₂.congr fun a => ?_
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem continuous_translation (ξ : Fock H) : Continuous fun b : H => translation b ξ := by
  refine continuous_isometry_of_dense (fun b : H => (translation b).toLinearIsometry)
    dense_span_coherentVector (fun x hx => ?_) ξ
  obtain ⟨⟨a,l,v⟩,rfl⟩ := hx
  change Continuous fun b => translation b (coherent a v)
  simp only [translation_coherent]
  exact (continuous_coherent v).comp (continuous_const.add continuous_id)

end FockSpace

namespace Schrodinger

open FockSpace

variable {m : ℕ}

theorem continuous_dilation (f : Bost.Amenable.L2 m) :
    Continuous fun r : {r : ℝ // r ≠ 0} => dilation r.val r.property f := by
  let s : Set (Bost.Amenable.L2 m) :=
    {f | ∃ g : RealVec m → ℂ,Continuous g ∧ HasCompactSupport g ∧ (f : RealVec m → ℂ)=ᵐ[volume] g}
  have hs : Dense (Submodule.span ℂ s : Set (Bost.Amenable.L2 m)) := by
    refine Dense.mono Submodule.subset_span (Metric.dense_iff.mpr fun f ε hε => ?_)
    obtain ⟨g,hg₁,hg₂,hg₃,hg₄⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2:ENNReal) ≠ ⊤) (ε:=ENNReal.ofReal (ε/2))
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    refine ⟨hg₄.toLp g,?_,g,hg₃,hg₁,hg₄.coeFn_toLp⟩
    rw [mem_ball,dist_comm,dist_eq_norm]
    have h₁ : ‖f-hg₄.toLp g‖ ≤ ε/2 := by
      have h₂ : ‖f-hg₄.toLp g‖=(eLpNorm ((f : RealVec m → ℂ)-g) 2 volume).toReal := by
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f (hg₄.toLp g),hg₄.coeFn_toLp] with x h₃ h₄
        rw [h₃,Pi.sub_apply,Pi.sub_apply,h₄]
      rw [h₂]
      exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hg₂
    exact h₁.trans_lt (half_lt_self hε)
  refine continuous_isometry_of_dense (fun r : {r : ℝ // r ≠ 0} =>
    (dilation (m:=m) r.val r.property).toLinearIsometry) hs (fun f ⟨g,hg,hc,he⟩ => ?_) f
  change Continuous fun r : {r : ℝ // r ≠ 0} => dilation r.val r.property f
  refine continuous_iff_continuousAt.mpr fun r₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let G (r : ℝ) (x : RealVec m) : ℂ := ((Real.sqrt (|r|^m) : ℝ) : ℂ)*g (r • x)
  have hG (r : {r : ℝ // r ≠ 0}) : (dilation r.val r.property f : RealVec m → ℂ)=ᵐ[volume] G r.val := by
    filter_upwards [dilation_ae r.property f,
      (quasiMeasurePreserving_smul (m:=m) r.property).ae he] with x h₁ h₂
    rw [h₁,h₂]
  have hK : IsCompact (tsupport (G r₀.val)) := by
    refine (HasCompactSupport.mul_left (f:=fun _ => ((Real.sqrt (|r₀.val|^m) : ℝ) : ℂ)) ?_)
    exact hc.comp_smul r₀.property
  let I (r : ℝ) : ℂ := ∫ x in tsupport (G r₀.val),G r₀.val x*starRingEnd ℂ (G r x)
  have hI : Continuous I := by
    refine continuous_parametric_integral_of_continuous (f:=fun r x => G r₀.val x*starRingEnd ℂ (G r x))
      ?_ hK
    have h₁ : Continuous fun p : ℝ × RealVec m => G p.1 p.2 := by
      refine (Complex.continuous_ofReal.comp ?_).mul (hg.comp (continuous_fst.smul continuous_snd))
      exact Real.continuous_sqrt.comp (continuous_fst.abs.pow m)
    exact (h₁.comp (continuous_const.prodMk continuous_snd)).mul (Complex.continuous_conj.comp h₁)
  have hinner (r : {r : ℝ // r ≠ 0}) : ⟪dilation r.val r.property f,dilation r₀.val r₀.property f⟫_ℂ=
      I r.val := by
    rw [L2.inner_def]
    have h₁ : (fun x => ⟪(dilation r.val r.property f : RealVec m → ℂ) x,
        (dilation r₀.val r₀.property f : RealVec m → ℂ) x⟫_ℂ)=ᵐ[volume]
          fun x => G r₀.val x*starRingEnd ℂ (G r.val x) := by
      filter_upwards [hG r,hG r₀] with x h₂ h₃
      rw [h₂,h₃,RCLike.inner_apply]
    rw [integral_congr_ae h₁]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hn (r : {r : ℝ // r ≠ 0}) : ‖dilation r.val r.property f-dilation r₀.val r₀.property f‖=
      Real.sqrt (2*‖f‖^2-2*(I r.val).re) := by
    rw [← Real.sqrt_sq (norm_nonneg (dilation r.val r.property f-dilation r₀.val r₀.property f)),
      norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hinner]
    congr 1
    simp only [RCLike.re_to_complex]
    ring
  have hf : (I r₀.val).re=‖f‖^2 := by
    rw [← hinner r₀,← (dilation r₀.val r₀.property).norm_map f,← inner_self_eq_norm_sq (𝕜:=ℂ)]
    rfl
  have h₁ : Tendsto (fun r : {r : ℝ // r ≠ 0} => Real.sqrt (2*‖f‖^2-2*(I r.val).re)) (𝓝 r₀) (𝓝 0) := by
    have h₂ : Continuous fun r : {r : ℝ // r ≠ 0} => Real.sqrt (2*‖f‖^2-2*(I r.val).re) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
        (Complex.continuous_re.comp (hI.comp continuous_subtype_val))))
    have h₃ := h₂.tendsto r₀
    rw [hf,sub_self,Real.sqrt_zero] at h₃
    exact h₃
  exact h₁.congr fun r => (hn r).symm

theorem continuous_schrodingerAt (ξ : Fock (RealVec m)) :
    Continuous fun α : Ioi (0:ℝ) => schrodingerAt m α.val α.property ξ := by
  let r (α : Ioi (0:ℝ)) : {r : ℝ // r ≠ 0} :=
    ⟨(Real.sqrt α.val)⁻¹,inv_ne_zero (Real.sqrt_ne_zero'.mpr α.property)⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_sqrt.comp continuous_subtype_val).inv₀ fun α =>
      Real.sqrt_ne_zero'.mpr α.property
  have h : Continuous fun α : Ioi (0:ℝ) => (fun K : Finset (Fin m) =>
      dilation (r α).val (r α).property ((schrodinger m ξ) K)) :=
    continuous_pi fun K => (continuous_dilation _).comp hr
  exact (PiLp.continuous_toLp 2 _).comp h

end Schrodinger

end Bost.Amenable.HigsonKasparov
