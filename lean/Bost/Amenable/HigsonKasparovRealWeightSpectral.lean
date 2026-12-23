module

public import Bost.Amenable.HigsonKasparovRealWeightHeat
public import Bost.Amenable.HigsonKasparovGaussianGenerators

@[expose] public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped CStarAlgebra ZeroAtInfty InnerProductSpace lp

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable (w : ℕ → ℝ)

def suspendedWeightBlock (s : ℝ) (ν : Excitation) : SpinOps ν.support.card :=
  s • spinParity ν.support.card + realWeightBlock w ν

def suspendedWeightRadius (s : ℝ) (ν : Excitation) : ℝ :=
  Real.sqrt (s^2+realWeightEnergy w ν)

theorem suspendedWeightRadius_nonneg (s : ℝ) (ν : Excitation) : 0≤suspendedWeightRadius w s ν :=
  Real.sqrt_nonneg _

theorem suspendedWeightRadius_sq (s : ℝ) (ν : Excitation) :
    (suspendedWeightRadius w s ν)^2=s^2+realWeightEnergy w ν :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (realWeightEnergy_nonneg _ _))

theorem suspendedWeightRadius_ge_abs (s : ℝ) (ν : Excitation) : |s|≤suspendedWeightRadius w s ν := by
  apply (sq_le_sq₀ (abs_nonneg _) (suspendedWeightRadius_nonneg _ _ _)).mp
  rw [sq_abs,suspendedWeightRadius_sq]
  exact le_add_of_nonneg_right (realWeightEnergy_nonneg _ _)

theorem suspendedWeightRadius_ge_energy (s : ℝ) (ν : Excitation) :
    Real.sqrt (realWeightEnergy w ν)≤suspendedWeightRadius w s ν :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem suspendedWeightBlock_selfAdjoint (s : ℝ) (ν : Excitation) : IsSelfAdjoint (suspendedWeightBlock w s ν) := by
  have hP : (spinParity ν.support.card : Fock ν.support.card →ₗ[ℂ] Fock ν.support.card).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (star_spinParity _)
  have hB : (realWeightBlock w ν : Fock ν.support.card →ₗ[ℂ] Fock ν.support.card).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (realWeightBlock_star w ν)
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪s • spinParity ν.support.card x + realWeightBlock w ν x,y⟫_ℂ =
    ⟪x,s • spinParity ν.support.card y + realWeightBlock w ν y⟫_ℂ
  have hPx : ⟪spinParity ν.support.card x,y⟫_ℂ = ⟪x,spinParity ν.support.card y⟫_ℂ := hP x y
  have hBx : ⟪realWeightBlock w ν x,y⟫_ℂ = ⟪x,realWeightBlock w ν y⟫_ℂ := hB x y
  rw [inner_add_left,inner_add_right,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,hPx,hBx]

theorem suspendedWeightBlock_sq (s : ℝ) (ν : Excitation) :
    suspendedWeightBlock w s ν*suspendedWeightBlock w s ν =
      (suspendedWeightRadius w s ν)^2 • (1 : SpinOps ν.support.card) := by
  have hodd : spinParity ν.support.card*realWeightBlock w ν =
      -(realWeightBlock w ν*spinParity ν.support.card) := spinParity_clOp _
  apply ContinuousLinearMap.ext
  intro x
  have h1 : spinParity ν.support.card (spinParity ν.support.card x) = x :=
    DFunLike.congr_fun (spinParity_sq ν.support.card) x
  have h2 : realWeightBlock w ν (realWeightBlock w ν x) = realWeightEnergy w ν • x :=
    DFunLike.congr_fun (realWeightBlock_sq w ν) x
  have h3 : spinParity ν.support.card (realWeightBlock w ν x) =
      -realWeightBlock w ν (spinParity ν.support.card x) := DFunLike.congr_fun hodd x
  change s • spinParity ν.support.card (s • spinParity ν.support.card x + realWeightBlock w ν x) +
      realWeightBlock w ν (s • spinParity ν.support.card x + realWeightBlock w ν x) =
    (suspendedWeightRadius w s ν)^2 • x
  rw [map_add,map_add,map_smul_of_tower,map_smul_of_tower,h1,h2,h3,suspendedWeightRadius_sq]
  module

def weightBlockSpectralEval (s : ℝ) (ν : Excitation) : ℂ × ℂ →⋆ₐ[ℂ] SpinOps ν.support.card :=
  spectralPair (StarAlgHom.ofId ℂ _) (suspendedWeightRadius w s ν) (suspendedWeightBlock w s ν)
    (suspendedWeightBlock_selfAdjoint w s ν) (suspendedWeightBlock_sq w s ν)
    (fun z => (Algebra.commutes z (suspendedWeightBlock w s ν)).symm)

def weightBlockFunction (f : C₀(ℝ,ℂ)) (s : ℝ) (ν : Excitation) : SpinOps ν.support.card :=
  weightBlockSpectralEval w s ν (f (suspendedWeightRadius w s ν),f (-suspendedWeightRadius w s ν))

theorem norm_weightBlockFunction_le_values (f : C₀(ℝ,ℂ)) (s : ℝ) (ν : Excitation) :
    ‖weightBlockFunction w f s ν‖ ≤ max ‖f (suspendedWeightRadius w s ν)‖ ‖f (-suspendedWeightRadius w s ν)‖ :=
  spectralPair_norm_le _ _ _ _ _ _ _ _

theorem norm_weightBlockFunction_le (f : C₀(ℝ,ℂ)) (s : ℝ) (ν : Excitation) :
    ‖weightBlockFunction w f s ν‖≤‖f‖ :=
  (norm_weightBlockFunction_le_values w f s ν).trans (max_le (f.toBCF.norm_coe_le_norm _)
    (f.toBCF.norm_coe_le_norm _))

theorem weightBlockFunction_gaussianEven (s : ℝ) (ν : Excitation) :
    weightBlockFunction w gaussianEvenGenerator s ν =
      Real.exp (-s^2) • realWeightHeatBlock w 1 ν := by
  change spectralPair (StarAlgHom.ofId ℂ _) (suspendedWeightRadius w s ν) (suspendedWeightBlock w s ν)
      (suspendedWeightBlock_selfAdjoint w s ν) (suspendedWeightBlock_sq w s ν) _
      (gaussianEvenGenerator (suspendedWeightRadius w s ν),gaussianEvenGenerator (-suspendedWeightRadius w s ν)) = _
  rw [spectralPair_gaussianEvenGenerator,suspendedWeightRadius_sq,neg_add,Real.exp_add,
    Complex.coe_smul,realWeightHeatBlock,smul_smul]
  unfold realWeightHeatCoefficient
  rw [neg_mul,one_mul]

theorem weightBlockFunction_gaussianOdd (s : ℝ) (ν : Excitation) :
    weightBlockFunction w gaussianOddGenerator s ν =
      Real.exp (-s^2) • (realWeightHeatCoefficient w 1 ν • suspendedWeightBlock w s ν) := by
  change spectralPair (StarAlgHom.ofId ℂ _) (suspendedWeightRadius w s ν) (suspendedWeightBlock w s ν)
      (suspendedWeightBlock_selfAdjoint w s ν) (suspendedWeightBlock_sq w s ν) _
      (gaussianOddGenerator (suspendedWeightRadius w s ν),gaussianOddGenerator (-suspendedWeightRadius w s ν)) = _
  rw [spectralPair_gaussianOddGenerator,suspendedWeightRadius_sq,neg_add,Real.exp_add,
    Complex.coe_smul,smul_smul]
  unfold realWeightHeatCoefficient
  rw [neg_mul,one_mul]

theorem continuous_weightBlockFunction (f : C₀(ℝ,ℂ)) (ν : Excitation) :
    Continuous (fun s : ℝ => weightBlockFunction w f s ν) := by
  have hr : Continuous (fun s : ℝ => suspendedWeightRadius w s ν) := by
    unfold suspendedWeightRadius
    fun_prop
  have ht : Continuous (fun s : ℝ => suspendedWeightBlock w s ν) := by
    unfold suspendedWeightBlock
    fun_prop
  apply continuous_spectralPair _ _ _ _ _ _ _ _ hr ht (f.continuous.comp hr) (f.continuous.comp hr.neg)
  intro s hs
  change f (suspendedWeightRadius w s ν) = f (-suspendedWeightRadius w s ν)
  rw [hs,neg_zero]

def weightOscillatorValue (f : C₀(ℝ,ℂ)) (s : ℝ) : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (weightBlockFunction w f s) ‖f‖ (norm_nonneg _)
    (norm_weightBlockFunction_le w f s)

theorem weightOscillatorValue_gaussianEven (s : ℝ) :
    weightOscillatorValue w gaussianEvenGenerator s =Real.exp (-s^2) • realWeightHeat w 1 zero_le_one := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext ν
  change weightBlockFunction w gaussianEvenGenerator s ν (v ν) =
    Real.exp (-s^2) • (realWeightHeatBlock w 1 ν (v ν))
  rw [weightBlockFunction_gaussianEven,smul_apply]

theorem weightOscillatorValue_compact (f : C₀(ℝ,ℂ)) (s : ℝ) (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) : IsCompactOperator (weightOscillatorValue w f s) := by
  apply HilbertSum.fromBlocks_compact
  have hr : Tendsto (suspendedWeightRadius w s) cofinite atTop :=
    tendsto_atTop_mono (suspendedWeightRadius_ge_energy w s)
      (Real.tendsto_sqrt_atTop.comp (realWeightEnergy_tendsto w hw hp))
  have h₁ : Tendsto (fun ν => f (suspendedWeightRadius w s ν)) cofinite (𝓝 0) :=
    f.zero_at_infty'.comp (hr.mono_right atTop_le_cocompact)
  have hr' : Tendsto (fun ν => -suspendedWeightRadius w s ν) cofinite (cocompact ℝ) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (0:ℝ)
    simpa only [Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg (suspendedWeightRadius_nonneg w s _)] using hr
  have h₂ := f.zero_at_infty'.comp hr'
  have h₃ : Tendsto (fun ν => f (-suspendedWeightRadius w s ν)) cofinite (𝓝 0) := h₂
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_weightBlockFunction_le_values w f s)
    (by simpa only [norm_zero,max_self] using h₁.norm.max h₃.norm)

theorem norm_weightOscillatorValue_le_of (f : C₀(ℝ,ℂ)) (s C : ℝ) (hC : 0≤C)
    (h : ∀ ν, ‖weightBlockFunction w f s ν‖≤C) : ‖weightOscillatorValue w f s‖≤C := by
  have he : weightOscillatorValue w f s=HilbertSum.fromBlocks (weightBlockFunction w f s) C hC h := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext ν
    rfl
  rw [he]
  exact HilbertSum.norm_fromBlocks _ _ hC h

theorem norm_weightBlockFunction_le_of_radius (f : C₀(ℝ,ℂ)) (s : ℝ) (ν : Excitation)
    (R ε : ℝ) (h : ∀ z : ℝ, R < ‖z‖ → ‖f z‖≤ε) (hr : R<suspendedWeightRadius w s ν) :
    ‖weightBlockFunction w f s ν‖≤ε := by
  have hnorm : ‖suspendedWeightRadius w s ν‖=suspendedWeightRadius w s ν :=
    Real.norm_of_nonneg (suspendedWeightRadius_nonneg w s ν)
  apply (norm_weightBlockFunction_le_values w f s ν).trans
  exact max_le (h _ (by rwa [hnorm])) (h _ (by rwa [norm_neg,hnorm]))

theorem continuous_weightOscillatorValue (f : C₀(ℝ,ℂ)) (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) : Continuous (weightOscillatorValue w f) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨R,hR,hf⟩ := c0_vanishes f (ε/4) (by positivity)
  let hfin := finite_realWeightEnergy_sublevel w hw hp (R^2)
  let S := hfin.toFinset
  let T (s : ℝ) := HilbertSum.finiteBlocks (weightBlockFunction w f s) S
  have ht : Continuous T := by
    unfold T HilbertSum.finiteBlocks
    apply continuous_finsetSum S
    intro ν _
    exact continuous_const.clm_comp ((continuous_weightBlockFunction w f ν).clm_comp continuous_const)
  have hbound (s : ℝ) : ‖weightOscillatorValue w f s-T s‖≤ε/4 := by
    apply HilbertSum.norm_fromBlocks_sub_finiteBlocks_le _ _ _ _ _ _ (by positivity)
    intro ν hν
    have hdist : R^2<realWeightEnergy w ν := lt_of_not_ge fun hν' => hν (hfin.mem_toFinset.mpr hν')
    have hrad : R<Real.sqrt (realWeightEnergy w ν) := by
      rw [Real.lt_sqrt hR.le]
      exact hdist
    exact norm_weightBlockFunction_le_of_radius w f s ν R (ε/4) hf
      (hrad.trans_le (suspendedWeightRadius_ge_energy w s ν))
  obtain ⟨δ,hδ,hlocal⟩ := Metric.continuousAt_iff.mp ht.continuousAt (ε/2) (by positivity)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hh := hlocal hy
  rw [dist_eq_norm] at hh ⊢
  calc
    _ ≤ ‖weightOscillatorValue w f y-T y‖+‖T y-T s‖+‖weightOscillatorValue w f s-T s‖ := by
      rw [show weightOscillatorValue w f y-weightOscillatorValue w f s =
        (weightOscillatorValue w f y-T y)+(T y-T s)-
          (weightOscillatorValue w f s-T s) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε/4+ε/2+ε/4 := add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (hbound y) hh) (hbound s)
    _ = ε := by ring

theorem weightOscillatorValue_zero_at_infty (f : C₀(ℝ,ℂ)) :
    Tendsto (weightOscillatorValue w f) (cocompact ℝ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,_,hf⟩ := c0_vanishes f (ε/2) (by positivity)
  filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually_gt_atTop R] with s hs
  rw [dist_zero_right]
  refine (norm_weightOscillatorValue_le_of w f s (ε/2) (by positivity) fun ν => ?_).trans_lt (half_lt_self hε)
  exact norm_weightBlockFunction_le_of_radius w f s ν R (ε/2) hf
    (hs.trans_le (by simpa only [Real.norm_eq_abs] using suspendedWeightRadius_ge_abs w s ν))

def weightOscillatorField (f : C₀(ℝ,ℂ)) (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) :
    C₀(ℝ,ExcitationHilbert →L[ℂ] ExcitationHilbert) :=
  ⟨⟨weightOscillatorValue w f,continuous_weightOscillatorValue w f hw hp⟩,
    weightOscillatorValue_zero_at_infty w f⟩

def weightBlockFunctionHom (s : ℝ) (ν : Excitation) : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] SpinOps ν.support.card :=
  (weightBlockSpectralEval w s ν).toNonUnitalStarAlgHom.comp
    { toFun := fun f => (f (suspendedWeightRadius w s ν),f (-suspendedWeightRadius w s ν))
      map_add' := fun _ _ => rfl
      map_zero' := rfl
      map_smul' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }

theorem weightOscillatorValue_apply (f : C₀(ℝ,ℂ)) (s : ℝ) (v : ExcitationHilbert) (ν : Excitation) :
    weightOscillatorValue w f s v ν=weightBlockFunctionHom w s ν f (v ν) := rfl

theorem realWeightBlock_zero : realWeightBlock w (0 : Excitation)=0 := by
  have h : realWeightVector w (0:Excitation)=0 := by
    have hn := realWeightVector_norm_sq w (0:Excitation)
    rw [show realWeightEnergy w (0:Excitation)=0 by simp [realWeightEnergy]] at hn
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn)
  rw [realWeightBlock,h]
  exact (clOpRealLinear _).map_zero

theorem weightBlockFunction_vacuum (f : C₀(ℝ,ℂ)) (s : ℝ) :
    weightBlockFunction w f s (0:Excitation) (vacuum ((0:Excitation).support.card)) =
      f s • vacuum ((0:Excitation).support.card) := by
  let m := (0:Excitation).support.card
  let x : StageSpace m := (s,0,0)
  have hR : suspendedWeightRadius w s (0:Excitation)=bottRadius x := by
    rw [show x = (s,0,0) from rfl,bottRadius_axis,suspendedWeightRadius]
    simp [realWeightEnergy,Real.sqrt_sq_eq_abs]
  have hT : suspendedWeightBlock w s (0:Excitation)=bottOp x := by
    change s • spinParity m+realWeightBlock w (0:Excitation)=
      (s:ℂ) • spinParity m+clOp (complexPosition 0 0)
    rw [realWeightBlock_zero,complexPosition_zero,
      show clOp (0 : Vec m) = 0 from (clOpRealLinear m).map_zero]
    exact congrArg (· + (0 : SpinOps m)) (RCLike.real_smul_eq_coe_smul (K:=ℂ) s (spinParity m))
  have hE : weightBlockSpectralEval w s (0:Excitation)=bottSpectralEval x := by
    unfold weightBlockSpectralEval bottSpectralEval
    congr 1
  change weightBlockSpectralEval w s (0:Excitation)
    (f (suspendedWeightRadius w s (0:Excitation)),f (-suspendedWeightRadius w s (0:Excitation))) (vacuum m)=_
  rw [hE,hR,← bottFunction_apply]
  exact bottFunction_axis_vacuum f s

theorem weightOscillatorValue_vacuum_cutoff (f : C₀(ℝ,ℂ)) (R : ℝ)
    (hR : ∀ x : ℝ, R≤|x| → f x=0)
    (hgap : ∀ ν : Excitation, ν≠0 → R≤Real.sqrt (realWeightEnergy w ν)) (s : ℝ) :
    weightOscillatorValue w f s=f s • InnerProductSpace.rankOne ℂ oscillatorVacuum oscillatorVacuum := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext ν
  change weightBlockFunction w f s ν (v ν)=f s • (⟪oscillatorVacuum,v⟫_ℂ • oscillatorVacuum ν)
  by_cases hν : ν=0
  · subst ν
    rw [oscillatorVacuum_inner,oscillatorVacuum,lp.single_apply_self,zeroExcitation_vacuum_inner]
    have hv := Fock_zero_repr (v 0)
    calc
      _ = (v 0 ∅) • weightBlockFunction w f s 0 (vacuum ((0:Excitation).support.card)) := by
        rw [← map_smul,← hv]
      _ = _ := by rw [weightBlockFunction_vacuum,smul_comm (v 0 ∅) (f s),← hv]
  · rw [oscillatorVacuum,lp.single_apply_ne _ _ _ hν,smul_zero,smul_zero]
    have hrad := (hgap ν hν).trans (suspendedWeightRadius_ge_energy w s ν)
    have h₁ : f (suspendedWeightRadius w s ν)=0 := hR _ (by rwa [abs_of_nonneg (suspendedWeightRadius_nonneg _ _ _)])
    have h₂ : f (-suspendedWeightRadius w s ν)=0 := hR _ (by rwa [abs_neg,abs_of_nonneg (suspendedWeightRadius_nonneg _ _ _)])
    unfold weightBlockFunction
    rw [h₁,h₂]
    change weightBlockSpectralEval w s ν (0 : ℂ × ℂ) (v ν)=0
    rw [map_zero,zero_apply]

def weightOscillatorFunctionHom (hw : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) :
    C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,ExcitationHilbert →L[ℂ] ExcitationHilbert) where
  toFun f := weightOscillatorField w f hw hp
  map_zero' := by
    apply ZeroAtInftyContinuousMap.ext
    intro s
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext ν
    change weightOscillatorValue w 0 s v ν=0
    rw [weightOscillatorValue_apply,map_zero,zero_apply]
  map_add' f g := by
    apply ZeroAtInftyContinuousMap.ext
    intro s
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext ν
    change weightOscillatorValue w (f+g) s v ν=weightOscillatorValue w f s v ν+weightOscillatorValue w g s v ν
    simp only [weightOscillatorValue_apply,map_add,add_apply]
  map_smul' c f := by
    apply ZeroAtInftyContinuousMap.ext
    intro s
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext ν
    change weightOscillatorValue w (c • f) s v ν=c • weightOscillatorValue w f s v ν
    simp only [weightOscillatorValue_apply,map_smul,smul_apply]
  map_mul' f g := by
    apply ZeroAtInftyContinuousMap.ext
    intro s
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext ν
    change weightOscillatorValue w (f*g) s v ν=weightOscillatorValue w f s (weightOscillatorValue w g s v) ν
    simp only [weightOscillatorValue_apply,map_mul,mul_apply_eq_comp]
  map_star' f := by
    apply ZeroAtInftyContinuousMap.ext
    intro s
    change weightOscillatorValue w (star f) s=star (weightOscillatorValue w f s)
    rw [star_eq_adjoint,eq_adjoint_iff]
    intro x y
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro ν
    rw [weightOscillatorValue_apply,weightOscillatorValue_apply,map_star,star_eq_adjoint,adjoint_inner_left]

end Bost.Amenable.HigsonKasparov
