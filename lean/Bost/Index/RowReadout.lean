module

public import Bost.Index.FlatIntegral
public import Bost.Index.RowOperatorIdentities
public import Bost.Index.ResidualJetBounds
public import Bost.Index.SimplexDuration
public import Bost.Index.TestForms
public import Bost.LocallyCompact.HaarWindowCutGeometry
public import Bost.An.Ops.Window

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open ContinuousLinearMap (lsmul)
open scoped ENNReal NNReal Matrix.Norms.Operator Classical Topology

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling Bost.Bounds Bost.Analytic Timeline

section Density

variable {Y D V : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem integral_smul_density (Bv : V →L[ℝ] D →L[ℝ] V) (Λ : VectorMeasure Y D)
    {w : Y → ℝ} (hw : StronglyMeasurable w) (hwi : Λ.Integrable w)
    {f : Y → V} (hf : StronglyMeasurable f) {M₀ : ℝ} (hM : 0 ≤ M₀) (hF : ∀ y, ‖f y‖ ≤ M₀) :
    (∫ᵛ y, f y ∂[Bv; Λ.withDensity w (lsmul ℝ ℝ)]) = ∫ᵛ y, w y • f y ∂[Bv; Λ] := by
  let ν := Λ.withDensity w (lsmul ℝ ℝ)
  have : IsFiniteMeasure ν.variation := by
    change IsFiniteMeasure (Λ.withDensity w (lsmul ℝ ℝ)).variation
    rw [variation_withDensity hwi (fun r a => nnnorm_smul r a)]
    rw [variation_transpose_lsmul]
    exact isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_enorm.mp hwi.hasFiniteIntegral).ne
  let F := hf.approxBounded M₀
  have hleft : Tendsto (fun n => ∫ᵛ y, F n y ∂[Bv; ν]) atTop (𝓝 (∫ᵛ y, f y ∂[Bv; ν])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M₀)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun y => hf.tendsto_approxBounded_of_norm_le (hF y))
  have hright : Tendsto (fun n => ∫ᵛ y, w y • F n y ∂[Bv; Λ]) atTop (𝓝 (∫ᵛ y, w y • f y ∂[Bv; Λ])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun y => ‖w y‖*M₀)
      (fun n => (hw.smul (F n).stronglyMeasurable).aestronglyMeasurable) (hwi.norm.mul_const _)
      (fun n => ae_of_all _ fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hf.norm_approxBounded_le hM n y) (norm_nonneg _))
      (ae_of_all _ fun y => tendsto_const_nhds.smul (hf.tendsto_approxBounded_of_norm_le (hF y)))
  have he (n : ℕ) : (∫ᵛ y, F n y ∂[Bv; ν]) = ∫ᵛ y, w y • F n y ∂[Bv; Λ] := by
    let E := fun a : V => (F n) ⁻¹' {a}
    have hm (a : V) : MeasurableSet (E a) := (F n).measurableSet_fiber a
    have hInd (y : Y) : w y • F n y = ∑ a ∈ (F n).range, (E a).indicator w y • a := by
      rw [Finset.sum_eq_single (F n y)]
      · rw [indicator_of_mem (show y ∈ E (F n y) from rfl)]
      · intro a _ ha
        rw [indicator_of_notMem (show y ∉ E a from fun h => ha h.symm),zero_smul]
      · exact fun hn => False.elim (hn (SimpleFunc.mem_range_self _ _))
    calc
      _ = ∑ a ∈ (F n).range, Bv a (ν (E a)) := by
        rw [VectorMeasure.integral_eq_setToFun,setToFun_simpleFunc _ _ (F n).integrable_of_isFiniteMeasure]
        rfl
      _ = _ := by
        simp_rw [hInd]
        rw [VectorMeasure.integral_finsetSum (f := fun a y => (E a).indicator w y • a) _
          (fun a _ => (hwi.indicator (hm a)).smul_const a)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_smul_column Bv Λ _ (hwi.indicator (hm a)) a,VectorMeasure.integral_indicator (hm a),VectorMeasure.withDensity_apply hwi]
  exact tendsto_nhds_unique hleft (by simpa only [he] using hright)

theorem integral_prod_real_measure {Z : Type*} [MeasurableSpace Z]
    (Bv : V →L[ℝ] D →L[ℝ] V) (Λ : VectorMeasure Y D) (τ : Measure Z)
    [IsFiniteMeasure Λ.variation] [IsFiniteMeasure τ] {f : Y × Z → V}
    (hf : StronglyMeasurable f) {C : ℝ} (hF : ∀ z, ‖f z‖ ≤ C) :
    (∫ᵛ z, f z ∂[Bv; Λ.prod τ.toSignedMeasure (lsmul ℝ ℝ : ℝ →L[ℝ] D →L[ℝ] D).flip]) =
      ∫ᵛ y, (∫ z, f (y,z) ∂τ) ∂[Bv; Λ] := by
  have : IsFiniteMeasure τ.toSignedMeasure.variation := by rw [Measure.variation_toSignedMeasure]; infer_instance
  have hi : Integrable f (Λ.variation.prod τ.toSignedMeasure.variation) := by
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hF)
  rw [VectorMeasure.integral_prod (B := (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip) (C := Bv) hi]
  · simp_rw [VectorMeasure.integral_toSignedMeasure]
  · intro x y z
    simp only [ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply,_root_.map_smul,_root_.smul_apply]

end Density


variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  {K : Type*} [Fintype K] [DecidableEq K]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "M" => Matrix K K B
local notation "A₁" => BanachUnitization 𝕜 A
local instance rowReadoutRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

open Haar in
theorem tagCLM_pathMeasure_integral (p : M) (n : ℕ) {k : (Fin n → HaarLabel G) → ℝ}
    (hk : Measurable k) {C : ℝ} (hC : ∀ u, ‖k u‖ ≤ C)
    (i j : K) {E : Set (HaarLabel G)} (hE : MeasurableSet E) :
    tagCLM α μ E ((∫ᵛ u, k u ∂[lsmul ℝ ℝ; pathMeasure p n]) i j) =
      ∫ u in taggedEndpoint n ⁻¹' E, k u • word α p n u i j ∂wordMeasure (HaarLabel.measure μ) n := by
  let Λ := pathMeasure p n
  let ξ := wordMeasure (HaarLabel.measure μ) n
  let ν := ξ.restrict (taggedEndpoint n ⁻¹' E)
  let L : M →L[ℝ] A₁ := ((tagCLM α μ E).comp (matrixEntry α i j)).restrictScalars ℝ
  let F := fun u : Fin n → HaarLabel G => word α p n u i j
  have : IsFiniteMeasure Λ.variation := isFiniteMeasure_variation p n
  have hFi : Integrable F ξ := integrable_word_entry p n i j
  have hΛ (C' : Set (Fin n → HaarLabel G)) (hC' : MeasurableSet C') : L (Λ C') = ∫ u in C', F u ∂ν := by
    change tagCLM α μ E (pathMeasure p n C' i j) = _
    rw [represents_pathMeasure p n hC' i j E hE, MeasureTheory.setIntegral_indicator hC', Measure.restrict_restrict hC', inter_comm]
  have : IsFiniteMeasure (ν.withDensity fun u => ‖F u‖ₑ) :=
    isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_enorm.mp hFi.restrict.hasFiniteIntegral).ne
  have hki : Integrable k (Λ.variation + ν.withDensity fun u => ‖F u‖ₑ) :=
    Integrable.of_bound hk.aestronglyMeasurable C (ae_of_all _ hC)
  exact apply_integral_eq Λ L hFi.1.restrict hΛ hki

variable {X : Type*} [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]

open Haar in
omit [IsIsometricSMul G X] in
theorem baseLayer_integral_unweight (o : X) (p : M) {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (m : ℕ) (k : WordLayerDomain G m → ℝ) (hk : Measurable k) {C : ℝ} (hC : ∀ z, ‖k z‖ ≤ C)
    :
    (∫ᵛ z, (Real.exp (-b*totalLength (displacement o) (m+1) z.1) * k z) ∂[lsmul ℝ ℝ; baseLayer α o p b hm m]) =
      ∫ᵛ u, (∫ t, k (u,t) ∂durationMeasure m 9) ∂[lsmul ℝ ℝ; pathMeasure p (m+1)] := by
  let q : WordLayerDomain G m → ℝ := fun z => Real.exp (-b*totalLength (displacement o) (m+1) z.1) * k z
  let g : (Fin (m+1) → HaarLabel G) → ℝ := fun u => ∫ t, k (u,t) ∂durationMeasure m 9
  let ξ := wordMeasure (HaarLabel.measure μ) (m+1)
  let τ := durationMeasure m 9
  have hg : Measurable g := hk.stronglyMeasurable.integral_prod_right'.measurable
  let C' := C * τ.real univ
  have hC' (u : Fin (m+1) → HaarLabel G) : ‖g u‖ ≤ C' := norm_integral_le_of_norm_le_const (ae_of_all _ fun t => hC (u,t))
  have hqm : Measurable q := (Real.measurable_exp.comp ((measurable_lengthOf o m).const_mul (-b))).mul hk
  have hqB (z : WordLayerDomain G m) : |q z| ≤ C := by
    have hn : 0 ≤ totalLength (displacement o) (m+1) z.1 := Finset.sum_nonneg fun _ _ => displacement_nonneg _ _
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hn)
    rw [show q z = _ from rfl, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg (k z))).trans (by rw [one_mul, ← Real.norm_eq_abs]; exact hC z)
  have hre (z : WordLayerDomain G m) : q z * Real.exp (b*totalLength (displacement o) (m+1) z.1) = k z := by
    unfold q
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    have he : -b*totalLength (displacement o) (m+1) z.1 + b*totalLength (displacement o) (m+1) z.1 = 0 := by ring
    rw [he,Real.exp_zero,mul_one]
  let Λ := baseLayer α o p b hm m
  have : IsFiniteMeasure Λ.variation := isFiniteMeasure_baseLayer α o p b hm m
  let Q := (Λ.withDensity q (lsmul ℝ ℝ)).map (fun _ => ())
  have hrep : RepresentsMatrixLayer α p m 9 k (fun _ => ()) Q := by
    simpa only [hre] using represents_layer α o p b hm m hqm hqB (read := fun _ => ()) measurable_const
  have he : Q univ = ∫ᵛ z, q z ∂[lsmul ℝ ℝ; Λ] := by
    unfold Q
    rw [map_apply _ measurable_const MeasurableSet.univ, preimage_univ,
      VectorMeasure.withDensity_apply (Integrable.of_bound hqm.stronglyMeasurable.aestronglyMeasurable C
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hqB z)), VectorMeasure.setIntegral_univ]
  change (∫ᵛ z, q z ∂[lsmul ℝ ℝ; Λ]) = ∫ᵛ u, g u ∂[lsmul ℝ ℝ; pathMeasure p (m+1)]
  rw [← he]
  ext i j
  apply unitizedHaar_ext_of_setIntegral α μ
  · rw [(hrep univ MeasurableSet.univ i j).1,preimage_univ,MeasureTheory.setIntegral_univ,integral_smul_const]
    let u₀ : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
    have hTag := tagCLM_pathMeasure_integral α p (m+1) hg hC' i j (E := {HaarLabel.star}) measurableSet_star
    have hstar : taggedEndpoint (m+1) ⁻¹' ({HaarLabel.star} : Set (HaarLabel G)) = {u₀} := by
      ext u
      exact taggedEndpoint_eq_star_iff u
    have hG : HaarLabel.ofGroup ⁻¹' ({HaarLabel.star} : Set (HaarLabel G)) = ∅ := by
      ext h; simp [HaarLabel.ofGroup,HaarLabel.star]
    rw [hstar,MeasureTheory.integral_singleton,Measure.real,wordMeasure_star,ENNReal.toReal_one,one_smul,
      tagCLM_apply,indicator_of_mem (mem_singleton _),hG,MeasureTheory.setIntegral_empty,_root_.map_zero,add_zero] at hTag
    have hs := congrArg (scalarQuotient 𝕜 (I := A)) hTag
    have heq : word α p (m+1) u₀ i j = scalarSection 𝕜 ((Haar.scalarMatrix α p ^ (m+1)) i j) := by
      dsimp only [u₀]
      rw [word_star]
      rfl
    rw [heq] at hs
    change scalarQuotient 𝕜 ((∫ᵛ u, g u ∂[lsmul ℝ ℝ; pathMeasure p (m+1)]) i j) = g u₀ • (Haar.scalarMatrix α p ^ (m+1)) i j at hs
    exact hs.symm
  · intro V hV
    let E := HaarLabel.ofGroup '' V
    have hE : MeasurableSet E := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
    have hV' : HaarLabel.ofGroup ⁻¹' E = V := preimage_image_eq _ Sum.inr_injective
    have hstar : HaarLabel.star ∉ E := by rintro ⟨g,_,hg⟩; cases hg
    rw [← hV', (hrep univ MeasurableSet.univ i j).2 E hE, preimage_univ, univ_inter]
    let F := fun u : Fin (m+1) → HaarLabel G => (ofLp (word α p (m+1) u i j)).snd
    have hTag := tagCLM_pathMeasure_integral α p (m+1) hg hC' i j (E := E) hE
    rw [tagCLM_apply,indicator_of_notMem hstar,zero_add] at hTag
    let L := (idealCoordinateCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ
    have hword : Integrable (fun u => word α p (m+1) u i j) ξ := integrable_word_entry p (m+1) i j
    have hFg : Integrable (fun u => g u • word α p (m+1) u i j) ξ :=
      Integrable.mono' (hword.norm.const_mul C') (hg.stronglyMeasurable.aestronglyMeasurable.smul hword.1)
        (ae_of_all _ fun u => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC' u) (norm_nonneg _))
    have heq := congrArg L hTag
    rw [← L.integral_comp_comm hFg.integrableOn] at heq
    change (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp ((∫ᵛ u, g u ∂[lsmul ℝ ℝ; pathMeasure p (m+1)]) i j)).snd h ∂μ) =
      ∫ u in taggedEndpoint (m+1) ⁻¹' E, g u • F u ∂ξ at heq
    rw [heq]
    have hsprod : (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' E =
        (taggedEndpoint (m+1) ⁻¹' E) ×ˢ univ := by ext; simp
    rw [hsprod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hwordEq (u : Fin (m+1) → HaarLabel G) : wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) u = word α p (m+1) u := rfl
    have hF (z : WordLayerDomain G m) :
        (ofLp ((k z • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1) i j)).snd = k z • F z.1 := by
      rw [hwordEq]
      simp only [Matrix.smul_apply,WithLp.ofLp_smul,Unitization.toProd_smul,Prod.smul_snd,F]
    simp_rw [hF]
    have hFint : Integrable F ξ := L.integrable_comp hword
    have hFi : Integrable (fun z : WordLayerDomain G m => F z.1) ((ξ.restrict (taggedEndpoint (m+1) ⁻¹' E)).prod τ) :=
      hFint.restrict.comp_fst _
    have hi : Integrable (fun z : WordLayerDomain G m => k z • F z.1) ((ξ.restrict (taggedEndpoint (m+1) ⁻¹' E)).prod τ) :=
      Integrable.mono' (hFi.norm.const_mul C) (hk.stronglyMeasurable.aestronglyMeasurable.smul hFi.1)
        (ae_of_all _ fun z => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))
    rw [MeasureTheory.integral_prod _ hi]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun u => integral_smul_const (fun t => k (u,t)) (F u))

omit [IsIsometricSMul G X] in
theorem baseLayer_unweight_prod (o : X) (p : M) {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ) :
    (baseLayer α o p b hm m).withDensity
      (fun z => Real.exp (-b*totalLength (displacement o) (m+1) z.1)) (lsmul ℝ ℝ) =
      (Haar.pathMeasure p (m+1)).prod (durationMeasure m 9).toSignedMeasure (lsmul ℝ ℝ : ℝ →L[ℝ] M →L[ℝ] M).flip := by
  let Λ := baseLayer α o p b hm m
  let Pμ := Haar.pathMeasure p (m+1)
  let τ := durationMeasure m 9
  let w (z : WordLayerDomain G m) := Real.exp (-b*totalLength (displacement o) (m+1) z.1)
  have : IsFiniteMeasure Λ.variation := isFiniteMeasure_baseLayer α o p b hm m
  have : IsFiniteMeasure Pμ.variation := Haar.isFiniteMeasure_variation p (m+1)
  have hw : Measurable w := Real.measurable_exp.comp ((measurable_lengthOf o m).const_mul (-b))
  have hwb (z : WordLayerDomain G m) : ‖w z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
      (Finset.sum_nonneg fun _ _ => displacement_nonneg _ _))
  have hwi : Λ.Integrable w := Integrable.of_bound hw.stronglyMeasurable.aestronglyMeasurable 1 (ae_of_all _ hwb)
  have hrect (E : Set (Fin (m+1) → HaarLabel G)) (T : Set (Fin m → NNReal)) (hE : MeasurableSet E) (hT : MeasurableSet T) :
      (Λ.withDensity w (lsmul ℝ ℝ)) (E ×ˢ T) = (Pμ.prod τ.toSignedMeasure (lsmul ℝ ℝ : ℝ →L[ℝ] M →L[ℝ] M).flip) (E ×ˢ T) := by
    rw [VectorMeasure.withDensity_apply hwi,← VectorMeasure.integral_indicator (hE.prod hT),VectorMeasure.prod_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply,Measure.toSignedMeasure_apply_measurable hT]
    let k := (E ×ˢ T).indicator fun _ => (1:ℝ)
    have hk : Measurable k := measurable_const.indicator (hE.prod hT)
    have hkb (z : WordLayerDomain G m) : ‖k z‖ ≤ 1 := by by_cases hz : z ∈ E ×ˢ T <;> simp [k,hz]
    have he : (E ×ˢ T).indicator w = fun z => w z * k z := by funext z; unfold k; by_cases hz : z ∈ E ×ˢ T <;> simp [hz]
    rw [he,baseLayer_integral_unweight α o p hb hm m k hk hkb]
    have hg (u : Fin (m+1) → HaarLabel G) : (∫ t, k (u,t) ∂τ) = E.indicator (fun _ => τ.real T) u := by
      by_cases hu : u ∈ E
      · simp only [k,indicator_apply,mem_prod,hu,true_and]
        rw [show (fun t => if t ∈ T then (1:ℝ) else 0) = T.indicator (fun _ => (1:ℝ)) from rfl,MeasureTheory.integral_indicator hT,MeasureTheory.setIntegral_const,smul_eq_mul,mul_one,ite_true]
      · simp [k,mem_prod,hu]
    have hg' : (fun u => ∫ t, k (u,t) ∂τ) = E.indicator (fun _ => τ.real T) := funext hg
    change (∫ᵛ u, (∫ t, k (u,t) ∂τ) ∂[lsmul ℝ ℝ; Pμ]) = _
    rw [hg',VectorMeasure.integral_indicator_const _ hE]
    rfl
  change Λ.withDensity w (lsmul ℝ ℝ) = Pμ.prod τ.toSignedMeasure (lsmul ℝ ℝ : ℝ →L[ℝ] M →L[ℝ] M).flip
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · rw [← univ_prod_univ]
    exact hrect univ univ MeasurableSet.univ MeasurableSet.univ
  · rintro _ ⟨E,hE,T,hT,rfl⟩
    exact hrect E T hE hT

omit [IsIsometricSMul G X] in
theorem baseLayer_vector_integral_unweight (o : X) (p : M) {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ)
    (f : WordLayerDomain G m → M) (hf : StronglyMeasurable f) {C₀ : ℝ} (hC : 0 ≤ C₀) (hF : ∀ z, ‖f z‖ ≤ C₀) :
    (∫ᵛ z, Real.exp (-b*totalLength (displacement o) (m+1) z.1) • f z ∂[rowMul; baseLayer α o p b hm m]) =
      ∫ᵛ u, (∫ t, f (u,t) ∂durationMeasure m 9) ∂[rowMul; Haar.pathMeasure p (m+1)] := by
  let Λ := baseLayer α o p b hm m
  let Pμ := Haar.pathMeasure p (m+1)
  let τ := durationMeasure m 9
  let w (z : WordLayerDomain G m) := Real.exp (-b*totalLength (displacement o) (m+1) z.1)
  have : IsFiniteMeasure Λ.variation := isFiniteMeasure_baseLayer α o p b hm m
  have : IsFiniteMeasure Pμ.variation := Haar.isFiniteMeasure_variation p (m+1)
  have hw : Measurable w := Real.measurable_exp.comp ((measurable_lengthOf o m).const_mul (-b))
  have hwb (z : WordLayerDomain G m) : ‖w z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
      (Finset.sum_nonneg fun _ _ => displacement_nonneg _ _))
  have hwi : Λ.Integrable w := Integrable.of_bound hw.stronglyMeasurable.aestronglyMeasurable 1 (ae_of_all _ hwb)
  change (∫ᵛ z, w z • f z ∂[rowMul; Λ]) = _
  rw [← integral_smul_density rowMul Λ hw.stronglyMeasurable hwi hf hC hF,baseLayer_unweight_prod α o p hb hm m]
  exact integral_prod_real_measure rowMul Pμ τ hf hF

variable [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X]

def rowEvalClock {o : X} (y : RowIndex o) (i : ℤ) : ℝ := if i ≤ 0 then rowTimes y i else i+10

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
theorem rowEvalClock_zero {o : X} (y : RowIndex o) : rowEvalClock y 0 = 0 := by simp [rowEvalClock,rowTimes]

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
theorem rowEvalClock_openCuts {o : X} (y : RowIndex o) : OpenCuts (rowEvalClock y) := by
  set d := rowLength y with hd
  have hcut : ∀ k : ℕ, k < d → (y.val.1.val.2.2 k).1 ∈ Ioo (-1:ℝ) 0 := y.val.1.property.1
  have hinc : ∀ a b : ℕ, a < b → b < d → (y.val.1.val.2.2 a).1 < (y.val.1.val.2.2 b).1 := y.val.1.property.2.1
  refine ⟨strictMono_int_of_lt_succ (fun i => ?_),-(d:ℤ)-1,?_⟩
  · by_cases hi : 0 < i
    · simp only [rowEvalClock,ite_eq_right (not_le.mpr hi),ite_eq_right (by omega : ¬ i+1 ≤ 0)]
      push_cast
      linarith
    by_cases hi₀ : i = 0
    · subst i
      rw [rowEvalClock_zero]
      norm_num [rowEvalClock]
    have hiN : ¬0 ≤ i := by omega
    by_cases h1 : 0 ≤ i+1
    · rw [show i+1 = 0 by omega,rowEvalClock_zero,rowEvalClock,ite_eq_left (by omega),rowTimes,ite_eq_right hiN]
      by_cases h2 : -(d:ℤ) ≤ i
      · rw [ite_eq_left h2]
        exact (hcut _ (by omega)).2
      · rw [ite_eq_right h2]
        have : (i:ℝ) + d ≤ 0 := by exact_mod_cast (by omega : i + (d:ℤ) ≤ 0)
        linarith
    simp only [rowEvalClock,ite_eq_left (by omega : i ≤ 0),ite_eq_left (by omega : i+1 ≤ 0),rowTimes,ite_eq_right hiN,ite_eq_right h1,← hd]
    by_cases h2 : -(d:ℤ) ≤ i
    · rw [ite_eq_left h2,ite_eq_left (by omega : -(d:ℤ) ≤ i+1)]
      have h3 : (i+1+d).toNat = (i+d).toNat+1 := by omega
      rw [h3]
      exact hinc _ _ (Nat.lt_succ_self _) (by omega)
    rw [ite_eq_right h2]
    by_cases h3 : -(d:ℤ) ≤ i+1
    · rw [ite_eq_left h3]
      have he : (i+1+d).toNat = 0 := by omega
      rw [he]
      have : (i:ℝ)+d = -1 := by exact_mod_cast (by omega : i + (d:ℤ) = -1)
      linarith [(hcut 0 (by omega)).1]
    rw [ite_eq_right h3]
    push_cast
    linarith
  · rw [rowEvalClock_zero,rowEvalClock,ite_eq_left (by omega),rowTimes,ite_eq_right (by omega),ite_eq_right (by omega)]
    push_cast
    linarith

def haarSetting (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G) :
    Setting G X (HaarLabel G) M where
  W := Haar.haarIncrements p hp
  C := C
  o := o
  σ := σ
  hσ := hσ

omit [MetricSpace X] [IsIsometricSMul G X] [ContinuousSMul G X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
theorem ext_haar_coset (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (y : RowIndex o) {m : ℕ} (u : Fin (m+1) → HaarLabel G) (i : ℤ) (him : i ≤ m) :
    (haarSetting α p hp σ hσ C).lift ((haarSetting α p hp σ hσ C).ext (rowLabel y) u) i • o =
      kernelLabels (rowHistory σ y) u i • o := by
  let S := haarSetting α p hp σ hσ C
  change σ (S.ext (rowLabel y) u i) • o = _
  rw [hσ]
  have he : Fin.cons (HaarLabel.groupValue (u 0)) (fun j : Fin m => HaarLabel.groupValue (u j.succ)) = fun j => HaarLabel.groupValue (u j) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  by_cases hi : i ≤ 0
  · simp only [Setting.ext,extLabels,ite_true,kernelLabels,Bost.An.Rows.extendB,hi,rowHistory]
    exact (hσ _).symm
  simp only [Setting.ext,extLabels,ite_false,kernelLabels,Bost.An.Rows.extendB,hi,he,Setting.appended]
  change Bost.An.Rows.walk (fun j => HaarLabel.groupValue (u j)) (min i (m:ℤ)).toNat • o = _
  rw [min_eq_left him]

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
omit [IsIsometricSMul G X] [ContinuousSMul G X] in
theorem haar_residual_coefficients (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (y : RowIndex o) {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hpos : ∀ i, (0:ℝ) < t i) (hT : (∑ i, (t i:ℝ)) ≤ 9) :
    let S := haarSetting α p hp σ hσ C
    let w := kernelTimes (rowTimes y) t
    let b := S.ext (rowLabel y) u
    S.transport b m w = Real.exp (C.logZ (kernelLabels (rowHistory σ y) u) 0 m w) ∧
      S.coeffC Kernel.cut m b w = -residualWordForm .even C (rowHistory σ y) (rowTimes y) u t ∧
      Kernel.S C (S.lift b) w m 0 = residualWordForm .odd C (rowHistory σ y) (rowTimes y) u t := by
  intro S w b
  have hv : OpenCuts w := by
    have he : kernelTimes (rowEvalClock y) t = w := by
      funext i
      by_cases hi : i ≤ 0
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_true,rowEvalClock,rowTimes,le_refl,ite_true]
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_false]
    rw [← he]
    exact openCuts_kernelTimes _ (rowEvalClock_openCuts y) t hpos hT
  have hJ : FiniteJumps (rowLabel y) := by
    apply (Set.finite_Ico (-(rowLength y : ℤ)) 0).subset
    intro i hi
    simp only [Set.mem_Ico]
    by_contra h
    exact hi (congrArg (rowInitial y) (Fin.ext (show min _ _ = min _ _ by omega)))
  have hb : Tame (S.lift b) := Concat.tame_lift S (Concat.jumps_ext S hJ u)
  let b' := kernelLabels (rowHistory σ y) u
  have hb' : Tame b' := tame_kernelLabels _ _
  have htame := tame_past hb (m:ℤ)
  have htame' := tame_past hb' (m:ℤ)
  have he (i : ℤ) : past (S.lift b) (m:ℤ) i • o = past b' (m:ℤ) i • o := by
    unfold past
    exact ext_haar_coset α p hp σ hσ C y u _ (min_le_right _ _)
  have h1 := sameCuts C hv hb htame (m := (m:ℤ)) (b' := past (S.lift b) (m:ℤ)) (v' := w)
    (fun i hi => (congrArg (S.lift b) (min_eq_left hi)).symm) (fun _ _ => rfl)
    (fun i hi => by simp only [past,min_eq_right hi.le,min_eq_right (show (m:ℤ) ≤ i+1 by omega)])
  have h2 := sameCuts C hv hb' htame' (m := (m:ℤ)) (b' := past b' (m:ℤ)) (v' := w)
    (fun i hi => (congrArg b' (min_eq_left hi)).symm) (fun _ _ => rfl)
    (fun i hi => by simp only [past,min_eq_right hi.le,min_eq_right (show (m:ℤ) ≤ i+1 by omega)])
  refine ⟨?_,?_,?_⟩
  · change Real.exp (C.logZ (S.lift b) 0 m w) = Real.exp (C.logZ b' 0 m w)
    rw [h1.logZ 0 m le_rfl (by positivity) le_rfl,h2.logZ 0 m le_rfl (by positivity) le_rfl,hC.logZ htame htame' he]
  · rw [S.coeffC_eq m b hv hb]
    change -Kernel.R C (S.lift b) w m 0 = -Kernel.R C b' w m 0
    rw [h1.R_eq hb htame m le_rfl (by simp),h2.R_eq hb' htame' m le_rfl (by simp),hC.R htame htame' he]
  · change Kernel.S C (S.lift b) w m 0 = Kernel.S C b' w m 0
    rw [h1.S_eq hb htame m le_rfl (by simp),h2.S_eq hb' htame' m le_rfl (by simp),hC.S htame htame' he]

theorem terminal_expansion {D : Type*} [NormedRing D] [NormedAlgebra ℝ D]
    (m : ℤ) (J₀ : Finset ℤ) (hJ₀ : m ∉ J₀) (f : Gr D)
    (hzero : ∀ I, ¬ I ⊆ insert m J₀ → f I = 0)
    (hhor : ∀ᶠ S : Finset ℤ in atTop, Gr.interior S f = 0) :
    f = ∑ J ∈ J₀.powerset, (⟨fun I => terminal m J I • f J⟩ : Gr D) := by
  let T (J : Finset ℤ) : Gr D := ⟨fun I => terminal m J I • f J⟩
  let g := ∑ J ∈ J₀.powerset, T J
  have hdiag (I : Finset ℤ) (hi : m ∉ I) : f I = g I := by
    simp only [g,T,Gr.sum_apply]
    have hz (J : Finset ℤ) (hJ : J ∈ J₀.powerset) (hn : J ≠ I) : terminal m J I = 0 := by
      by_contra h
      obtain ⟨hs,hc,_⟩ := terminal_minor m (fun hm => hJ₀ (Finset.mem_powerset.mp hJ hm)) h
      exact hn (Finset.eq_of_subset_of_card_le (fun i hI => (Finset.mem_insert.mp (hs hI)).resolve_left (fun h => hi (h ▸ hI))) hc.ge).symm
    by_cases hI : I ∈ J₀.powerset
    · rw [Finset.sum_eq_single_of_mem I hI (fun J hJ hn => by rw [hz J hJ hn,zero_smul]),terminal_diag m hi,one_smul]
    · rw [Finset.sum_eq_zero (fun J hJ => by rw [hz J hJ (fun h => hI (h ▸ hJ)),zero_smul])]
      apply hzero
      intro h
      apply hI
      exact Finset.mem_powerset.mpr fun i hI' => (Finset.mem_insert.mp (h hI')).resolve_left (fun e => hi (e ▸ hI'))
  obtain ⟨S,hS⟩ := (eventually_atTop.1 hhor)
  let U := S ∪ insert m J₀
  have hu : Gr.interior U f = 0 := hS _ Finset.subset_union_left
  have hm : m ∈ U := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hg : Gr.interior U g = 0 := by
    simp only [g,_root_.map_sum]
    refine Finset.sum_eq_zero fun J hJ => ?_
    ext I
    have he : Gr.interior U (terminal m J) I = 0 := by rw [interior_terminal hm (fun j hj => Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_powerset.mp hJ hj)))]; rfl
    simp only [Gr.interior_apply,Gr.sum_apply,ins_apply] at he ⊢
    calc
      _ = (∑ i ∈ U, if i ∈ I then 0 else (-1 : ℤ) ^ (insert i I |>.filter (· < i)).card • terminal m J (insert i I)) • f J := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [zero_smul]
        · exact (smul_assoc ((-1 : ℤ) ^ (insert i I |>.filter (· < i)).card) (terminal m J (insert i I)) (f J)).symm
      _ = _ := by rw [he,zero_smul,Gr.zero_apply]
  ext I
  by_cases hI : m ∈ I
  · let L := I.erase m
    have hL : m ∉ L := Finset.notMem_erase _ _
    have hz := congrArg (fun a : Gr D => a L) (show Gr.interior U (f-g) = 0 by rw [_root_.map_sub,hu,hg,sub_zero])
    rw [interior_apply,Gr.sum_apply,Finset.sum_eq_single_of_mem m hm] at hz
    · rw [ins_apply,ite_eq_right hL,show insert m L = I from Finset.insert_erase hI] at hz
      have hz' := congrArg (((-1:ℤ)^(I.filter (· < m)).card) • ·) hz
      rw [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul,Gr.zero_apply,smul_zero,Gr.sub_apply] at hz'
      exact sub_eq_zero.mp hz'
    · intro i _ hi
      rw [ins_apply,Gr.sub_apply,hdiag _ (by simp [L,Ne.symm hi]),sub_self,smul_zero,ite_self]
  exact hdiag I hI

theorem shifted_terminal_expansion {D : Type*} [NormedRing D] [NormedAlgebra ℝ D]
    (m : ℕ) (f : Gr D) (hzero : ∀ I, ¬ I ⊆ insert 0 (Finset.Ioo (-(m:ℤ)) 0) → f I = 0)
    (hhor : ∀ᶠ S : Finset ℤ in atTop, Gr.interior S f = 0) :
    push (Reidx.shift (m:ℤ)) f = ∑ J ∈ wordMarks m, (⟨fun I => terminal m J I • f (J.image (· - (m:ℤ)))⟩ : Gr D) := by
  let J₀ := Finset.Ioo (-(m:ℤ)) 0
  have h₀ : 0 ∉ J₀ := by simp [J₀]
  ext I
  rw [push_shift_apply,congrArg (fun a : Gr D => a (I.image (·-(m:ℤ)))) (terminal_expansion 0 J₀ h₀ f hzero hhor)]
  simp only [Gr.sum_apply]
  refine Finset.sum_bij (fun J _ => J.image (·+(m:ℤ))) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [wordMarks,Finset.mem_powerset]
    rintro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have h := Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hj)
    exact Finset.mem_Ioo.mpr (by omega)
  · intro Ja hJa Jb hJb h
    have := congrArg (fun J : Finset ℤ => J.image (·-(m:ℤ))) h
    simp only [Finset.image_image,show ((fun x : ℤ => x-m) ∘ (fun x => x+m)) = id from funext fun x => add_sub_cancel_right x m,Finset.image_id] at this
    exact this
  · intro J hJ
    refine ⟨J.image (·-(m:ℤ)),?_ ,?_⟩
    · rw [Finset.mem_powerset]
      rintro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have h := Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hj)
      exact Finset.mem_Ioo.mpr (by omega)
    · rw [Finset.image_image,show ((fun x : ℤ => x+m) ∘ (fun x => x-m)) = id from funext fun x => sub_add_cancel x m, Finset.image_id]
  · intro J hJ
    let C : Column := ⟨J,fun i hi => (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hi)).2⟩
    have he : J.image (·+(m:ℤ)) = C.move m := rfl
    rw [he,terminal_shift,push_shift_apply]
    simp only [Column.move,C,Finset.image_image]
    rw [show ((fun x : ℤ => x-m) ∘ (fun x => x+m)) = id from funext fun x => add_sub_cancel_right x m,Finset.image_id]

theorem integrand_terminal {D : Type*} [NormedRing D] [NormedAlgebra ℝ D]
    (m : ℕ) (a : Gr ℝ) (f : Gr D) (I : Finset ℤ)
    (hzero : ∀ L, ¬ L ⊆ insert 0 (Finset.Ioo (-(m:ℤ)) 0) → f L = 0)
    (hhor : ∀ᶠ S : Finset ℤ in atTop, Gr.interior S f = 0) :
    (mapHom (algebraMap ℝ D) a * push (Reidx.shift (m:ℤ)) f) I =
      ∑ J ∈ wordMarks m, (a * terminal m J) I • f (J.image (·-(m:ℤ))) := by
  rw [shifted_terminal_expansion m f hzero hhor,Finset.mul_sum,Gr.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Gr.mul_apply,Gr.mapHom_apply,Finset.sum_smul]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Algebra.smul_def (R := ℝ) (terminal m J (I\K)),← mul_assoc,← map_mul,← Algebra.smul_def,smul_assoc]

theorem kernel_terminal_support {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] {m : ℕ}
    (w : ℤ → ℝ) (hw : Monotone w) (hLong : w 0 + 1 ≤ w m) (f : (ℤ → ℝ) → Gr D)
    (hPast : ∀ v I, (∃ j ∈ I, 0 < j) → f v I = 0)
    (hRecent : ∀ I j, j ∈ I → (w ∘ Reidx.shift (m:ℤ)) j ≤ (w ∘ Reidx.shift (m:ℤ)) 0-1 → f (w ∘ Reidx.shift (m:ℤ)) I = 0) :
    ∀ I, ¬ I ⊆ insert 0 (Finset.Ioo (-(m:ℤ)) 0) → f (w ∘ Reidx.shift m) I = 0 := by
  intro I hI
  obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp hI
  by_cases h : 0 < j
  · exact hPast _ _ ⟨j,hj,h⟩
  have hjm : j ≤ -(m:ℤ) := by
    by_contra! h'
    apply hn
    rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hj0
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_Ioo.mpr ⟨h',hj0⟩)
  apply hRecent _ j hj
  change w (j+(m:ℤ)) ≤ w (0+(m:ℤ))-1
  rw [zero_add]
  have := hw (show j+(m:ℤ) ≤ 0 by omega)
  linarith

def residualCoeffForm {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) (kind : ResidualKind) (m : ℕ) : Setting.Form X ℝ :=
  match kind with
  | .even => -S.coeffC Kernel.cut m
  | .odd => fun L w => Kernel.S S.C (S.lift L) w m 0

namespace Setting

def RecentOnOpenCuts {X D : Type*} [NormedRing D] [NormedAlgebra ℝ D] (f : Form X D) : Prop :=
  ∀ L v I, FiniteJumps L → OpenCuts v → ∀ i ∈ I, v i ≤ v 0-1 → f L v I = 0

def HorizontalOnOpenCuts {X D : Type*} [NormedRing D] [NormedAlgebra ℝ D] (f : Form X D) : Prop :=
  ∀ L v, FiniteJumps L → OpenCuts v → ∀ᶠ U : Finset ℤ in atTop, Gr.interior U (f L v) = 0

end Setting

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
omit [IsIsometricSMul G X] [ContinuousSMul G X] in
theorem haar_residual_integrand_terminal (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (kind : ResidualKind) (y : RowIndex o) {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hpos : ∀ i, (0:ℝ) < t i) (hT : (∑ i, (t i:ℝ)) ≤ 9) (hLong : 1 ≤ ∑ i, (t i:ℝ))
    (f : Setting.Form X M) (hPast : ∀ L v I, (∃ j ∈ I, 0 < j) → f L v I = 0)
    (hRecent : Setting.RecentOnOpenCuts f)
    (hBasic : Setting.HorizontalOnOpenCuts f) :
    let S := haarSetting α p hp σ hσ C
    let w := kernelTimes (rowTimes y) t
    (-1 : ℤ) ^ (m * (rowMarks y).card) • S.integrand m (residualCoeffForm S kind m) f (rowLabel y) u w (rowMarks y ∪ future m) =
      ∑ J ∈ wordMarks m,
        residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J u t •
          f (S.col (rowLabel y) u) (w ∘ Reidx.shift (m:ℤ)) (J.image (·-(m:ℤ))) := by
  intro S w
  have he := haar_residual_coefficients α p hp σ hσ C hC y u t hpos hT
  let L := S.col (rowLabel y) u
  have hOpen : OpenCuts w := by
    have heq : kernelTimes (rowEvalClock y) t = w := by
      funext i
      by_cases hi : i ≤ 0
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_true,rowEvalClock,rowTimes,le_refl,ite_true]
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_false]
    rw [← heq]
    exact openCuts_kernelTimes _ (rowEvalClock_openCuts y) t hpos hT
  have hmono := hOpen.strict.monotone
  have htime : w 0 + 1 ≤ w m := by
    have hlen := kernelTimes_length (rowTimes y) t
    simp only [Kernel.len,zero_add] at hlen
    change w m - w 0 = ∑ j, (t j:ℝ) at hlen
    linarith
  have hL := Concat.jumps_col S (finiteJumps_rowLabel y) u
  have hTerminal := openCuts_shift hOpen (show (0:ℤ) ≤ m by omega)
  have hzero := kernel_terminal_support w hmono htime (f L) (hPast L) (fun I j hj ht => hRecent L _ I hL hTerminal j hj ht)
  have hhor : ∀ᶠ U : Finset ℤ in atTop, Gr.interior U (f L (w ∘ Reidx.shift (m:ℤ))) = 0 :=
    hBasic L _ hL hTerminal
  have hi : S.integrand m (residualCoeffForm S kind m) f (rowLabel y) u w (rowMarks y ∪ future m) =
      ∑ J ∈ wordMarks m,
        ((S.transport (S.ext (rowLabel y) u) m w • residualCoeffForm S kind m (S.ext (rowLabel y) u) w) * terminal m J) (rowMarks y ∪ future m) •
        f L (w ∘ Reidx.shift (m:ℤ)) (J.image (·-(m:ℤ))) := integrand_terminal m _ _ _ hzero hhor
  rw [hi,Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hc : residualCoeffForm S kind m (S.ext (rowLabel y) u) w = residualWordForm kind C (rowHistory σ y) (rowTimes y) u t := by
    cases kind with
    | even => change -(S.coeffC Kernel.cut m (S.ext (rowLabel y) u) w) = _; rw [he.2.1,neg_neg]
    | odd => exact he.2.2
  rw [show S.transport (S.ext (rowLabel y) u) m w = _ from he.1,hc,smul_mul_assoc,Gr.smul_apply]
  simp only [residualWordCoefficient,entry,w,L]
  rw [← Int.cast_smul_eq_zsmul ℝ,smul_smul]
  simp only [smul_eq_mul]
  congr 1
  push_cast
  ring

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
theorem putCuts_eq_kernelTimes {o : X} (y : RowIndex o) {m : ℕ} (t : Fin m → NNReal) :
    putCuts (rowEvalClock y) (durationCumulative t) = kernelTimes (rowTimes y) t := by
  funext i
  by_cases hi : i ≤ 0
  · simp [putCuts,rowEvalClock,kernelTimes,Bost.An.Rows.extendT,hi,rowTimes]
  have hi₀ : 0 < i := not_le.mp hi
  by_cases hm : i ≤ m
  · have hj : i.toNat-1 < m := by omega
    simp [putCuts,hi,hi₀,hm,kernelTimes,Bost.An.Rows.extendT,Bost.An.Rows.time,hj,kernelCutTimes,durationCumulative,rowEvalClock_zero]
  · simp [putCuts,hi,hi₀,hm,kernelTimes,Bost.An.Rows.extendT,rowEvalClock]

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
theorem simplex_duration_row {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    {o : X} (y : RowIndex o) (m : ℕ) (F : (ℤ → ℝ) → Gr D) (hF : GCD 0 F) (I : Finset ℤ) :
    simplex 9 m F (rowEvalClock y) I = ∫ t, (-1:ℤ)^(m*I.card) • F (kernelTimes (rowTimes y) t) (I ∪ future m) ∂durationMeasure m 9 := by
  have hc : Continuous (durationCumulative (m := m)) := continuous_pi fun i => continuous_finsetSum _ fun j _ => NNReal.continuous_coe.comp (continuous_apply j)
  have hF' : StronglyMeasurable fun t : Fin m → NNReal => (-1:ℤ)^(m*I.card) • F (kernelTimes (rowTimes y) t) (I ∪ future m) := by
    simp_rw [← putCuts_eq_kernelTimes y]
    exact (((continuous_cutEvaluation F hF (rowEvalClock y) (I ∪ future m)).comp hc).const_smul ((-1:ℤ)^(m*I.card))).stronglyMeasurable
  simp only [simplex,Gr.mk_apply]
  rw [simplexRaw_integral 9 (rowEvalClock y) (by rw [rowEvalClock_zero]; norm_num) m F hF, rowEvalClock_zero,sub_zero]
  rw [durationMeasure,integral_map_of_stronglyMeasurable (measurable_durationMap m) hF']
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  rw [← MeasureTheory.integral_smul]
  apply setIntegral_congr_fun (isCompact_orderedTimeSimplex m 9).measurableSet
  intro t ht
  have he : durationCumulative (durationMap t) = t := funext fun i => durationCumulative_durationMap ht i
  change _ • F (putCuts (rowEvalClock y) t) (I ∪ future m) = _ • F (kernelTimes (rowTimes y) (durationMap t)) (I ∪ future m)
  rw [← putCuts_eq_kernelTimes y,he]

def rowWeight {o : X} (n ζ κ : ℝ) (y : RowIndex o) : ℝ :=
  (ζ*n)^y.val.2.card * Real.exp (κ * Timeline.coordinateVariation o y.val.1.val)

omit [DiscreteTopology X] [BorelSpace X] [DecidableEq X] in
theorem rowWeight_measurable {o : X} (n ζ κ : ℝ) : Measurable (rowWeight (o := o) n ζ κ) :=
  ((measurable_of_countable (fun J : Finset ℕ => (ζ*n)^J.card)).comp (measurable_snd.comp measurable_subtype_coe)).mul
    (Real.measurable_exp.comp ((measurable_rowVariation (o := o)).const_mul κ))

omit [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
theorem rowWeight_one_le {o : X} {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) (y : RowIndex o) : 1 ≤ rowWeight n ζ κ y := by
  have hv (a b : X) (l : List X) : 0 ≤ variationBetween a b l := by
    induction l generalizing a with
    | nil => exact dist_nonneg
    | cons x xs ih => exact add_nonneg dist_nonneg (ih x)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hζ) (Real.one_le_exp (mul_nonneg hκ (hv _ _ _)))

omit [IsIsometricSMul G X] [MeasurableSingletonClass X] in
omit [T2Space G] in
theorem rowCoefficient_unweight {o : X} (σ : X → G) (C : Conn G) (kind : ResidualKind)
    {n ζ κ b : ℝ} (hζ : 1 ≤ ζ*n) (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m) :
    rowWeight n ζ κ y * ((rowWeight n ζ κ (readRow o m J.val z))⁻¹ * rowCoefficient σ C kind n ζ κ b m J (y,z)) =
      Real.exp (-b*totalLength (displacement o) (m+1) z.1) *
        (if z ∈ LongSet m ∧ (readRow o m J.val z).val.2.card = J.val.card then
          residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2 else 0) := by
  classical
  have hζ' : ζ*n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hζ)
  unfold rowCoefficient
  dsimp only
  split_ifs with h
  · simp only [rowWeight,h.2,rowMarks_card]
    rw [Real.exp_sub,show κ * (Timeline.coordinateVariation o (readRow o m J.val z).val.1.val - Timeline.coordinateVariation o y.val.1.val) =
      κ * Timeline.coordinateVariation o (readRow o m J.val z).val.1.val - κ * Timeline.coordinateVariation o y.val.1.val by ring,Real.exp_sub]
    rw [neg_mul,Real.exp_neg]
    field_simp [hζ',Real.exp_ne_zero]
  · simp

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
omit [IsIsometricSMul G X] [ContinuousSMul G X] in
theorem stateForm_terminal_read (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (y : RowIndex o) {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hpos : ∀ i, (0:ℝ) < t i) (hT : (∑ i, (t i:ℝ)) ≤ 9) (hLong : 1 ≤ ∑ i, (t i:ℝ))
    (J : Column) (hJ : J ∈ Column.window m) (F : State G ℝ) (hF : UniformChartTest F) (hInv : FrameInvariant o F)
    (ψ : MarkedWindow X → ℝ) (hRead : ∀ z : TerminalWindowChart (G := G) o, F z.history z.frame z.clock z.marks =
      if z.column.2.card = z.marks.card then ψ z.column else 0) :
    let S := haarSetting α p hp σ hσ C
    let w := kernelTimes (rowTimes y) t
    let z := markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) (J.move m) u t
    stateForm (D := M) σ F (S.col (rowLabel y) u) (w ∘ Reidx.shift (m:ℤ)) J.val =
      (if z.2.card = (J.move m).card then ψ z else 0) • (1:M) := by
  intro S w z
  let b := kernelLabels (rowHistory σ y) u
  let x := History.atCut b (tame_kernelLabels _ _) m
  let c := groupEndpoint (m+1) u
  let v := fun i : ℤ => w (i+m) - w m
  have hv₀ : v 0 = 0 := by simp [v]
  have hw₀ : w 0 = 0 := by simp [w,kernelTimes,Bost.An.Rows.extendT]
  have hw_m : w m = ∑ j, (t j:ℝ) := by
    have h := kernelTimes_length (rowTimes y) t
    simpa only [Kernel.len,zero_add,show kernelTimes (rowTimes y) t 0 = 0 from hw₀,sub_zero] using h
  have hw : StrictMono w := by
    have hEq : kernelTimes (rowEvalClock y) t = w := by
      funext i
      by_cases hi : i ≤ 0
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_true,rowEvalClock,rowTimes,le_refl]
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_false]
    rw [← hEq]
    exact (openCuts_kernelTimes _ (rowEvalClock_openCuts y) t hpos hT).strict
  have hclock : StrictMono v := by
    intro i j hij
    exact sub_lt_sub_right (hw (by omega)) _
  let pth := normalizedWindow (labelKey o (rowInitial y) u) (rowOld y) t
  have ho : StrictMono (rowOld y) := fun i j hij => y.val.1.property.2.1 _ _ hij j.isLt
  have ho₀ : ∀ i, rowOld y i < 0 := fun i => (rowOld_mem y i).2
  let chart : TerminalWindowChart (G := G) o :=
    { history := x
      frame := c
      clock := v
      marks := J.val
      timeline := pth
      ordered := normalizedWindow_pairwise _ _ _ ho ho₀ hpos
      profile := fun a => normalizedHaarWindow_profile o a (rowInitial y) (rowOld y) (rowTimes y) v u t x hclock.monotone hv₀ hLong
        (fun i => by change w ((i:ℤ)-m+m)-w m = _; rw [sub_add_cancel,hw_m])
        (fun i => by
          change b (min ((i:ℤ)-m+1) 0+m) • o = _
          rw [min_eq_left (by omega : (i:ℤ)-m+1 ≤ 0),show (i:ℤ)-m+1+m = (i:ℤ)+1 by omega]
          exact kernelLabels_eq_added o (rowHistory σ y) u i)
      negative := fun i hi => (J.property i hi).ne
      orderedMarks := fun i _ j _ hij => sub_lt_sub_right (hclock hij) _
      cut := fun i hi => by
        have hmem := Finset.mem_Ioo.mp ((Column.mem_window m J).mp hJ (Finset.mem_image_of_mem (· + (m:ℤ)) hi))
        change (v i-v 0,c⁻¹ • (b (min i 0+m) • o),c⁻¹ • (b (min (i+1) 0+m) • o)) ∈ cutLabels pth.initial pth.cuts
        rw [hv₀,sub_zero,min_eq_left (J.property i hi).le,min_eq_left (by have := J.property i hi; omega)]
        change (w (i+m)-w m,c⁻¹ • (b (i+m) • o),c⁻¹ • (b (i+1+m) • o)) ∈ cutLabels pth.initial pth.cuts
        rw [hw_m,show i+1+m = i+m+1 by omega]
        exact normalizedHaarWindow_cutLabels o (rowInitial y) (rowOld y) (rowHistory σ y) (rowTimes y) u t (i+m) hmem.1 hmem.2 }
  have hcol : chart.column = z := by
    let w' := windowCoordinates o (reduceWindow (-1) 0 pth)
    change (w',_) = (w',_)
    refine Prod.ext (show w' = w' from rfl) ?_
    change windowMarks J.val (fun i => v i-v 0) w' = windowMarks (J.move m) (fun i => w i-∑ j, (t j:ℝ)) w'
    ext j
    simp only [mem_windowMarks,Column.move,Finset.mem_image,v,zero_add,hw_m,sub_self,sub_zero]
    constructor
    · rintro ⟨hj,i,hi,he⟩
      exact ⟨hj,i+m,⟨i,hi,rfl⟩,he⟩
    · rintro ⟨hj,i,⟨k,hk,rfl⟩,he⟩
      exact ⟨hj,k,hk,he⟩
  have htot : S.W.total u = c := by
    change ((List.ofFn fun j => HaarLabel.groupValue (u j)).take (m+1)).prod = _
    rw [List.take_of_length_le (by rw [List.length_ofFn]),show c = groupEndpoint (m+1) u from rfl,groupEndpoint,groupValue_endpoint_prod,List.map_ofFn]
    rfl
  have hEq := hInv (testHistory σ (S.col (rowLabel y) u)) x 1 c (fun i => by
    rw [testHistory_b σ (Concat.jumps_col S (finiteJumps_rowLabel y) u)]
    simp only [oldLift,inv_one,one_smul,hσ]
    change S.col (rowLabel y) u (min i 0) = c⁻¹ • (b (min i 0+m) • o)
    rw [Concat.col_apply,htot]
    have hExt := ext_haar_coset α p hp σ hσ C y u (min i 0 + m) (by omega)
    change σ (S.ext (rowLabel y) u (min i 0+m)) • o = _ at hExt
    rw [hσ] at hExt
    rw [hExt])
  have hclock' := (hF.basic x c).time (w ∘ Reidx.shift (m:ℤ)) (-w m)
  have heq : Gr.translate (w ∘ Reidx.shift (m:ℤ)) (-w m) = v := by funext i; change w (i+m) + -w m = w (i+m)-w m; rw [sub_eq_add_neg]
  rw [heq] at hclock'
  rw [stateForm_apply,hEq,← hclock']
  have hr := hRead chart
  rw [hcol] at hr
  have hcJ : (J.move m).card = J.val.card := Finset.card_image_of_injective _ (add_left_injective _)
  change F x c v J.val = (if z.2.card = J.val.card then ψ z else 0) at hr
  rw [hr,hcJ]

theorem gcd0_coeffC {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)
    (m : ℕ) {L : ℤ → X} (hL : FiniteJumps L) : GCD 0 (S.coeffC Kernel.cut m L) := by
  have hEv (j : ℕ) {L' : ℤ → X} (h : FiniteJumps L') : GCD 0 (S.coeffW j L') :=
    (S.gcd_ev (Ser.w j) L' (Concat.tame_lift S h)).of_le (by norm_num)
  have hcut : ContDiff ℝ 0 Kernel.cut := cutoff_cut.smooth.of_le (by norm_num)
  have hcut1 : ContDiff ℝ 0 (deriv Kernel.cut) := contDiff_zero.mpr (cutoff_cut.smooth.continuous_deriv (by simp))
  have hχ (i j : ℤ) : CD 0 (fun w => Kernel.cut (w i-w j)) := CD.comp hcut ((CD.coord _).sub (CD.coord _))
  have hdχ : GCD 0 (dchiT Kernel.cut m) := GCD.smul (CD.comp hcut1 ((CD.coord _).sub (CD.coord _))) (GCD.const _)
  refine GCD.add ((hdχ.mul (hEv m hL)).zsmul _) (GCD.sum fun i hi => ?_)
  have hcoef : CD 0 (fun w => Kernel.cut (w i-w 0)*Kernel.cut (w m-w i)-chiT Kernel.cut m w) :=
    ((hχ i 0).mul (hχ m i)).sub (hχ m 0)
  exact (GCD.smul hcoef ((hEv i (Concat.jumps_trunc hL i)).mul ((hEv (m-i) (Concat.jumps_drop hL i)).pull _))).zsmul _

theorem gcd0_residualCoeffForm {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)
    (kind : ResidualKind) (m : ℕ) {L : ℤ → X} (hL : FiniteJumps L) : GCD 0 (residualCoeffForm S kind m L) := by
  cases kind with
  | even => exact (gcd0_coeffC S m hL).neg
  | odd => exact (Kernel.cd_S S.C (Concat.tame_lift S hL) m 0).of_le (by simp)

def rawReadoutV {o : X} (σ : X → G) (C : Conn G) (kind : ResidualKind) (y : RowIndex o)
    (m : ℕ) (J : Finset ℤ) (g : RowIndex o → M) (z : WordLayerDomain G m) : M :=
  if z ∈ LongSet m ∧ (readRow o m J z).val.2.card = J.card then
    residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J z.1 z.2 • g (readRow o m J z) else 0

omit [IsIsometricSMul G X] [MeasurableSingletonClass X] in
omit [T2Space G] [Fintype K] [DecidableEq K] in
theorem rawReadoutV_measurable {o : X} (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o)
    (kind : ResidualKind) (y : RowIndex o) (m : ℕ) (J : Finset ℤ) {g : RowIndex o → M} (hg : StronglyMeasurable g) :
    StronglyMeasurable (rawReadoutV α σ C kind y m J g) := by
  have hr := measurable_readRow (G := G) o m J
  have hmark : Measurable fun z : WordLayerDomain G m => (readRow o m J z).val.2.card :=
    (measurable_of_countable (Finset.card : Finset ℕ → ℕ)).comp (measurable_snd.comp (measurable_subtype_coe.comp hr))
  have hk := (continuous_residualWordCoefficient (m := m) kind hC (rowHistory σ y) (rowTimes y) (rowMarks y) J).measurable.stronglyMeasurable
  exact (hk.smul (hg.comp_measurable hr)).ite ((measurableSet_longSet m).inter (measurableSet_eq_fun hmark measurable_const)) stronglyMeasurable_const

def TerminalReadout {o : X} (p : M) (hp : p*p = p) (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (f : Setting.Form X M) (g : RowIndex o → M) : Prop :=
  ∀ (y : RowIndex o) (m : ℕ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal),
    (∀ i, (0:ℝ) < t i) → (∑ i, (t i:ℝ)) ≤ 9 → 1 ≤ ∑ i, (t i:ℝ) →
    ∀ J ∈ wordMarks m,
      f ((haarSetting α p hp σ hσ C).col (rowLabel y) u) (kernelTimes (rowTimes y) t ∘ Reidx.shift (m:ℤ))
          (J.image (·-(m:ℤ))) =
        if (readRow o m J (u,t)).val.2.card = J.card then g (readRow o m J (u,t)) else 0

omit [MeasurableSingletonClass X] in
omit [IsIsometricSMul G X] in
theorem terminalReadout_stateForm (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (F : State G ℝ) (hF : UniformChartTest F) (hInv : FrameInvariant o F)
    (ψ : MarkedWindow X → ℝ) (hRead : ∀ z : TerminalWindowChart (G := G) o, F z.history z.frame z.clock z.marks =
      if z.column.2.card = z.marks.card then ψ z.column else 0) :
    TerminalReadout α p hp σ hσ C (stateForm σ F) (fun y => ψ (rowEmbed y) • (1:M)) := by
  intro y m u t hpos hT hLong J hJ
  let K := Column.ofAbsolute m J (Finset.mem_powerset.mp hJ)
  have hK : K ∈ Column.window m := (Column.mem_window m K).mpr (by rw [Column.move_ofAbsolute]; exact Finset.mem_powerset.mp hJ)
  have hterm := stateForm_terminal_read α p hp σ hσ C y u t hpos hT hLong K hK F hF hInv ψ hRead
  dsimp only at hterm
  rw [show K.move m = J from Column.move_ofAbsolute _ _ _] at hterm
  have hLong' : (u,t) ∈ LongSet m := ⟨hLong,hpos⟩
  have hposJ (i : ℤ) (hi : i ∈ J) : 0 < i := (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hi)).1
  have hwindow : rowEmbed (readRow o m J (u,t)) = markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J u t := by
    change readWindow o m J (u,t) = _
    unfold readWindow
    rw [ite_eq_left ⟨hLong',hposJ⟩]
    exact markedNormalizedWindow_eq_of_long o _ _ _ _ _ _ _ hposJ _ _ (fun i => Fin.elim0 i) (rowOld_nonpos y) hLong
  rw [← hwindow] at hterm
  change _ = (if (readRow o m J (u,t)).val.2.card = J.card then ψ (rowEmbed (readRow o m J (u,t))) else 0) • (1:M) at hterm
  rw [show stateForm (D := M) σ F ((haarSetting α p hp σ hσ C).col (rowLabel y) u) (kernelTimes (rowTimes y) t ∘ Reidx.shift (m:ℤ)) (J.image (·-(m:ℤ))) = _ from hterm]
  split_ifs <;> simp

omit [MeasurableSingletonClass X] in
omit [IsIsometricSMul G X] in
theorem form_residual_integrand_read (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (kind : ResidualKind) (y : RowIndex o) {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hpos : ∀ i, (0:ℝ) < t i) (hT : (∑ i, (t i:ℝ)) ≤ 9)
    (f : Setting.Form X M) (hPast : ∀ L v I, (∃ j ∈ I, 0 < j) → f L v I = 0)
    (hRecent : Setting.RecentOnOpenCuts f) (hBasic : Setting.HorizontalOnOpenCuts f)
    (g : RowIndex o → M) (hRead : TerminalReadout α p hp σ hσ C f g) :
    let S := haarSetting α p hp σ hσ C
    (-1:ℤ)^(m*(rowMarks y).card) • S.integrand m (residualCoeffForm S kind m) f (rowLabel y) u
      (kernelTimes (rowTimes y) t) (rowMarks y ∪ future m) = ∑ J : WordMark m, rawReadoutV α σ C kind y m J g (u,t) := by
  intro S
  by_cases hLong : 1 ≤ ∑ i,(t i:ℝ)
  · rw [haar_residual_integrand_terminal α p hp σ hσ C hC kind y u t hpos hT hLong f hPast hRecent hBasic,
      Finset.sum_coe_sort (s := wordMarks m) (f := fun J => rawReadoutV α σ C kind y m J g (u,t))]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [hRead y m u t hpos hT hLong J hJ]
    have hLong' : (u,t) ∈ LongSet m := ⟨hLong,hpos⟩
    unfold rawReadoutV
    by_cases hcard : (readRow o m J (u,t)).val.2.card = J.card <;> simp [hLong',hcard]
  · have hr := haar_residual_coefficients α p hp σ hσ C hC y u t hpos hT
    have hz : residualWordForm kind C (rowHistory σ y) (rowTimes y) u t = 0 :=
      residualWordForm_zero_of_length _ _ _ _ _ _ (Or.inl (by linarith))
    have he : residualCoeffForm S kind m (S.ext (rowLabel y) u) (kernelTimes (rowTimes y) t) = 0 := by
      cases kind with
      | even => change -(S.coeffC Kernel.cut m (S.ext (rowLabel y) u) (kernelTimes (rowTimes y) t)) = _; rw [hr.2.1,hz,neg_zero,neg_zero]
      | odd => exact hr.2.2.trans hz
    simp only [Setting.integrand,he,smul_zero,_root_.map_zero,zero_mul,Gr.zero_apply]
    have hR (J : WordMark m) : rawReadoutV α σ C kind y m J g (u,t) = 0 := by
      unfold rawReadoutV
      exact ite_eq_right (fun h => hLong h.1.1)
    simp only [hR,Finset.sum_const_zero]

omit [MeasurableSingletonClass X] in
omit [IsIsometricSMul G X] in
theorem form_residual_term_read (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (kind : ResidualKind) (y : RowIndex o) (m : ℕ)
    (f : Setting.Form X M) (hSmooth : ∀ L, FiniteJumps L → GCD 0 (f L))
    (hPast : ∀ L v I, (∃ j ∈ I, 0 < j) → f L v I = 0)
    (hRecent : Setting.RecentOnOpenCuts f) (hBasic : Setting.HorizontalOnOpenCuts f)
    (g : RowIndex o → M) (hg : StronglyMeasurable g) (hRead : TerminalReadout α p hp σ hσ C f g)
    {b : ℝ} (hb : 0 ≤ b) (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    {B₀ : ℝ} (hBound : ∀ (J : WordMark m) z, ‖rawReadoutV α σ C kind y m J g z‖ ≤ B₀) :
    (haarSetting α p hp σ hσ C).T m 9 (residualCoeffForm (haarSetting α p hp σ hσ C) kind m) f (rowLabel y) (rowEvalClock y) (rowMarks y) =
      ∑ J : WordMark m, ∫ᵛ z, Real.exp (-b*totalLength (displacement o) (m+1) z.1) • rawReadoutV α σ C kind y m J g z
        ∂[rowMul; baseLayer α o p b hm m] := by
  let S := haarSetting α p hp σ hσ C
  let k := fun J : WordMark m => rawReadoutV α σ C kind y m J g
  let τ := durationMeasure m 9
  let g' (J : WordMark m) (u : Fin (m+1) → HaarLabel G) := ∫ t, k J (u,t) ∂τ
  have hk (J : WordMark m) : StronglyMeasurable (k J) := rawReadoutV_measurable α σ C hC kind y m J hg
  have hB : 0 ≤ B₀ := (norm_nonneg _).trans (hBound ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩ (fun _ => HaarLabel.star,fun _ => 0))
  have hki (J : WordMark m) (u : Fin (m+1) → HaarLabel G) : Haar.NIntegrable (fun t => k J (u,t)) τ :=
    Integrable.of_bound ((hk J).comp_measurable measurable_prodMk_left).aestronglyMeasurable B₀ (ae_of_all _ fun t => hBound J (u,t))
  have hg' (J : WordMark m) : StronglyMeasurable (g' J) := (hk J).integral_prod_right'
  have hgb (J : WordMark m) (u : Fin (m+1) → HaarLabel G) : ‖g' J u‖ ≤ B₀*τ.real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun t => hBound J (u,t))
  have hbnd : FiniteJumps (rowLabel y) := finiteJumps_rowLabel y
  have hG (u : Fin (m+1) → HaarLabel G) : GCD 0 (S.integrand m (residualCoeffForm S kind m) f (rowLabel y) u) := by
    apply Concat.gcd_igr S m (y := Concat.lab S (rowLabel y) u) (Concat.jumps_ext S hbnd u)
    · exact gcd0_residualCoeffForm S kind m (Concat.jumps_ext S hbnd u)
    · exact hSmooth _ (Concat.jumps_col S hbnd u)
  have hpoint (u : Fin (m+1) → HaarLabel G) :
      simplex 9 m (S.integrand m (residualCoeffForm S kind m) f (rowLabel y) u) (rowEvalClock y) (rowMarks y) = ∑ J, g' J u := by
    rw [simplex_duration_row y m _ (hG u)]
    have he : ∀ᵐ t ∂τ, (-1:ℤ)^(m*(rowMarks y).card) • S.integrand m (residualCoeffForm S kind m) f (rowLabel y) u
      (kernelTimes (rowTimes y) t) (rowMarks y ∪ future m) = ∑ J, k J (u,t) := by
      filter_upwards [ae_durationMeasure_positive m 9,ae_durationMeasure_sum_le m (by norm_num : (0:ℝ) ≤ 9)] with t ht ht'
      exact form_residual_integrand_read α p hp σ hσ C hC kind y u t ht ht' f hPast hRecent hBasic g hRead
    rw [MeasureTheory.integral_congr_ae he,MeasureTheory.integral_finsetSum _ (fun J _ => hki J u)]
  let Λ := Haar.pathMeasure p (m+1)
  have : IsFiniteMeasure Λ.variation := Haar.isFiniteMeasure_variation p (m+1)
  have hgi (J : WordMark m) : Haar.NIntegrable (g' J) Λ.variation := Integrable.of_bound (hg' J).aestronglyMeasurable _ (ae_of_all _ (hgb J))
  change (∫ᵛ u, simplex (rowEvalClock y 0+9) m (S.integrand m (residualCoeffForm S kind m) f (rowLabel y) u) (rowEvalClock y) (rowMarks y) ∂[rowMul; Λ]) = _
  rw [rowEvalClock_zero,zero_add]
  simp_rw [hpoint]
  rw [VectorMeasure.integral_finsetSum _ (fun J _ => hgi J)]
  refine Finset.sum_congr rfl fun J _ => ?_
  exact (baseLayer_vector_integral_unweight α o p hb hm m (k J) (hk J) hB (hBound J)).symm

omit [IsIsometricSMul G X] [DiscreteTopology X] [DecidableEq X] in
theorem haarSetting_good (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) {C₀ : ℝ} (hjet : ConnJointBound C 2 C₀) :
    Concat.Good (haarSetting α p hp σ hσ C) where
  meas x y := by
    change MeasurableSet {h : HaarLabel G | HaarLabel.groupValue h • x = y}
    exact measurableSet_eq_fun ((continuous_id.smul continuous_const).measurable.comp HaarLabel.measurable_groupValue) measurable_const
  coset := hC
  theta := ⟨C₀,fun v b s hv hb => (hjet b v s [] hb hv (by simp)).1⟩

omit [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X] in
omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X] in
theorem residualWordCoefficient_uniform_bound {o : X} (σ : X → G) (C : Conn G)
    {A₀ : ℝ} (hA : 0 ≤ A₀) (hjet : ConnJointBound C 2 A₀) (kind : ResidualKind) (y : RowIndex o) (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (J : WordMark m) (z : WordLayerDomain G m), z ∈ LongSet m →
      |residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2| ≤ C₀ := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound 1
  obtain ⟨Z,hZ,hz⟩ := hjet.z hA
  let A := max (2*kernelJetScale 1 A₀) (4*kernelJetScale 1 A₀)
  let c := max (residualRCost 1 U m) (residualSCost 0 A₀ U m)
  have hA' : 1 ≤ A := by exact (by linarith [kernelJetScale_one 1 A₀] : 1 ≤ 2*kernelJetScale 1 A₀).trans (le_max_left _ _)
  have hc : 0 ≤ c := by unfold c residualRCost; have := zero_le_one.trans hU; positivity
  let I := rowMarks y ∪ future m
  let B₀ := degreeBase A I.card
  have hB₀ : 1 ≤ B₀ := by
    exact one_le_mul_of_one_le_of_one_le hA' (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num))
  refine ⟨Z * (2:ℝ)^I.card * (c*B₀^I.card),by positivity,fun J z hLong => ?_⟩
  let w := kernelTimes (rowTimes y) z.2
  let b := kernelLabels (rowHistory σ y) z.1
  let F := residualWordForm kind C (rowHistory σ y) (rowTimes y) z.1 z.2
  have hb := tame_kernelLabels (rowHistory σ y) z.1
  by_cases hT : (∑ i, (z.2 i:ℝ)) ≤ 9
  · have hw : OpenCuts w := by
      have he : kernelTimes (rowEvalClock y) z.2 = w := by
        funext i
        by_cases hi : i ≤ 0 <;> simp [w,kernelTimes,Bost.An.Rows.extendT,hi,rowEvalClock]
      rw [← he]
      exact openCuts_kernelTimes _ (rowEvalClock_openCuts y) z.2 hLong.2 hT
    have hlen : Kernel.len w 0 m ≤ 9 := by rw [kernelTimes_length]; exact hT
    have hz' : Real.exp (C.logZ b 0 m w) ≤ Z := by
      have he : |w m-w 0| ≤ 9 := by rw [abs_of_nonneg (sub_nonneg.mpr (hw.strict.monotone (by positivity)))]; simpa only [Kernel.len,zero_add] using hlen
      simpa only [clockJet,Conn.z,abs_of_nonneg (Real.exp_nonneg _)] using hz b w 0 m [] hb hw.strict.monotone he (by simp)
    have hF (K : Finset ℤ) (hK : K ⊆ I) : |F K| ≤ c*B₀^I.card := by
      have hh : |F K| ≤ c*(degreeBase A K.card)^K.card := by
        cases kind with
        | even =>
          have h := kernelR_formJetBound hjet hA hb w hw.strict.monotone 0 m hlen hU hcut
          exact (h.mono (show 0 ≤ (1:ℕ) by omega) (le_max_left _ _) (le_max_left _ _)).2.2.2 [] K (by simp)
        | odd =>
          have h := kernelS_formJetBound hjet hA hb w hw.strict.monotone 0 m hlen hU hcut
          exact (h.mono (show 0 ≤ (0:ℕ) by rfl) (le_max_right _ _) (le_max_right _ _)).2.2.2 [] K (by simp)
      refine hh.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by unfold degreeBase; positivity)
        (degreeBase_mono (zero_le_one.trans hA') (Finset.card_le_card hK)) _).trans (pow_le_pow_right₀ hB₀ (Finset.card_le_card hK))) hc)
    have hmark : (m:ℤ) ∉ J.val := fun e => lt_irrefl _ (Finset.mem_Ioo.mp (Finset.mem_powerset.mp J.property e)).2
    have hs (L : Finset ℤ) : |terminal m J.val L| ≤ 1 := by
      by_cases h : terminal m J.val L = 0
      · simp [h]
      · exact (terminal_minor m hmark h).2.2.le
    have hEntry : |entry F m (rowMarks y) J.val| ≤ (2:ℝ)^I.card*(c*B₀^I.card) := by
      unfold entry
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      change |(F * terminal m J.val) I| ≤ _
      rw [Gr.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => c*B₀^I.card) fun K hK => ?_).trans_eq ?_)
      · simp only [← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact (mul_le_mul (hF K (Finset.mem_powerset.mp hK)) (hs _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      · rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    change |Real.exp (C.logZ b 0 m w)*entry F m (rowMarks y) J.val| ≤ _
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _),mul_assoc]
    exact mul_le_mul hz' hEntry (abs_nonneg _) hZ
  · have hzero : F = 0 := by
      apply residualWordForm_zero_of_length
      right
      cases kind <;> linarith
    change |Real.exp (C.logZ b 0 m w)*entry F m (rowMarks y) J.val| ≤ _
    simp [hzero,entry]
    positivity

omit [MeasurableSingletonClass X] in
omit [T2Space G] [IsIsometricSMul G X] in
theorem rawReadoutV_bdd {o : X} (σ : X → G) (C : Conn G) {A₀ : ℝ} (hA : 0 ≤ A₀) (hjet : ConnJointBound C 2 A₀)
    (kind : ResidualKind) (y : RowIndex o) (m : ℕ) (g : RowIndex o → M)
    (hg : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x, x.val.2.card ≤ m → ‖g x‖ ≤ B₀) :
    ∃ B₀ : ℝ, ∀ (J : WordMark m) z, ‖rawReadoutV α σ C kind y m J g z‖ ≤ B₀ := by
  obtain ⟨C₀,hC,hc⟩ := residualWordCoefficient_uniform_bound σ C hA hjet kind y m
  obtain ⟨K₀,hK,hk⟩ := hg
  refine ⟨C₀*K₀,fun J z => ?_⟩
  unfold rawReadoutV
  split_ifs with h
  · rw [norm_smul,Real.norm_eq_abs]
    have hj : J.val.card ≤ m := by
      have hs := Finset.card_le_card (Finset.mem_powerset.mp J.property)
      simp only [Int.card_Ioo] at hs
      omega
    exact mul_le_mul (hc J z h.1) (hk _ (h.2.trans_le hj)) (norm_nonneg _) hC
  · simp [mul_nonneg hC hK]

omit [IsIsometricSMul G X] in
theorem exists_test_terminalReadout (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x)
    (C : Conn G) {g : RowIndex o → M} (hg : g ∈ tests o M) :
    ∃ F : State G ℝ, UniformChartTest F ∧ TerminalReadout α p hp σ hσ C (stateForm σ F) g ∧ Bounded g ∧
      (∀ y, stateForm σ F (rowLabel y) (rowEvalClock y) (rowMarks y) = g y) := by
  obtain ⟨P,hP,d,φ,a,hφ,rfl⟩ := hg
  obtain ⟨F,hF,hInv,hRow,hCol⟩ := exists_uniformMarkedWindowTest σ φ a o
    (fun i => (hφ i).1) (fun i => (hφ i).2.1) P hP hσ
  let ψ : MarkedWindow X → ℝ := fun z => P (normalizedCylinderCoordinates z.1)*windowExterior φ a z
  refine ⟨F,hF,terminalReadout_stateForm α p hp σ hσ C F hF hInv ψ hCol,?_,?_⟩
  · refine ⟨((measurable_windowTest P (fun i => (hφ i).1.continuous) a).stronglyMeasurable).smul_const (1:M),
      ‖P‖ * Fintype.card (Equiv.Perm (Fin d)) * ‖(1:M)‖,by positivity,fun y => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_windowTest_le P (fun i t => (hφ i).2.2 t) a y) (norm_nonneg _)
  · intro y
    rw [(hF.toInputForm (D:=M) σ).past (rowLabel y) (rowEvalClock y) (rowTimes y) (fun i hi => ite_eq_left hi),
      stateForm_row_read σ hσ y hF.supported]
    exact congrArg (fun x : ℝ => x • (1:M)) (hRow y.val.1 y.val.2 y.property)

omit [DiscreteTopology X] [BorelSpace X] [DecidableEq X] in
omit [T2Space G] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X] in
theorem bounded_unweight {o : X} {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {g : RowIndex o → M} (hg : Bounded g) :
    Bounded (fun z => (rowWeight n ζ κ z)⁻¹ • g z) := by
  obtain ⟨hm,B₀,hB,hb⟩ := hg
  refine ⟨((rowWeight_measurable n ζ κ).inv.stronglyMeasurable).smul hm,B₀,hB,fun y => ?_⟩
  have hZ := rowWeight_one_le hζ hκ y
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (zero_le_one.trans hZ)]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hZ) (norm_nonneg _)).trans (by simpa using hb y)

end Bost.Index
