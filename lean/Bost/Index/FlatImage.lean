module

public import Bost.Index.FlatIntegral
public import Bost.Index.FlatTail
public import Bost.Index.KernelComparison

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open ContinuousLinearMap (lsmul)
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling Bost.Bounds Bost.Analytic Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] {o : X}
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {d : ℕ}

local notation "B" => BanachUnitization ℂ (HaarCrossedProduct α μ)
local notation "D" => Matrix (Fin d) (Fin d) B
local notation "A₁" => BanachUnitization ℂ A
local instance flatImageRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ _

open scoped Classical in
theorem pathMeasure_quotient (p : D) (m : ℕ) {E : Set (Fin m → HaarLabel G)} (hE : MeasurableSet E)
    (i j : Fin d) : scalarQuotient ℂ (Haar.pathMeasure p m E i j) =
      if (fun _ => HaarLabel.star) ∈ E then (scalarMatrix α p ^ m) i j else 0 := by
  let a : Fin m → HaarLabel G := fun _ => HaarLabel.star
  have hrep := Haar.represents_pathMeasure p m hE i j {HaarLabel.star} Haar.measurableSet_star
  have hpre : taggedEndpoint m ⁻¹' {HaarLabel.star} = {a} := by
    ext u
    exact taggedEndpoint_eq_star_iff u
  rw [Haar.tagCLM_apply,indicator_of_mem (mem_singleton _),hpre,Measure.restrict_singleton,
    wordMeasure_star,one_smul,MeasureTheory.integral_dirac] at hrep
  have hr := congrArg (scalarQuotient ℂ) hrep
  have hnone : HaarLabel.ofGroup ⁻¹' ({HaarLabel.star} : Set (HaarLabel G)) = ∅ := by
    ext g; simp [HaarLabel.ofGroup,HaarLabel.star]
  simp only [_root_.map_add,scalarQuotient_includeIdeal,add_zero] at hr
  change scalarQuotient ℂ (Haar.pathMeasure p m E i j) = _ at hr
  by_cases ha : a ∈ E
  · rw [ite_eq_left ha,hr,indicator_of_mem ha,Haar.word_star]
    rfl
  · rw [ite_eq_right ha,hr,indicator_of_notMem ha,_root_.map_zero]

theorem pathMeasure_endpoint (p : D) (m : ℕ) {E : Set (Fin m → HaarLabel G)} (hE : MeasurableSet E)
    {V : Set G} (hV : MeasurableSet V) (i j : Fin d) :
    (∫ g in V, (ofLp (Haar.pathMeasure p m E i j)).snd g ∂μ) =
      ∫ u in E ∩ taggedEndpoint m ⁻¹' (HaarLabel.ofGroup '' V),
        (ofLp (Haar.word α p m u i j)).snd ∂wordMeasure (HaarLabel.measure μ) m := by
  let S := HaarLabel.ofGroup '' V
  have hS := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
  have hv : HaarLabel.ofGroup ⁻¹' S = V := preimage_image_eq _ Sum.inr_injective
  have hn : HaarLabel.star ∉ S := by rintro ⟨g,_,hg⟩; cases hg
  have hrep := Haar.represents_pathMeasure p m hE i j S hS
  rw [Haar.tagCLM_apply,indicator_of_notMem hn,zero_add,hv,MeasureTheory.setIntegral_indicator hE,inter_comm] at hrep
  let L := (idealCoordinateCLM (𝕜 := ℂ) (A := A)).restrictScalars ℝ
  have he := congrArg L hrep
  rw [← L.integral_comp_comm (Haar.integrable_word_entry p m i j).integrableOn] at he
  exact he

omit [IsIsometricSMul G X] in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem baseLayer_zero_rectangle (p : D) (hp0 : Integrable (fun g => Real.exp ((0:ℝ)*displacement o g)*‖densityMatrix α p g‖) μ)
    (m : ℕ) {E : Set (Fin (m+1) → HaarLabel G)} (hE : MeasurableSet E) {T : Set (Fin m → NNReal)} (hT : MeasurableSet T) :
    baseLayer α o p 0 hp0 m (E ×ˢ T) = (durationMeasure m 9).real T • Haar.pathMeasure p (m+1) E := by
  classical
  have hrep := (baseLayer_spec α o p 0 hp0 m).2
  have hrep' : RepresentsMatrixLayer α p m 9 (fun _ => 1) id (baseLayer α o p 0 hp0 m) := by
    simpa only [zero_mul,Real.exp_zero] using hrep
  ext i j
  apply unitizedHaar_ext_of_setIntegral α μ
  · rw [(hrep' _ (hE.prod hT) i j).1, Matrix.smul_apply]
    change _ = (durationMeasure m 9).real T • scalarQuotient ℂ (Haar.pathMeasure p (m+1) E i j)
    rw [pathMeasure_quotient α p (m+1) hE]
    have ha : ((fun t : Fin m → NNReal => id ((fun _ => HaarLabel.star : Fin (m+1) → HaarLabel G),t)) ⁻¹' (E ×ˢ T)) =
        if (fun _ => HaarLabel.star) ∈ E then T else ∅ := by
      ext t
      by_cases h : (fun _ => HaarLabel.star) ∈ E <;> simp [h]
    rw [ha]
    split_ifs <;> simp
  · intro V hV
    let S := HaarLabel.ofGroup '' V
    have hS := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
    have hv : HaarLabel.ofGroup ⁻¹' S = V := preimage_image_eq _ Sum.inr_injective
    have heq : id ⁻¹' (E ×ˢ T) ∩ (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' S =
      (E ∩ taggedEndpoint (m+1) ⁻¹' S) ×ˢ T := by
      ext z; simp only [mem_inter_iff,mem_preimage,mem_prod,id_eq]; tauto
    change haarEndpointIntegral α μ V (baseLayer α o p 0 hp0 m (E ×ˢ T) i j) =
      haarEndpointIntegral α μ V (((durationMeasure m 9).real T • Haar.pathMeasure p (m+1) E) i j)
    rw [Matrix.smul_apply]
    let L := (haarEndpointIntegral α μ V).restrictScalars ℝ
    change L (baseLayer α o p 0 hp0 m (E ×ˢ T) i j) = L ((durationMeasure m 9).real T • Haar.pathMeasure p (m+1) E i j)
    rw [_root_.map_smul]
    change (∫ g in V, (ofLp (baseLayer α o p 0 hp0 m (E ×ˢ T) i j)).snd g ∂μ) =
      (durationMeasure m 9).real T • ∫ g in V, (ofLp (Haar.pathMeasure p (m+1) E i j)).snd g ∂μ
    rw [pathMeasure_endpoint α p (m+1) hE hV]
    conv_lhs => rw [← hv,(hrep' _ (hE.prod hT) i j).2 S hS,heq]
    simp only [one_smul]
    rw [← Measure.prod_restrict, ← matrix_word_eq]
    have hswap : (∫ z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal), (ofLp (Haar.word α p (m+1) z.1 i j)).snd
      ∂(((wordMeasure (HaarLabel.measure μ) (m+1)).restrict (E ∩ taggedEndpoint (m+1) ⁻¹' S)).prod ((durationMeasure m 9).restrict T))) =
      (∫ z : (Fin m → NNReal) × (Fin (m+1) → HaarLabel G), (1:ℝ) • (ofLp (Haar.word α p (m+1) z.2 i j)).snd
        ∂(((durationMeasure m 9).restrict T).prod ((wordMeasure (HaarLabel.measure μ) (m+1)).restrict (E ∩ taggedEndpoint (m+1) ⁻¹' S)))) := by
      simpa only [one_smul,Prod.snd_swap] using MeasureTheory.integral_prod_swap (fun z : (Fin m → NNReal) × (Fin (m+1) → HaarLabel G) =>
        (ofLp (Haar.word α p (m+1) z.2 i j)).snd)
    rw [hswap]
    let f := fun (_ : Fin m → NNReal) => (1:ℝ)
    let g := fun u : Fin (m+1) → HaarLabel G => (ofLp (Haar.word α p (m+1) u i j)).snd
    change (∫ z, f z.1 • g z.2 ∂(((durationMeasure m 9).restrict T).prod
      ((wordMeasure (HaarLabel.measure μ) (m+1)).restrict (E ∩ taggedEndpoint (m+1) ⁻¹' S)))) = _
    rw [MeasureTheory.integral_prod_smul f g]
    simp only [f,g,MeasureTheory.integral_const, smul_eq_mul,mul_one,measureReal_restrict_apply_univ,S]

open Haar in
theorem pathMeasure_cast {m m' : ℕ} (h : m = m') (p : D) (E : Set (Fin m' → HaarLabel G)) :
    pathMeasure p m ((fun u i => u (Fin.cast h.symm i)) ⁻¹' E) = pathMeasure p m' E := by
  subst m'
  have he : (fun u : Fin m → HaarLabel G => fun i => u (Fin.cast rfl i)) = id := rfl
  rw [he,preimage_id]

open Haar in
theorem pathMeasure_tail (p : D) (m : ℕ) {E : Set (Fin m → HaarLabel G)} (hE : MeasurableSet E) :
    pathMeasure p (m+1) (Fin.tail ⁻¹' E) = p * pathMeasure p m E := by
  have he : Fin.tail ⁻¹' E = (fun u : Fin (m+1) → HaarLabel G => fun i => u (Fin.cast (Nat.add_comm 1 m) i)) ⁻¹'
      (joint (univ : Set (Fin 1 → HaarLabel G)) E) := by
    ext u
    change Fin.tail u ∈ E ↔ (fun i => u (Fin.cast (Nat.add_comm 1 m) (Fin.castAdd m i))) ∈ univ ∧
      (fun j => u (Fin.cast (Nat.add_comm 1 m) (Fin.natAdd 1 j))) ∈ E
    simp only [mem_univ,true_and]
    have hh : (fun j : Fin m => u (Fin.cast (Nat.add_comm 1 m) (Fin.natAdd 1 j))) = Fin.tail u := by
      funext j
      congr 1
      apply Fin.ext
      simp [Fin.natAdd,Nat.add_comm]
    rw [hh]
  rw [he,pathMeasure_cast α (Nat.add_comm m 1) p, pathMeasure_joint p 1 m MeasurableSet.univ hE,
    pathMeasure_one_univ α]

abbrev tailDomain (m : ℕ) := (Fin m → HaarLabel G) × (Fin m → NNReal)

def tailRead (m : ℕ) (z : WordLayerDomain G m) : tailDomain (G := G) m := (Fin.tail z.1,z.2)

omit [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
theorem measurable_tailRead (m : ℕ) : Measurable (tailRead (G := G) m) :=
  ((measurable_pi_iff.mpr fun (i : Fin m) => (measurable_pi_apply i.succ).comp measurable_fst :
    Measurable fun z : WordLayerDomain G m => Fin.tail z.1)).prodMk measurable_snd

def leftMultiplier (p : D) : D →L[ℝ] D := ContinuousLinearMap.mul ℝ D p

omit [IsIsometricSMul G X] in
omit [BorelSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem unweighted_tail_image (p : D) (hp : p*p = p)
    (hp0 : Integrable (fun g => Real.exp ((0:ℝ)*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ) :
    let Q := (baseLayer α o p 0 hp0 m).map (tailRead (G := G) m)
    Q.mapRange (leftMultiplier α p : D →+ D) (leftMultiplier α p).continuous = Q := by
  let Q := (baseLayer α o p 0 hp0 m).map (tailRead (G := G) m)
  have hrect (E : Set (Fin m → HaarLabel G)) (T : Set (Fin m → NNReal))
      (hE : MeasurableSet E) (hT : MeasurableSet T) : p*Q (E ×ˢ T) = Q (E ×ˢ T) := by
    have he : tailRead (G := G) m ⁻¹' (E ×ˢ T) = (Fin.tail ⁻¹' E) ×ˢ T := rfl
    have hm : Measurable (Fin.tail : (Fin (m+1) → HaarLabel G) → Fin m → HaarLabel G) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
    rw [show Q (E ×ˢ T) = (baseLayer α o p 0 hp0 m) ((Fin.tail ⁻¹' E) ×ˢ T) by
      change ((baseLayer α o p 0 hp0 m).map (tailRead (G := G) m)) (E ×ˢ T) = _
      rw [map_apply _ (measurable_tailRead m) (hE.prod hT),he],
      baseLayer_zero_rectangle α p hp0 m (hm hE) hT, pathMeasure_tail α p m hE, mul_smul_comm, ← mul_assoc, hp]
  change Q.mapRange (leftMultiplier α p : D →+ D) (leftMultiplier α p).continuous = Q
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · change p*Q univ = Q univ
    rw [← univ_prod_univ]
    exact hrect univ univ MeasurableSet.univ MeasurableSet.univ
  · rintro _ ⟨E,hE,T,hT,rfl⟩
    change p*Q (E ×ˢ T) = Q (E ×ˢ T)
    exact hrect E T hE hT

omit [IsIsometricSMul G X] in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem baseLayer_integral_change (p : D) {b : ℝ}
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (h0 : Integrable (fun g => Real.exp ((0:ℝ)*displacement o g)*‖densityMatrix α p g‖) μ)
    (m : ℕ) {f g : WordLayerDomain G m → ℝ} (hf : Measurable f) (hg : Measurable g)
    {K L : ℝ} (hK : ∀ z, |f z| ≤ K) (hL : ∀ z, |g z| ≤ L)
    (he : ∀ z, f z*Real.exp (b*totalLength (displacement o) (m+1) z.1) = g z) :
    (∫ᵛ z, f z ∂[lsmul ℝ ℝ; baseLayer α o p b hb m]) =
      ∫ᵛ z, g z ∂[lsmul ℝ ℝ; baseLayer α o p 0 h0 m] := by
  let Λ := baseLayer α o p b hb m
  let Λ₀ := baseLayer α o p 0 h0 m
  have : IsFiniteMeasure Λ.variation := isFiniteMeasure_baseLayer α o p b hb m
  have : IsFiniteMeasure Λ₀.variation := isFiniteMeasure_baseLayer α o p 0 h0 m
  let P := (Λ.withDensity f (lsmul ℝ ℝ)).map (fun _ => ())
  let Q := (Λ₀.withDensity g (lsmul ℝ ℝ)).map (fun _ => ())
  have hP := represents_layer α o p b hb m hf hK (read := fun _ => ()) measurable_const
  have hQ := represents_layer α o p 0 h0 m hg hL (read := fun _ => ()) measurable_const
  have hpeq : P = Q := by
    apply representsMatrixLayer_eq_of_ae α measurable_const measurable_const hP hQ
    · exact ae_of_all _ fun z => ⟨by simp only [zero_mul,Real.exp_zero,mul_one,he],fun _ => rfl⟩
    · exact ae_of_all _ fun t => ⟨by simp only [zero_mul,Real.exp_zero,mul_one,he],fun _ => rfl⟩
  have h₁ : P univ = ∫ᵛ z, f z ∂[lsmul ℝ ℝ; Λ] := by
    unfold P
    rw [map_apply _ measurable_const MeasurableSet.univ, preimage_univ,
      VectorMeasure.withDensity_apply (Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable K
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK z)),VectorMeasure.setIntegral_univ]
  have h₂ : Q univ = ∫ᵛ z, g z ∂[lsmul ℝ ℝ; Λ₀] := by
    unfold Q
    rw [map_apply _ measurable_const MeasurableSet.univ, preimage_univ,
      VectorMeasure.withDensity_apply (Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable L
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hL z)),VectorMeasure.setIntegral_univ]
  rw [← h₁,← h₂,hpeq]

omit [IsIsometricSMul G X] in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem scalar_integral_tail_image (p : D) (hp : p*p = p)
    (h0 : Integrable (fun g => Real.exp ((0:ℝ)*displacement o g)*‖densityMatrix α p g‖) μ)
    (m : ℕ) {f : tailDomain (G := G) m → ℝ} (hf : StronglyMeasurable f) {K : ℝ} (hK : 0 ≤ K) (hbf : ∀ z, ‖f z‖ ≤ K) :
    let Λ₀ := baseLayer α o p 0 h0 m
    p*(∫ᵛ z, f (tailRead m z) ∂[lsmul ℝ ℝ; Λ₀]) = ∫ᵛ z, f (tailRead m z) ∂[lsmul ℝ ℝ; Λ₀] := by
  let Λ₀ := baseLayer α o p 0 h0 m
  let Q := Λ₀.map (tailRead (G := G) m)
  have : IsFiniteMeasure Λ₀.variation := isFiniteMeasure_baseLayer α o p 0 h0 m
  have : IsFiniteMeasure Q.variation := isFiniteMeasure_of_le _ variation_map_le
  have hmap : (∫ᵛ z, f z ∂[lsmul ℝ ℝ; Q]) = ∫ᵛ z, f (tailRead m z) ∂[lsmul ℝ ℝ; Λ₀] :=
    VectorMeasure.integral_map (measurable_tailRead m) hf.aestronglyMeasurable
      (Integrable.of_bound (hf.comp_measurable (measurable_tailRead m)).aestronglyMeasurable K (ae_of_all _ fun z => hbf _))
  have he := integral_mapRange_scalar (leftMultiplier α p) Q hf hK hbf
  have hfix : Q.mapRange (leftMultiplier α p : D →+ D) (leftMultiplier α p).continuous = Q :=
    unweighted_tail_image α p hp h0 m
  have hfixInt := congrArg (fun Q' : VectorMeasure (tailDomain (G := G) m) D => ∫ᵛ z, f z ∂[lsmul ℝ ℝ; Q']) hfix
  change p*(∫ᵛ z, f (tailRead m z) ∂[lsmul ℝ ℝ; Λ₀]) = ∫ᵛ z, f (tailRead m z) ∂[lsmul ℝ ℝ; Λ₀]
  rw [← hmap]
  exact he.symm.trans hfixInt

omit [IsIsometricSMul G X] in
theorem flat_layer_image (p : D) (hp : p*p = p) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) {C : Conn G} (hC : Flat C) (hCc : C.RespectsCosetLabels o)
    (n ζ κ : ℝ) (m : ℕ) (J : WordMark m) {K : ℝ}
    (hK : ∀ z : WordLayerDomain G m, |rowCoefficient σ C .even n ζ κ b m J (initialRow o,z)| ≤ K)
    {E : Set (RowIndex o)} (hE : MeasurableSet E) :
    let Q := layer (baseLayer α o p b hb m) (rowCoefficient σ C .even n ζ κ b m J)
      (fun z => readRow o m J.val z.2) (initialRow o)
    p*Q E = Q E := by
  let k := rowCoefficient (o := o) σ C .even n ζ κ b m J
  let y := initialRow o
  let read := readRow (G := G) o m J.val
  let Λ := baseLayer α o p b hb m
  let f := (read ⁻¹' E).indicator (fun z : WordLayerDomain G m => k (y,z))
  let w := fun z : WordLayerDomain G m => Real.exp (b*totalLength (displacement o) (m+1) z.1)
  have hkm : Measurable k := measurable_rowCoefficient σ C hCc .even n ζ κ b J
  have hread := measurable_readRow (G := G) o m J.val
  have hf : Measurable f := (hkm.comp measurable_prodMk_left).indicator (hread hE)
  have hw : Measurable w := Real.measurable_exp.comp ((measurable_lengthOf o m).const_mul b)
  have hw0 (z) : 0 < w z := Real.exp_pos _
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ((fun _ => HaarLabel.star),fun _ => 0))
  have hfb (z) : |f z| ≤ K := by
    change |(read ⁻¹' E).indicator (fun z => k (y,z)) z| ≤ K
    by_cases hz : read z ∈ E
    · rw [indicator_of_mem (show z ∈ read ⁻¹' E from hz)]
      exact hK z
    · rw [indicator_of_notMem (show z ∉ read ⁻¹' E from hz),abs_zero]
      exact hK0
  have h0 : Integrable (fun g => Real.exp ((0:ℝ)*displacement o g)*‖densityMatrix α p g‖) μ := by
    simp only [zero_mul,Real.exp_zero,one_mul]
    refine hb.mono' (stronglyMeasurable_matrix (fun i j => Lp.stronglyMeasurable (ofLp (p i j)).snd)).norm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖densityMatrix α p g‖ = 1*‖densityMatrix α p g‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hb0 dist_nonneg)) (norm_nonneg _)
  let g : tailDomain (G := G) m → ℝ := fun z => f (Fin.cons HaarLabel.star z.1,z.2) * w (Fin.cons HaarLabel.star z.1,z.2)
  have hgm : Measurable g := (hf.mul hw).comp ((Haar.measurable_cons_right (x := (HaarLabel.star : HaarLabel G))).comp measurable_fst |>.prodMk measurable_snd)
  have he (z : WordLayerDomain G m) : g (tailRead m z) = f z * w z := by
    obtain ⟨a,u,hu⟩ := Haar.exists_cons z.1
    rcases z with ⟨v,t⟩
    dsimp only at hu
    subst v
    have hR := readRow_cons o HaarLabel.star a u J t
    have hW := markedCoefficient_flat_initial_cons o σ hC n ζ κ b m J HaarLabel.star a u t
    simp only [g,tailRead,Fin.tail_cons,f]
    by_cases hz : read (Fin.cons a u,t) ∈ E
    · have hz' : read (Fin.cons HaarLabel.star u,t) ∈ E := by simpa [read,hR] using hz
      rw [indicator_of_mem (show (Fin.cons a u,t) ∈ read ⁻¹' E from hz),
        indicator_of_mem (show (Fin.cons HaarLabel.star u,t) ∈ read ⁻¹' E from hz')]
      exact hW
    · have hz' : read (Fin.cons HaarLabel.star u,t) ∉ E := by simpa [read,hR] using hz
      rw [indicator_of_notMem (show (Fin.cons a u,t) ∉ read ⁻¹' E from hz),
        indicator_of_notMem (show (Fin.cons HaarLabel.star u,t) ∉ read ⁻¹' E from hz'),zero_mul,zero_mul]
  let gN (N : ℕ) (z : tailDomain (G := G) m) : ℝ := if |g z| ≤ N then g z else 0
  have hgN (N : ℕ) : Measurable (gN N) := Measurable.ite (measurableSet_le hgm.abs measurable_const) hgm measurable_const
  have hgNb (N : ℕ) (z : tailDomain (G := G) m) : |gN N z| ≤ N := by
    unfold gN
    split_ifs with h
    · exact h
    · simp
  let fN (N : ℕ) (z : WordLayerDomain G m) := gN N (tailRead m z) / w z
  have hfN (N : ℕ) : Measurable (fN N) := ((hgN N).comp (measurable_tailRead m)).div hw
  have hEqN (N : ℕ) (z) : fN N z*w z = gN N (tailRead m z) := div_mul_cancel₀ _ (hw0 z).ne'
  have hfn (N : ℕ) (z) : fN N z = if |g (tailRead m z)| ≤ N then f z else 0 := by
    unfold fN gN
    split_ifs with hz
    · rw [he]
      field_simp [(hw0 z).ne']
    · rw [zero_div]
  have hfnB (N : ℕ) (z) : |fN N z| ≤ K := by
    rw [hfn]
    split_ifs
    · exact hfb _
    · simpa using hK0
  have hI : ∀ N, p*(∫ᵛ z, fN N z ∂[lsmul ℝ ℝ; Λ]) = ∫ᵛ z, fN N z ∂[lsmul ℝ ℝ; Λ] := by
    intro N
    have ht := baseLayer_integral_change α p hb h0 m (hfN N) ((hgN N).comp (measurable_tailRead m))
      (hfnB N) (fun z => hgNb N _) (hEqN N)
    rw [ht]
    apply scalar_integral_tail_image α p hp h0 m (hgN N).stronglyMeasurable (Nat.cast_nonneg N)
    intro z
    rw [Real.norm_eq_abs]
    exact hgNb N z
  have : IsFiniteMeasure Λ.variation := isFiniteMeasure_baseLayer α o p b hb m
  have hl : Tendsto (fun N => ∫ᵛ z, fN N z ∂[lsmul ℝ ℝ; Λ]) atTop (𝓝 (∫ᵛ z, f z ∂[lsmul ℝ ℝ; Λ])) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun N => (hfN N).aestronglyMeasurable) (integrable_const K)
      (fun N => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfnB N z) (ae_of_all _ fun z => ?_)
    refine tendsto_congr' ?_ |>.mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop ⌈|g (tailRead m z)|⌉₊] with N hN
    rw [hfn,ite_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hN))]
  have hlim := tendsto_nhds_unique ((tendsto_const_nhds.mul hl) : Tendsto (fun N => p*∫ᵛ z, fN N z ∂[lsmul ℝ ℝ; Λ]) atTop _)
    (by simpa only [hI] using hl)
  change p*layer Λ k (fun z => read z.2) y E = layer Λ k (fun z => read z.2) y E
  have hkI : Λ.Integrable (fun z => k (y,z)) := Integrable.of_bound (hkm.comp measurable_prodMk_left).aestronglyMeasurable K
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK z)
  have hread' : Measurable (fun z : RowIndex o × WordLayerDomain G m => read z.2) := hread.comp measurable_snd
  rw [layer_apply hread' hkI hE]
  exact hlim

omit [IsIsometricSMul G X] in
theorem flat_rows_image (p : D) (hp : p*p = p) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) {C : Conn G} (hC : Flat C) (hCc : C.RespectsCosetLabels o)
    (n ζ κ : ℝ) {N : ℝ≥0} (hA : Admissible o (baseLayer α o p b hb) (rowCoefficient σ C .even n ζ κ b) N)
    (K : ℕ → ℝ) (hK : ∀ m J (y : RowIndex o) z, |rowCoefficient σ C .even n ζ κ b m J (y,z)| ≤ K m)
    (E : Set (RowIndex o)) : p*hA.rows.rows (initialRow o) E = hA.rows.rows (initialRow o) E := by
  by_cases hE : MeasurableSet E
  · let y := initialRow o
    let Λ := baseLayer α o p b hb
    let k := rowCoefficient (o := o) σ C .even n ζ κ b
    have hs : Summable (fun m => termRow o Λ k m y E) :=
      (hA.summable y).of_norm_bounded fun m => norm_apply_le_of_variation
        (termMass_nonneg o Λ k m y) (hA.variation_termRow_le m y) E
    have hs' : Summable fun m => ∑ J : WordMark m, layer (Λ m) (k m J) (fun z => readRow o m J.val z.2) y E := by
      simpa only [termRow,FunLike.coe_sum,Finset.sum_apply] using hs
    rw [hA.rows_apply]
    change p*(∑' m, ∑ J : WordMark m, layer (Λ m) (k m J) (fun z => readRow o m J.val z.2) y E) = _
    rw [← hs'.tsum_mul_left p]
    apply tsum_congr
    intro m
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => flat_layer_image α p hp hb0 hb σ hC hCc n ζ κ m J (hK m J y) hE
  · rw [VectorMeasure.not_measurable _ hE,mul_zero]

end Bost.Index
