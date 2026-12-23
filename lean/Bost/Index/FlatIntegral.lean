module

public import Bost.Index.FlatRows
public import Bost.Index.HaarIncrements
public import Bost.LocallyCompact.VectorKernelScalarDensity
public import Bost.LocallyCompact.VectorKernelSeriesIntegral

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open ContinuousLinearMap (lsmul)
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling Bost.Bounds Bost.Analytic Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] {o : X}

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
omit [T2Space G] in
theorem readRow_empty_marks (m : ℕ) (z : WordLayerDomain G m) : (readRow o m ∅ z).val.2 = ∅ := by
  have he := congrArg Prod.snd (readRow_val o m ∅ z)
  rw [he]
  unfold readWindow
  split_ifs
  · simp [markedNormalizedWindow, windowMarks]
  · rfl

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
omit [T2Space G] in
theorem flat_initial_weighted_coefficient (σ : X → G) {C : Conn G} (hC : Flat C) (n ζ κ b : ℝ)
    (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) :
    flatWeight κ (readRow o m J.val z) * rowCoefficient σ C .even n ζ κ b m J (initialRow o,z) =
      if J.val = ∅ then
        Real.exp (-b*totalLength (displacement o) (m+1) z.1) *
          (if m = 1 then -deriv cut (∑ j, (z.2 j:ℝ)) else 0)
      else 0 := by
  classical
  by_cases hJ : J.val = ∅
  · rw [ite_eq_left hJ]
    have hr : (readRow o m J.val z).val.2 = ∅ := hJ ▸ readRow_empty_marks (o := o) m z
    have hcard : (readRow o m J.val z).val.2.card = J.val.card := by
      rw [hr,hJ]
      simp
    by_cases hLong : z ∈ LongSet m
    · unfold rowCoefficient flatWeight
      dsimp only
      rw [ite_eq_left hr, ite_eq_left ⟨hLong,hcard⟩, initialRow_marks, initialRow_variation,
        hJ, residualWordCoefficient_even_flat_empty hC]
      simp only [Finset.card_empty,pow_zero,div_one,sub_zero]
      rw [one_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · unfold rowCoefficient
      dsimp only
      rw [ite_eq_right (fun h => hLong h.1),mul_zero]
      by_cases hm : m = 1
      · subst m
        have h1 : ¬1 ≤ (z.2 0:ℝ) := by
          intro h
          apply hLong
          simp only [LongSet,mem_ofPred_eq,Fin.sum_univ_one]
          exact ⟨h,fun j => Subsingleton.elim (0:Fin 1) j ▸ (by linarith : (0:ℝ) < z.2 0)⟩
        simp only [Fin.sum_univ_one,ite_true]
        rw [cut_deriv_zero (Or.inl (by linarith)),neg_zero,mul_zero]
      · simp [hm]
  · rw [ite_eq_right hJ]
    by_cases h : z ∈ LongSet m ∧ (readRow o m J.val z).val.2.card = J.val.card
    · have hne : (readRow o m J.val z).val.2 ≠ ∅ := by
        intro he
        have hz := h.2
        rw [he,Finset.card_empty] at hz
        exact hJ (Finset.card_eq_zero.mp hz.symm)
      simp [flatWeight,hne]
    · unfold rowCoefficient
      dsimp only
      rw [ite_eq_right h,mul_zero]

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [MetricSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] in
theorem integral_scalar_layer {m : ℕ} (Λ : VectorMeasure (WordLayerDomain G m) D) [IsFiniteMeasure Λ.variation]
    (k : RowIndex o × WordLayerDomain G m → ℝ) (hk : Measurable k) {K : ℝ} (hK : ∀ z, ‖k z‖ ≤ K)
    (read : WordLayerDomain G m → RowIndex o) (hr : Measurable read) (y : RowIndex o)
    {w : RowIndex o → ℝ} (hw : StronglyMeasurable w) (hb : ∀ y, ‖w y‖ ≤ 1) :
    (∫ᵛ z, w z • (1:D) ∂[rowMul; layer Λ k (fun p => read p.2) y]) =
      ∫ᵛ z, w (read z) * k (y,z) ∂[lsmul ℝ ℝ; Λ] := by
  have hk' : StronglyMeasurable (fun z => k (y,z)) := (hk.comp measurable_prodMk_left).stronglyMeasurable
  have hki : Λ.Integrable (fun z => k (y,z)) := Integrable.of_bound hk'.aestronglyMeasurable K (ae_of_all _ fun z => hK _)
  let ν := Λ.withDensity (fun z => k (y,z)) (lsmul ℝ ℝ)
  let : IsFiniteMeasure ν.variation := isFiniteMeasure_variation_scalarDensity Λ hki (fun z => hK _)
  have : IsFiniteMeasure (ν.map read).variation := isFiniteMeasure_of_le _ variation_map_le
  change (∫ᵛ z, w z • (1:D) ∂[rowMul; ν.map read]) = _
  rw [integral_smul_column (D := D) (V := D) rowMul (ν.map read) w
    (Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ hb)) (1:D)]
  change (∫ᵛ z, w z ∂[lsmul ℝ ℝ; ν.map read]) * 1 = _
  rw [mul_one, VectorMeasure.integral_map hr hw.aestronglyMeasurable
    (Integrable.of_bound (hw.comp_measurable hr).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _))]
  exact integral_scalarDensity Λ hk' (fun z => hK _) (hw.comp_measurable hr) zero_le_one (fun z => hb _)

section Haar

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {d : ℕ}

local notation "B" => BanachUnitization ℂ (HaarCrossedProduct α μ)
local notation "M" => Matrix (Fin d) (Fin d) B
local notation "A₁" => BanachUnitization ℂ A
local instance flatIntegralRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ _

open Haar in
theorem pathMeasure_one_univ (p : M) : pathMeasure p 1 univ = p := by
  ext i j
  apply eq_of_tagCLM α μ
  intro S hS
  rw [represents_pathMeasure p 1 MeasurableSet.univ i j S hS, indicator_univ]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => HaarLabel G)
  have hm : MeasurePreserving e (wordMeasure (HaarLabel.measure μ) 1) (HaarLabel.measure μ) :=
    measurePreserving_piUnique _
  have he : taggedEndpoint 1 = e := by
    funext u
    simp [taggedEndpoint, endpoint, e]
  have hw (u : Fin 1 → HaarLabel G) : word α p 1 u i j = taggedCoefficient α (p i j) (e u) := by
    simp [word,wordCoeff,coefficient,tagMatrix,e]
  simp_rw [he,hw]
  rw [hm.setIntegral_preimage_emb e.measurableEmbedding, setIntegral_taggedCoefficient α μ hS]

open Haar in
theorem pathMeasure_two_univ (p : M) (hp : p*p = p) : pathMeasure p 2 univ = p := by
  have h := pathMeasure_merge p hp 0 0 (E := univ) MeasurableSet.univ
  rw [preimage_univ,pathMeasure_one_univ α] at h
  exact h

omit [T2Space G] in
theorem matrix_word_eq (p : M) (m : ℕ) : Haar.word α p m = wordCoeff (matrixAction α) (taggedMatrix α p) m := by
  have he : Haar.wordAction (κ := Fin d) α = matrixAction α := by
    rfl
  rw [Haar.word, he]
  rfl

omit [IsIsometricSMul G X] in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem integral_flat_baseLayer (p : M) (hp : p*p = p) {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) :
    (∫ᵛ z : WordLayerDomain G 1,
      Real.exp (-b*totalLength (displacement o) 2 z.1) * (-deriv cut (z.2 0:ℝ))
      ∂[lsmul ℝ ℝ; baseLayer α o p b hm 1]) = p := by
  let k : WordLayerDomain G 1 → ℝ := fun z => Real.exp (-b*totalLength (displacement o) 2 z.1) * (-deriv cut (z.2 0:ℝ))
  have hkm : Measurable k := (Real.measurable_exp.comp ((measurable_lengthOf o 1).const_mul (-b))).mul
    (((cut_smooth.continuous_deriv (by simp)).measurable.comp
      (NNReal.continuous_coe.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))).neg)
  obtain ⟨K,hK₀,hKd⟩ := Bost.An.Scalar.cut_bound
  have hK (z : WordLayerDomain G 1) : |k z| ≤ K := by
    have hn : 0 ≤ totalLength (displacement o) 2 z.1 := Finset.sum_nonneg fun _ _ => displacement_nonneg _ _
    rw [show k z = Real.exp (-b*totalLength (displacement o) 2 z.1) * (-deriv cut (z.2 0:ℝ)) from rfl,
      abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_neg]
    have he : Real.exp (-b*totalLength (displacement o) 2 z.1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
    calc _ ≤ 1*|deriv cut (z.2 0:ℝ)| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _ ≤ K := by linarith [hKd (z.2 0:ℝ), abs_nonneg (deriv cut (z.2 0:ℝ))]
  let Λ := baseLayer α o p b hm 1
  have : IsFiniteMeasure Λ.variation := isFiniteMeasure_baseLayer α o p b hm 1
  let Q := (Λ.withDensity k (lsmul ℝ ℝ)).map (fun _ => ())
  have hrep := represents_layer α o p b hm 1 hkm hK (read := fun _ => ()) measurable_const
  have he : Q univ = ∫ᵛ z, k z ∂[lsmul ℝ ℝ; Λ] := by
    unfold Q
    rw [map_apply _ measurable_const MeasurableSet.univ, preimage_univ,
      VectorMeasure.withDensity_apply (Integrable.of_bound hkm.stronglyMeasurable.aestronglyMeasurable K
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK z)),
      VectorMeasure.setIntegral_univ]
  change (∫ᵛ z, k z ∂[lsmul ℝ ℝ; Λ]) = p
  rw [← he]
  have hco (z : WordLayerDomain G 1) : k z*Real.exp (b*totalLength (displacement o) 2 z.1) = -deriv cut (z.2 0:ℝ) := by
    unfold k
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have hrep' : RepresentsMatrixLayer α p 1 9 (fun z => -deriv cut (z.2 0:ℝ)) (fun _ => ()) Q := by
    simpa only [hco] using hrep
  have hs : scalarMatrix α p ^ 2 = scalarMatrix α p := by
    rw [pow_two]
    ext i j
    have hh := congrArg (fun q : M => scalarQuotient ℂ (q i j)) hp
    simp only [Matrix.mul_apply, _root_.map_sum, map_mul, scalarMatrix, Matrix.of_apply] at hh ⊢
    exact hh
  ext i j
  apply unitizedHaar_ext_of_setIntegral α μ
  · rw [(hrep' univ MeasurableSet.univ i j).1,preimage_univ,MeasureTheory.setIntegral_univ,hs]
    rw [integral_smul_const, integral_flatResidual_duration, one_smul]
    rfl
  · intro V hV
    let S := HaarLabel.ofGroup '' V
    have hS : MeasurableSet S := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
    have hV' : HaarLabel.ofGroup ⁻¹' S = V := preimage_image_eq _ Sum.inr_injective
    have hstar : HaarLabel.star ∉ S := by rintro ⟨g,_,hg⟩; cases hg
    rw [← hV', (hrep' univ MeasurableSet.univ i j).2 S hS, preimage_univ, univ_inter]
    let ξ := wordMeasure (HaarLabel.measure μ) 2
    let f := fun u : Fin 2 → HaarLabel G => (ofLp (Haar.word α p 2 u i j)).snd
    let d := fun t : Fin 1 → NNReal => -deriv cut (t 0:ℝ)
    have hsprod : (fun z : WordLayerDomain G 1 => taggedEndpoint 2 z.1) ⁻¹' S =
        (taggedEndpoint 2 ⁻¹' S) ×ˢ univ := by ext; simp
    rw [hsprod, ← Measure.prod_restrict, Measure.restrict_univ]
    have he' : (fun z : WordLayerDomain G 1 =>
      (ofLp ((-deriv cut (z.2 0:ℝ) • wordCoeff (matrixAction α) (taggedMatrix α p) 2 z.1) i j)).snd) =
        fun z => d z.2 • f z.1 := by
      funext z
      rw [← matrix_word_eq]
      simp only [Matrix.smul_apply, WithLp.ofLp_smul, Unitization.toProd_smul, Prod.smul_snd, d, f]
    rw [he']
    change (∫ z : (Fin 2 → HaarLabel G) × (Fin 1 → NNReal), d z.2 • f z.1
      ∂((ξ.restrict (taggedEndpoint 2 ⁻¹' S)).prod (durationMeasure 1 9))) = _
    calc _ = (∫ z : (Fin 1 → NNReal) × (Fin 2 → HaarLabel G), d z.1 • f z.2
        ∂((durationMeasure 1 9).prod (ξ.restrict (taggedEndpoint 2 ⁻¹' S)))) :=
      MeasureTheory.integral_prod_swap (fun z : (Fin 1 → NNReal) × (Fin 2 → HaarLabel G) => d z.1 • f z.2)
      _ = _ := ?_
    rw [MeasureTheory.integral_prod_smul, show (∫ t, d t ∂durationMeasure 1 9) = 1 from integral_flatResidual_duration,one_smul]
    have hword := Haar.represents_pathMeasure p 2 MeasurableSet.univ i j S hS
    rw [pathMeasure_two_univ α p hp,indicator_univ, Haar.tagCLM_apply, indicator_of_notMem hstar, zero_add] at hword
    let L := (idealCoordinateCLM (𝕜 := ℂ) (A := A)).restrictScalars ℝ
    have heq := congrArg L hword
    rw [← L.integral_comp_comm (Haar.integrable_word_entry p 2 i j).integrableOn] at heq
    exact heq.symm

omit [IsIsometricSMul G X] in
theorem integral_flat_rows (p : M) (hp : p*p = p) {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) {C : Conn G} (hC : Flat C) (n ζ κ : ℝ) (hκ : 0 ≤ κ) {N : ℝ≥0}
    (hA : Admissible o (baseLayer α o p b hm) (rowCoefficient σ C .even n ζ κ b) N)
    (K : ℕ → ℝ) (hK : ∀ m J (y : RowIndex o) z, |rowCoefficient σ C .even n ζ κ b m J (y,z)| ≤ K m) :
    (∫ᵛ y, flatWeight κ y • (1:M) ∂[rowMul; hA.rows.rows (initialRow o)]) = p := by
  classical
  let Λ := baseLayer α o p b hm
  let k := rowCoefficient (o := o) σ C .even n ζ κ b
  let y := initialRow o
  let f := fun x : RowIndex o => flatWeight κ x • (1:M)
  have hw : StronglyMeasurable (flatWeight κ (o := o)) := (flatWeight_measurable κ).stronglyMeasurable
  have hf : StronglyMeasurable f := hw.smul_const _
  have hwb (x : RowIndex o) : ‖flatWeight κ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (flatWeight_bounds hκ x).1]
    exact (flatWeight_bounds hκ x).2
  have hfb (x : RowIndex o) : ‖f x‖ ≤ ‖(1:M)‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hwb x) (norm_nonneg _)).trans_eq (one_mul _)
  change (∫ᵛ x, f x ∂[rowMul; hA.rows.rows y]) = p
  have hseries : hA.rows.rows y = rowSeries (fun m => termRow o Λ k m y) (fun m => termMass o Λ k m y)
      (fun m => termMass_nonneg o Λ k m y) (fun m => hA.variation_termRow_le m y) (hA.summable y) := rfl
  rw [hseries, integral_rowSeries _ _ _ _ _ f hf (norm_nonneg _) hfb]
  have hterm (m : ℕ) : (∫ᵛ x, f x ∂[rowMul; termRow o Λ k m y]) = if m = 1 then p else 0 := by
    unfold termRow
    rw [VectorMeasure.integral_finsetSum_vectorMeasure]
    · by_cases h : m = 1
      · subst m
        have hJ (J : WordMark 1) : J.val = ∅ := by
          have hj : J.val ⊆ Finset.Ioo (0:ℤ) 1 := by simpa only [Nat.cast_one] using Finset.mem_powerset.mp J.property
          have he : (Finset.Ioo (0:ℤ) 1) = ∅ := by ext i; simp; omega
          rw [he] at hj
          exact Finset.subset_empty.mp hj
        have hcard : Fintype.card (WordMark 1) = 1 := by
          have he : wordMarks 1 = {∅} := by
            unfold wordMarks
            simp only [Nat.cast_one]
            rw [show Finset.Ioo (0:ℤ) 1 = ∅ by ext i; simp; omega]
            simp
          simp [WordMark,he]
        calc _ = ∑ _ : WordMark 1, p := Finset.sum_congr rfl fun J _ => by
                have := hA.finite 1
                rw [integral_scalar_layer (Λ 1) (k 1 J) (hA.measurable 1 J)
                  (fun z => by rw [Real.norm_eq_abs]; exact hK 1 J z.1 z.2)
                  (readRow o 1 J.val) (measurable_readRow o 1 J.val) y hw hwb]
                simp_rw [show (fun z : WordLayerDomain G 1 => flatWeight κ (readRow o 1 J.val z) * k 1 J (y,z)) =
                  (fun z => Real.exp (-b*totalLength (displacement o) 2 z.1)*(-deriv cut (z.2 0:ℝ))) by
                    funext z
                    simpa [k,y,hJ J] using flat_initial_weighted_coefficient σ hC n ζ κ b 1 J z]
                exact integral_flat_baseLayer α p hp hb hm
          _ = p := by rw [Finset.sum_const,Finset.card_univ,hcard,one_nsmul]
          _ = _ := by simp
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro J _
        have := hA.finite m
        rw [integral_scalar_layer (Λ m) (k m J) (hA.measurable m J)
          (fun z => by rw [Real.norm_eq_abs]; exact hK m J z.1 z.2)
          (readRow o m J.val) (measurable_readRow o m J.val) y hw hwb]
        have hz : (fun z : WordLayerDomain G m => flatWeight κ (readRow o m J.val z) * k m J (y,z)) = fun _ => 0 := by
          funext z
          simpa [k,y,h] using flat_initial_weighted_coefficient σ hC n ζ κ b m J z
        rw [hz,VectorMeasure.integral_zero]
    · intro J _
      have := hA.finite m
      have h := variation_layer_le (measurable_readRow o m J.val |>.comp measurable_snd) (k := k m J) (Λ := Λ m) y
      have : IsFiniteMeasure (layer (Λ m) (k m J) (fun p => readRow o m J.val p.2) y).variation :=
        ⟨h.trans_lt (hA.lintegral m J y).lt_top⟩
      exact Integrable.of_bound hf.aestronglyMeasurable ‖(1:M)‖ (ae_of_all _ hfb)
  simp_rw [hterm]
  rw [tsum_ite_eq]

end Haar

end Bost.Index
