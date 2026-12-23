module

public import Bost.LocallyCompact.HaarWordCoordinates
public import Bost.LocallyCompact.HaarFrameProjection
public import Bost.LocallyCompact.HaarTimedSeam
public import Bost.LocallyCompact.HaarExteriorSplice

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.HaarWords


variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def wordOperator (β : IsometricAction 𝕜 G A) [β.StronglyContinuous]
    (Q : CovariantRepresentation (unitizationAction β) V)
    (p : BanachUnitization 𝕜 (HaarCrossedProduct β μ)) (n : ℕ) (u : Fin n → HaarLabel G) : V →L[𝕜] V :=
  Q.homogeneous (groupEndpoint n u) (wordCoeff (unitizationAction β) (taggedCoefficient β (μ := μ) p) n u)

variable (p : B)

theorem integrable_taggedWordCoefficient (n : ℕ) :
    Integrable (wordCoeff (unitizationAction α) (taggedCoefficient α p) n)
      (wordMeasure (HaarLabel.measure μ) n) := by
  simpa only [zero_mul,Real.exp_zero,one_smul] using
    (integrable_weighted_word (unitizationAction α) (taggedCoefficient α p) (HaarLabel.measure μ)
      (stronglyMeasurable_taggedCoefficient α p) (fun _ : G => 0) measurable_const (0:ℝ)
      (by simpa only [zero_mul,Real.exp_zero,one_mul] using (integrable_taggedCoefficient α p).norm) n)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [CompleteSpace V] [α.StronglyContinuous] in
private theorem continuous_homogeneous_apply :
    Continuous (fun z : G × A₁ × V => P.homogeneous z.1 z.2.1 z.2.2) :=
  ((taggedRepresentationLinear α P).continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
    (P.continuous_group.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem stronglyMeasurable_wordOperator_apply {T : Type*} [MeasurableSpace T]
    {n : ℕ} {u : T → Fin n → HaarLabel G} (hu : Measurable u) {F : T → V}
    (hf : StronglyMeasurable F) : StronglyMeasurable fun t => wordOperator α P p n (u t) (F t) := by
  have hg : StronglyMeasurable fun t => groupEndpoint n (u t) :=
    ((continuous_groupEndpoint n).measurable.comp hu).stronglyMeasurable
  have hw := (stronglyMeasurable_wordCoeff (unitizationAction α) (taggedCoefficient α p)
    (stronglyMeasurable_taggedCoefficient α p) n).comp_measurable hu
  exact (continuous_homogeneous_apply α P).comp_stronglyMeasurable (hg.prodMk (hw.prodMk hf))

theorem norm_wordOperator_le (n : ℕ) (u : Fin n → HaarLabel G) (x : V) :
    ‖wordOperator α P p n u x‖ ≤ ‖wordCoeff (unitizationAction α) (taggedCoefficient α p) n u‖*‖x‖ :=
  ((wordOperator α P p n u).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (P.homogeneous_bound _ _) (norm_nonneg _))

theorem integrable_wordOperator_apply {T : Type*} [MeasurableSpace T] (τ : Measure T) [IsFiniteMeasure τ]
    (n : ℕ) (F : (Fin n → HaarLabel G) × T → V) (hF : StronglyMeasurable F)
    {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) :
    Integrable (fun z => wordOperator α P p n z.1 (F z)) ((wordMeasure (HaarLabel.measure μ) n).prod τ) := by
  have h := (integrable_taggedWordCoefficient α p n).norm.mul_prod (integrable_const M (μ := τ))
  exact h.mono' (stronglyMeasurable_wordOperator_apply α P p measurable_fst hF).aestronglyMeasurable
    (ae_of_all _ fun z => (norm_wordOperator_le α P p n z.1 (F z)).trans
      (mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)))

theorem integrable_wordOperator_apply_of_exponentialGrowth {T : Type*} [MeasurableSpace T]
    (τ : Measure T) [IsFiniteMeasure τ] (n : ℕ) (F : (Fin n → HaarLabel G) × T → V)
    (hF : StronglyMeasurable F) {ell : G → ℝ} (hell : Measurable ell) {a M : ℝ}
    (hp : Integrable (fun x => Real.exp (a*ell (HaarLabel.groupValue x))*‖taggedCoefficient α p x‖)
      (HaarLabel.measure μ))
    (hM : ∀ z, ‖F z‖ ≤ M * Real.exp (a*totalLength ell n z.1)) :
    Integrable (fun z => wordOperator α P p n z.1 (F z)) ((wordMeasure (HaarLabel.measure μ) n).prod τ) := by
  let Q := wordCoeff (unitizationAction α) (taggedCoefficient α p) n
  let W (z : Fin n → HaarLabel G) := Real.exp (a*totalLength ell n z) • Q z
  have hw : Integrable W (wordMeasure (HaarLabel.measure μ) n) :=
    integrable_weighted_word (unitizationAction α) (taggedCoefficient α p) (HaarLabel.measure μ)
      (stronglyMeasurable_taggedCoefficient α p) ell hell a hp n
  refine (hw.norm.mul_prod (integrable_const M (μ := τ))).mono'
    (stronglyMeasurable_wordOperator_apply α P p measurable_fst hF).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => (norm_wordOperator_le α P p n z.1 (F z)).trans ?_
  calc
    ‖Q z.1‖*‖F z‖ ≤ ‖Q z.1‖*(M*Real.exp (a*totalLength ell n z.1)) :=
      mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)
    _ = ‖W z.1‖*M := by
      rw [show ‖W z.1‖ = Real.exp (a*totalLength ell n z.1)*‖Q z.1‖ from by
        rw [W,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]]
      ring

theorem wordOperator_comp_apply (m n : ℕ) (u : Fin m → HaarLabel G) (v : Fin n → HaarLabel G) (x : V) :
    wordOperator α P p m u (wordOperator α P p n v x) =
      P.homogeneous (HaarLabel.groupValue (endpoint (List.ofFn u ++ List.ofFn v)))
        (coefficient (unitizationAction α) (taggedCoefficient α p) (List.ofFn u ++ List.ofFn v)) x := by
  rw [endpoint_append,HaarLabel.groupValue_mul,coefficient_append]
  exact congrArg (fun L : V →L[𝕜] V => L x) (P.homogeneous_mul _ _ _ _)

theorem wordOperator_wordAppend_apply (m n : ℕ) (u : Fin m → HaarLabel G) (v : Fin n → HaarLabel G) (x : V) :
    wordOperator α P p m u (wordOperator α P p n v x) = wordOperator α P p (m+n) (wordAppend m n (u,v)) x := by
  rw [wordOperator_comp_apply,wordOperator,groupEndpoint,wordCoeff,wordAppend_eq_append,List.ofFn_fin_append]

theorem wordOperator_cons_apply (n : ℕ) (a : HaarLabel G) (u : Fin n → HaarLabel G) (v : V) :
    wordOperator α P p (n+1) (Fin.cons a u) v =
      P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) (wordOperator α P p n u v) := by
  have h := congrArg (fun F : V →L[𝕜] V => F v)
    (P.homogeneous_mul (HaarLabel.groupValue a) (groupEndpoint n u)
      (taggedCoefficient α p a) (wordCoeff (unitizationAction α) (taggedCoefficient α p) n u))
  simpa only [wordOperator,groupEndpoint,wordCoeff,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
    endpoint,HaarLabel.groupValue_mul,coefficient] using h.symm

theorem wordOperator_snoc_apply (m : ℕ) (u : Fin m → HaarLabel G) (a : HaarLabel G) (v : V) :
    wordOperator α P p m u (P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) v) =
      wordOperator α P p (m+1) (Fin.snoc u a) v := by
  let q : Fin 1 → HaarLabel G := fun _ => a
  have h : wordAppend m 1 (u,q) = Fin.snoc u a := by
    rw [wordAppend_eq_append]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have e : Fin.last m = (0:Fin 1).natAdd m := Fin.ext (by simp)
      rw [e,Fin.append_right,← e,Fin.snoc_last]
    · exact (Fin.append_left u q j).trans (Fin.snoc_castSucc _ _ _).symm
  have hlast : wordOperator α P p 1 q v = P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) v := by
    simp [wordOperator,groupEndpoint,wordCoeff,List.ofFn_succ,List.ofFn_zero,q,endpoint,
      HaarLabel.groupValue_mul,coefficient]
  rw [← hlast,wordOperator_wordAppend_apply,h]

theorem integral_wordOperator_comp {T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
    (τ : Measure T) (σ : Measure U) [IsFiniteMeasure τ] [IsFiniteMeasure σ]
    (m n : ℕ) (F : ((Fin m → HaarLabel G) × T) × ((Fin n → HaarLabel G) × U) → V)
    (hF : StronglyMeasurable F) {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) :
    let ξ := (wordMeasure (HaarLabel.measure μ) m).prod τ
    let ν := (wordMeasure (HaarLabel.measure μ) n).prod σ
    (∫ u, wordOperator α P p m u.1 (∫ v, wordOperator α P p n v.1 (F (u,v)) ∂ν) ∂ξ) =
      ∫ z, P.homogeneous (HaarLabel.groupValue (endpoint (List.ofFn z.1.1 ++ List.ofFn z.2.1)))
        (coefficient (unitizationAction α) (taggedCoefficient α p) (List.ofFn z.1.1 ++ List.ofFn z.2.1)) (F z)
        ∂ξ.prod ν := by
  dsimp only
  let ξ := (wordMeasure (HaarLabel.measure μ) m).prod τ
  let ν := (wordMeasure (HaarLabel.measure μ) n).prod σ
  let W (d : ℕ) := wordCoeff (unitizationAction α) (taggedCoefficient α p) d
  let f := fun z => wordOperator α P p n z.2.1 (F z)
  let h := fun z => wordOperator α P p m z.1.1 (f z)
  have hf : StronglyMeasurable f :=
    stronglyMeasurable_wordOperator_apply α P p (measurable_fst.comp measurable_snd) hF
  have hh : StronglyMeasurable h :=
    stronglyMeasurable_wordOperator_apply α P p (measurable_fst.comp measurable_fst) hf
  have hm : Integrable (fun u : (Fin m → HaarLabel G) × T => ‖W m u.1‖) ξ := by
    simpa only [mul_one] using (integrable_taggedWordCoefficient α p m).norm.mul_prod
      (integrable_const (1:ℝ) (μ := τ))
  have hn : Integrable (fun v : (Fin n → HaarLabel G) × U => ‖W n v.1‖) ν := by
    simpa only [mul_one] using (integrable_taggedWordCoefficient α p n).norm.mul_prod
      (integrable_const (1:ℝ) (μ := σ))
  have hf₁ (u : (Fin m → HaarLabel G) × T) : Integrable (fun v => f (u,v)) ν :=
    (hn.mul_const M).mono' (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v => (norm_wordOperator_le α P p n v.1 (F (u,v))).trans
        (mul_le_mul_of_nonneg_left (hM (u,v)) (norm_nonneg _)))
  have hi : Integrable h (ξ.prod ν) :=
    ((hm.mul_prod hn).mul_const M).mono' hh.aestronglyMeasurable (ae_of_all _ fun z => by
      change ‖wordOperator α P p m z.1.1 (f z)‖ ≤ (‖W m z.1.1‖*‖W n z.2.1‖)*M
      rw [mul_assoc]
      refine (norm_wordOperator_le α P p m z.1.1 (f z)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_wordOperator_le α P p n z.2.1 (F z)).trans (mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)))
  calc
    (∫ u, wordOperator α P p m u.1 (∫ v, f (u,v) ∂ν) ∂ξ) =
        ∫ u, ∫ v, h (u,v) ∂ν ∂ξ := by
      exact integral_congr_ae (ae_of_all _ fun u =>
        ((wordOperator α P p m u.1).integral_comp_comm (hf₁ u)).symm)
    _ = ∫ z, h z ∂ξ.prod ν := (integral_prod h hi).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun z => wordOperator_comp_apply α P p m n z.1.1 z.2.1 (F z))

end Bost.LocallyCompact.HaarWords
