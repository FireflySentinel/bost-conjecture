module

public import Bost.LocallyCompact.HaarMarkedDiscard

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Bounds

open Bost.LocallyCompact Bost.LocallyCompact.HaarWords

abbrev RowMeasure (Y : Type*) [MeasurableSpace Y] (D : Type*) [NormedRing D] := VectorMeasure Y D

abbrev RowIntegrable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [NormedRing D] (f : Ω → D)
    (ν : Measure Ω) : Prop := Integrable f ν

section Norm

variable {κ : Type*} [Fintype κ]

theorem norm_matrix_congr {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {M : Matrix κ κ E} {N : Matrix κ κ F} (h : ∀ i j, ‖M i j‖ = ‖N i j‖) : ‖M‖ = ‖N‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 2
  funext i
  exact Finset.sum_congr rfl fun j _ => NNReal.eq (h i j)

theorem sum_norm_entry_le {E : Type*} [SeminormedAddCommGroup E] (M : Matrix κ κ E) (i : κ) :
    ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i))
  simpa only [NNReal.coe_sum, coe_nnnorm] using h

theorem norm_entry_le {E : Type*} [SeminormedAddCommGroup E] (M : Matrix κ κ E) (i j : κ) :
    ‖M i j‖ ≤ ‖M‖ :=
  (Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (sum_norm_entry_le M i)

theorem nnnorm_matrix_le_sum {E : Type*} [SeminormedAddCommGroup E] (M : Matrix κ κ E) :
    ‖M‖₊ ≤ ∑ i, ∑ j, ‖M i j‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  exact Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖₊)
    (fun _ _ => zero_le) (Finset.mem_univ i)

theorem stronglyMeasurable_matrix {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {f : Ω → Matrix κ κ E} (h : ∀ i j, StronglyMeasurable fun x => f x i j) :
    StronglyMeasurable f := by
  classical
  have he : f = fun x => ∑ i, ∑ j, Matrix.single i j (f x i j) :=
    funext fun x => Matrix.matrix_eq_sum_single (f x)
  rw [he]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  have hc : Continuous fun a : E => (Matrix.single i j a : Matrix κ κ E) := by
    refine continuous_pi fun i' => continuous_pi fun j' => ?_
    by_cases hij : i = i' ∧ j = j'
    · simp only [Matrix.single_apply, hij, and_self, ite_true]
      exact continuous_id'
    · simp only [Matrix.single_apply, hij, ite_false]
      exact continuous_const
  exact hc.comp_stronglyMeasurable (h i j)

def matrixMeasure [DecidableEq κ] {Y E : Type*} [MeasurableSpace Y] [NormedRing E]
    (Q : κ → κ → VectorMeasure Y E) : RowMeasure Y (Matrix κ κ E) where
  measureOf' S := Matrix.of fun i j => Q i j S
  empty' := by
    ext i j
    simp
  not_measurable' S hS := by
    ext i j
    simp [VectorMeasure.not_measurable _ hS]
  m_iUnion' f hf hd := Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j =>
    (Q i j).hasSum_of_disjoint_iUnion hf hd

theorem variation_matrixMeasure_le [DecidableEq κ] {Y E : Type*} [MeasurableSpace Y] [NormedRing E]
    (Q : κ → κ → VectorMeasure Y E) (S : Set Y) :
    (matrixMeasure Q).variation S ≤ ∑ i, ∑ j, (Q i j).variation S := by
  have h : (matrixMeasure Q).variation ≤ ∑ i, ∑ j, (Q i j).variation := by
    refine variation_le_of_forall_enorm_le fun S _ => ?_
    calc ‖matrixMeasure Q S‖ₑ ≤ ∑ i, ∑ j, ‖Q i j S‖ₑ := by
          simp only [enorm_eq_nnnorm]
          exact_mod_cast nnnorm_matrix_le_sum (matrixMeasure Q S)
      _ ≤ ∑ i, ∑ j, (Q i j).variation S := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          enorm_measure_le_variation _ _
      _ = _ := by simp [Measure.coe_finsetSum, Finset.sum_apply]
  exact (h S).trans_eq (by simp [Measure.coe_finsetSum, Finset.sum_apply])

end Norm

private theorem sum_marked_layers {Y V : Type*} [MeasurableSpace Y] [NormedRing V] [CompleteSpace V]
    (K KL : (m : ℕ) → WordMark m → VectorMeasure Y V)
    {A L d n : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hd : 0 ≤ d) (hn : 0 < n)
    (hrate : 2*(2*d) ≤ 1/2)
    (hK : ∀ m J, (K m J).variation univ ≤ ENNReal.ofReal (A*rowRate d n m))
    (hKL : ∀ m J, (KL m J).variation univ ≤ ENNReal.ofReal (L*rowRate d n m))
    (N : ℕ) (hN : n ≤ N) {E : Set Y} (hE : MeasurableSet E)
    (he : ∀ m < N, ∀ J, (K m J).restrict E = (KL m J).restrict E) :
    ∃ Q : VectorMeasure Y V,
      (∀ F, Q F = ∑' m, (∑ J, K m J) F) ∧
      Q.variation univ ≤ ENNReal.ofReal (A*(Real.exp (2*(2*d)*n)+2)) ∧
      Q.variation E ≤ ENNReal.ofReal (A*(2*(1/2:ℝ)^N)) +
        ENNReal.ofReal (L*(Real.exp (2*(2*d)*n)+2)) := by
  have hcount (m : ℕ) : ((Finset.univ : Finset (WordMark m)).card:ℝ) ≤ 2^m := by
    simpa only [Finset.card_univ,WordMark,Fintype.card_coe] using card_wordMarks_le m
  have hdeg (m : ℕ) : (∑ J, K m J).variation univ ≤ ENNReal.ofReal (A*rowRate (2*d) n m) :=
    VectorKernelSampling.variation_sum_markedRows_le Finset.univ (K m) d n A 2 hd hn hA
      (by norm_num) (hcount m) (fun J _ => hK m J)
  have hLdeg (m : ℕ) : (∑ J, KL m J).variation univ ≤ ENNReal.ofReal (L*rowRate (2*d) n m) :=
    VectorKernelSampling.variation_sum_markedRows_le Finset.univ (KL m) d n L 2 hd hn hL
      (by norm_num) (hcount m) (fun J _ => hKL m J)
  have hd₂ : 0 ≤ 2*d := by positivity
  obtain ⟨Q,hQ,eQ⟩ := VectorKernelSampling.exists_degreeControlledRow (fun m => ∑ J, K m J)
    hd₂ hrate hn hA hdeg
  obtain ⟨QN,hQN,eQN⟩ := VectorKernelSampling.exists_degreeControlledTail (fun m => ∑ J, K m J)
    hd₂ hrate hn hA hdeg N hN
  have he' (m : ℕ) (hm : m < N) :
      (∑ J, K m J).restrict E = (∑ J, KL m J).restrict E := by
    change VectorMeasure.restrictGm E (∑ J, K m J) = VectorMeasure.restrictGm E (∑ J, KL m J)
    rw [_root_.map_sum,_root_.map_sum]
    exact Finset.sum_congr rfl fun J _ => he m hm J
  have hs := rowRate_sum hd₂ hrate hn
  have hD (m : ℕ) : 0 ≤ L*rowRate (2*d) n m := by unfold rowRate; positivity
  have hmass := variation_markedRow_discard_le (fun m => ∑ J, K m J) (fun m => ∑ J, KL m J) Q QN
    (fun m => by unfold rowRate; positivity) hD (hs.1.mul_left _) hdeg hLdeg hE N he' eQ eQN
  have htot : (∑ m ∈ Finset.range N, L*rowRate (2*d) n m) ≤
      L*(Real.exp (2*(2*d)*n)+2) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hL
    exact (hs.1.sum_le_tsum _ (fun m _ => by unfold rowRate; positivity)).trans hs.2
  exact ⟨Q,eQ,hQ,hmass.trans (add_le_add (hQN E) (ENNReal.ofReal_le_ofReal htot))⟩

section Haar

variable {𝕜 A : Type*} {G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def matrixAction : IsometricAction 𝕜 G (Matrix κ κ A₁) where
  toMonoidHom :=
    { toFun := fun g => RingEquiv.mapMatrix (unitizationAction α g)
      map_one' := RingEquiv.ext fun M => Matrix.ext fun i j =>
        IsometricAction.one_apply (unitizationAction α) (M i j)
      map_mul' := fun g h => RingEquiv.ext fun M => Matrix.ext fun i j =>
        IsometricAction.mul_apply (unitizationAction α) g h (M i j) }
  norm_toMonoidHom g M := by
    refine norm_matrix_congr fun i j => ?_
    change ‖unitizationAction α g (M i j)‖ = ‖M i j‖
    exact IsometricAction.norm_apply _ g (M i j)
  smul_toMonoidHom g c M := by
    refine Matrix.ext fun i j => ?_
    change unitizationAction α g (c • M i j) = c • unitizationAction α g (M i j)
    exact IsometricAction.map_smul _ g c (M i j)

instance matrixAction_stronglyContinuous : (matrixAction (κ := κ) α).StronglyContinuous where
  continuous_orbit M := continuous_pi fun i => continuous_pi fun j =>
    IsometricAction.StronglyContinuous.continuous_orbit (α := unitizationAction α) (M i j)

def scalarMatrix (p : Matrix κ κ B) : Matrix κ κ 𝕜 := Matrix.of fun i j => scalarQuotient 𝕜 (p i j)

def densityMatrix (p : Matrix κ κ B) (g : G) : Matrix κ κ A := Matrix.of fun i j => (ofLp (p i j)).snd g

def taggedMatrix (p : Matrix κ κ B) : HaarLabel G → Matrix κ κ A₁ :=
  fun x => Matrix.of fun i j => taggedCoefficient α (p i j) x

omit [T2Space G] [DecidableEq κ] in
theorem stronglyMeasurable_taggedMatrix (p : Matrix κ κ B) : StronglyMeasurable (taggedMatrix α p) :=
  stronglyMeasurable_matrix fun i j => stronglyMeasurable_taggedCoefficient α (p i j)

omit [T2Space G] in
theorem taggedMatrix_moment (p : Matrix κ κ B) {ell : G → ℝ} (hell : Measurable ell)
    (hell₀ : ell 1 = 0) (a : ℝ) (hp : Integrable (fun g => Real.exp (a*ell g)*‖densityMatrix α p g‖) μ) :
    let f := fun x => Real.exp (a*ell (HaarLabel.groupValue x))*‖taggedMatrix α p x‖
    Integrable f (HaarLabel.measure μ) ∧
      (∫ x, f x ∂HaarLabel.measure μ) =
        ‖scalarMatrix α p‖+∫ g, Real.exp (a*ell g)*‖densityMatrix α p g‖ ∂μ := by
  dsimp only
  let f := fun x => Real.exp (a*ell (HaarLabel.groupValue x))*‖taggedMatrix α p x‖
  have hstar : ‖taggedMatrix α p HaarLabel.star‖ = ‖scalarMatrix α p‖ :=
    norm_matrix_congr fun i j => scalarSection_norm 𝕜 (scalarQuotient 𝕜 (p i j))
  have hgroup (g : G) : ‖taggedMatrix α p (HaarLabel.ofGroup g)‖ = ‖densityMatrix α p g‖ :=
    norm_matrix_congr fun i j => includeIdeal_norm 𝕜 ((ofLp (p i j)).snd g)
  have hf : StronglyMeasurable f :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul
      (hell.comp HaarLabel.measurable_groupValue))).stronglyMeasurable).mul
      (stronglyMeasurable_taggedMatrix α p).norm
  have hi : Integrable f (HaarLabel.measure μ) := by
    apply integrable_add_measure.mpr
    refine ⟨integrable_dirac' hf (enorm_lt_top),?_⟩
    exact HaarLabel.measurableEmbedding_ofGroup.integrable_map_iff.mpr (by
      simpa only [f,Function.comp_def,HaarLabel.groupValue_ofGroup,hgroup] using hp)
  refine ⟨hi,(HaarLabel.integral_split hi hf).trans ?_⟩
  simp only [f,HaarLabel.groupValue_star,hell₀,mul_zero,Real.exp_zero,one_mul,hstar,
    HaarLabel.groupValue_ofGroup,hgroup]

omit [T2Space G] in
theorem matrixWord_allStar (p : Matrix κ κ B) (n : ℕ) :
    wordCoeff (matrixAction α) (taggedMatrix α p) n (fun _ => HaarLabel.star) =
      RingHom.mapMatrix (scalarSection 𝕜 (I := A) : 𝕜 →+* A₁) (scalarMatrix α p ^ n) := by
  induction n with
  | zero => simp [wordCoeff, coefficient]
  | succ n ih =>
    change coefficient (matrixAction α) (taggedMatrix α p)
      (List.ofFn (fun _ : Fin (n+1) => HaarLabel.star)) = _
    rw [List.ofFn_succ, coefficient]
    change taggedMatrix α p HaarLabel.star * matrixAction α (HaarLabel.groupValue HaarLabel.star)
      (wordCoeff (matrixAction α) (taggedMatrix α p) n (fun _ => HaarLabel.star)) = _
    rw [ih, HaarLabel.groupValue_star, IsometricAction.one_apply, pow_succ', map_mul]
    rfl

omit [T2Space G] in
theorem matrixWord_allStar_entry (p : Matrix κ κ B) (n : ℕ) (i j : κ) :
    wordCoeff (matrixAction α) (taggedMatrix α p) n (fun _ => HaarLabel.star) i j =
      scalarSection 𝕜 ((scalarMatrix α p ^ n) i j) := by
  rw [matrixWord_allStar]
  rfl

theorem exists_matrixWordRow {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y] (τ : Measure T)
    [SFinite τ] (p : Matrix κ κ B) (n : ℕ) (k : (Fin n → HaarLabel G) × T → ℝ)
    (hI : RowIntegrable (fun z => k z • wordCoeff (matrixAction α) (taggedMatrix α p) n z.1)
      ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (read : (Fin n → HaarLabel G) × T → Y) (hread : Measurable read) :
    ∃ Q : RowMeasure Y (Matrix κ κ B),
      Q.variation univ ≤ ENNReal.ofReal ((Fintype.card κ:ℝ)*
        ∫ z, ‖k z • wordCoeff (matrixAction α) (taggedMatrix α p) n z.1‖
          ∂(wordMeasure (HaarLabel.measure μ) n).prod τ) ∧
      ∀ C : Set Y, MeasurableSet C → ∀ i j,
        scalarQuotient 𝕜 (Q C i j) = ∫ t in (fun t => read ((fun _ => HaarLabel.star),t)) ⁻¹' C,
          k ((fun _ => HaarLabel.star),t) • (scalarMatrix α p ^ n) i j ∂τ ∧
        ∀ P : Set (HaarLabel G), MeasurableSet P →
          (∫ h in HaarLabel.ofGroup ⁻¹' P, (ofLp (Q C i j)).snd h ∂μ) =
            ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint n z.1) ⁻¹' P,
              (ofLp ((k z • wordCoeff (matrixAction α) (taggedMatrix α p) n z.1) i j)).snd
              ∂(wordMeasure (HaarLabel.measure μ) n).prod τ := by
  classical
  let ξ := wordMeasure (HaarLabel.measure μ) n
  let u₀ : Fin n → HaarLabel G := fun _ => HaarLabel.star
  let K := fun z : (Fin n → HaarLabel G) × T => k z • wordCoeff (matrixAction α) (taggedMatrix α p) n z.1
  have hK (i j : κ) : Integrable (fun z => K z i j) (ξ.prod τ) := by
    have hc : Continuous fun M : Matrix κ κ A₁ => M i j := (continuous_apply j).comp (continuous_apply i)
    exact Integrable.mono' (Integrable.norm hI) (hc.comp_aestronglyMeasurable hI.1)
      (ae_of_all _ fun z => norm_entry_le (K z) i j)
  have hsq (i j : κ) : Integrable (fun z => scalarQuotient 𝕜 (K z i j)) (ξ.prod τ) :=
    ((scalarQuotient 𝕜 (I := A)).toContinuousLinearMap.restrictScalars ℝ).integrable_comp (hK i j)
  have hf (i j : κ) : Integrable (fun z => (ofLp (K z i j)).snd) (ξ.prod τ) :=
    ((idealCoordinateCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ).integrable_comp (hK i j)
  have hξ : ξ {u₀} = 1 := wordMeasure_star μ n
  have hW (t : T) (i j : κ) : K (u₀,t) i j = k (u₀,t) • scalarSection 𝕜 ((scalarMatrix α p ^ n) i j) := by
    change k (u₀,t) • wordCoeff (matrixAction α) (taggedMatrix α p) n (fun _ => HaarLabel.star) i j = _
    rw [matrixWord_allStar_entry]
  let a := fun (i j : κ) (t : T) => k (u₀,t) • (scalarMatrix α p ^ n) i j
  have ha' (i j : κ) (t : T) : scalarQuotient 𝕜 (K (u₀,t) i j) = a i j t := by
    rw [hW]
    rfl
  have ha (i j : κ) : Integrable (a i j) τ := by
    have hv := ae_restrict_of_ae (s := {u₀}) (hsq i j).prod_right_ae
    rw [Measure.restrict_singleton,hξ,one_smul,ae_dirac_eq] at hv
    exact (show Integrable (fun t => scalarQuotient 𝕜 (K (u₀,t) i j)) τ from hv).congr
      (ae_of_all _ fun t => ha' i j t)
  have hf₀ (i j : κ) (t : T) : (ofLp (K (u₀,t) i j)).snd = 0 := by
    rw [hW]
    exact smul_zero _
  have hslice (i j : κ) : ∫⁻ t, ‖a i j t‖ₑ ∂τ ≤ ∫⁻ z, ‖scalarQuotient 𝕜 (K z i j)‖ₑ ∂(ξ.prod τ) := by
    rw [lintegral_prod _ (hsq i j).aemeasurable.enorm]
    calc ∫⁻ t, ‖a i j t‖ₑ ∂τ = ∫⁻ u in {u₀}, ∫⁻ t, ‖scalarQuotient 𝕜 (K (u,t) i j)‖ₑ ∂τ ∂ξ := by
          rw [Measure.restrict_singleton, hξ, one_smul, lintegral_dirac]
          simp only [ha']
      _ ≤ _ := setLIntegral_le_lintegral _ _
  choose Q hQv hQ using fun i j => exists_jointColumnRow α μ τ n (a i j) (fun z => (ofLp (K z i j)).snd)
    (ha i j) (hf i j) (hf₀ i j) read hread
  have hma : Measurable (fun t => read (u₀,t)) := hread.comp (measurable_const.prodMk measurable_id)
  have hent (i j : κ) : (Q i j).variation univ ≤ ENNReal.ofReal (∫ z, ‖K z i j‖ ∂(ξ.prod τ)) := by
    refine (hQv i j univ).trans ?_
    change (((τ.withDensity (fun t => ‖a i j t‖ₑ)).map (fun t => read (u₀,t))) +
      ((ξ.prod τ).withDensity (fun z => ‖(ofLp (K z i j)).snd‖ₑ)).map read) univ ≤ _
    simp only [Measure.add_apply,Measure.map_apply hma MeasurableSet.univ,
      Measure.map_apply hread MeasurableSet.univ,preimage_univ,
      MeasureTheory.withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [ofReal_integral_norm_eq_lintegral_enorm (hK i j)]
    calc _ ≤ (∫⁻ z, ‖scalarQuotient 𝕜 (K z i j)‖ₑ ∂(ξ.prod τ)) +
          ∫⁻ z, ‖(ofLp (K z i j)).snd‖ₑ ∂(ξ.prod τ) := add_le_add_left (hslice i j) _
      _ = ∫⁻ z, (‖scalarQuotient 𝕜 (K z i j)‖ₑ + ‖(ofLp (K z i j)).snd‖ₑ) ∂(ξ.prod τ) :=
          (lintegral_add_left' (hsq i j).aemeasurable.enorm _).symm
      _ = _ := by
          refine lintegral_congr fun z => ?_
          simp only [enorm_eq_nnnorm]
          rw [← ENNReal.coe_add]
          congr 1
          exact NNReal.eq (by simp only [NNReal.coe_add, coe_nnnorm, scalarQuotient_apply]
                              exact (unitization_norm_def _).symm)
  refine ⟨matrixMeasure Q, (variation_matrixMeasure_le Q univ).trans ?_, fun C hC i j => hQ i j C hC⟩
  have h0 (i j : κ) : 0 ≤ ∫ z, ‖K z i j‖ ∂(ξ.prod τ) := integral_nonneg fun _ => norm_nonneg _
  calc ∑ i, ∑ j, (Q i j).variation univ ≤ ∑ i, ∑ j, ENNReal.ofReal (∫ z, ‖K z i j‖ ∂(ξ.prod τ)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = ENNReal.ofReal (∑ i, ∑ j, ∫ z, ‖K z i j‖ ∂(ξ.prod τ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => h0 i j)]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_sum_of_nonneg fun j _ => h0 i j).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum : ∑ i, ∑ j, ∫ z, ‖K z i j‖ ∂(ξ.prod τ) = ∫ z, ∑ i, ∑ j, ‖K z i j‖ ∂(ξ.prod τ) := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hK i j).norm]
          exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => (hK i j).norm).symm
        rw [hsum, ← integral_const_mul]
        refine integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hK i j).norm)
          ((Integrable.norm hI).const_mul _) fun z => ?_
        exact (Finset.sum_le_sum fun i _ => sum_norm_entry_le (K z) i).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

def RepresentsMatrixLayer {Y : Type*} [MeasurableSpace Y] (p : Matrix κ κ B) (m : ℕ) (T : ℝ)
    (k : WordLayerDomain G m → ℝ) (read : WordLayerDomain G m → Y) (Q : RowMeasure Y (Matrix κ κ B)) :
    Prop :=
  ∀ C : Set Y, MeasurableSet C → ∀ i j,
    scalarQuotient 𝕜 (Q C i j) = ∫ t in (fun t => read ((fun _ => HaarLabel.star),t)) ⁻¹' C,
      k ((fun _ => HaarLabel.star),t) • (scalarMatrix α p ^ (m+1)) i j ∂durationMeasure m T ∧
    ∀ P : Set (HaarLabel G), MeasurableSet P →
      (∫ h in HaarLabel.ofGroup ⁻¹' P, (ofLp (Q C i j)).snd h ∂μ) =
        ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint (m+1) z.1) ⁻¹' P,
          (ofLp ((k z • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1) i j)).snd
          ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T)

omit [T2Space G] in
theorem RepresentsMatrixLayer.restrict_eq {Y : Type*} [MeasurableSpace Y] {p : Matrix κ κ B} {m : ℕ}
    {T : ℝ} {f k : WordLayerDomain G m → ℝ} {read : WordLayerDomain G m → Y} (hread : Measurable read)
    {P Q : RowMeasure Y (Matrix κ κ B)} (hP : RepresentsMatrixLayer α p m T f read P)
    (hQ : RepresentsMatrixLayer α p m T k read Q) {E : Set Y} (hE : MeasurableSet E)
    (h : ∀ z, read z ∈ E → f z = k z) : P.restrict E = Q.restrict E := by
  ext C hC i j
  rw [VectorMeasure.restrict_apply _ hE hC, VectorMeasure.restrict_apply _ hE hC]
  apply unitizedHaar_ext_of_setIntegral α μ
  · rw [(hP _ (hC.inter hE) i j).1, (hQ _ (hC.inter hE) i j).1]
    refine setIntegral_congr_fun (hread.comp (measurable_const.prodMk measurable_id) (hC.inter hE))
      fun t ht => ?_
    rw [h _ ht.2]
  · intro D hD
    let V := HaarLabel.ofGroup '' D
    have hv : MeasurableSet V := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hD
    have he : HaarLabel.ofGroup ⁻¹' V = D := preimage_image_eq D Sum.inr_injective
    rw [← he, (hP _ (hC.inter hE) i j).2 V hv, (hQ _ (hC.inter hE) i j).2 V hv]
    refine setIntegral_congr_fun ((hread (hC.inter hE)).inter ?_) fun z hz => ?_
    · exact (measurable_taggedEndpoint _).comp measurable_fst hv
    · rw [h z hz.1.2]

theorem exists_matrixDegreeRow {Y : Type*} [MeasurableSpace Y] (p : Matrix κ κ B)
    {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0) (a : ℝ)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖densityMatrix α p g‖) μ)
    {M n c U T₀ : ℝ} (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U) (hT : 0 ≤ T₀)
    (hM' : ‖scalarMatrix α p‖+(∫ g, Real.exp (a*ell g)*‖densityMatrix α p g‖ ∂μ) ≤ M)
    (m : ℕ) (k : WordLayerDomain G m → ℝ)
    (hk : AEStronglyMeasurable k ((wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T₀)))
    (hbound : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T₀),
      |k z| ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*totalLength ell (m+1) z.1))
    (read : WordLayerDomain G m → Y) (hread : Measurable read) :
    ∃ Q : RowMeasure Y (Matrix κ κ B),
      Q.variation univ ≤ ENNReal.ofReal ((((Fintype.card κ:ℝ)*U)*M)*rowRate (Real.exp 1*(c*T₀*M)) n m) ∧
      RepresentsMatrixLayer α p m T₀ k read Q := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨0, by simp, fun C _ i => isEmptyElim i⟩
  obtain ⟨hm,hm'⟩ := taggedMatrix_moment α p hell hell₀ a hp
  have h := timedWord_rate (durationMeasure m T₀) (matrixAction α) (HaarLabel.measure μ)
    (stronglyMeasurable_taggedMatrix α p) ell hell a hm hM hn hc hU hT (hm'.trans_le hM') m
    (durationMeasure_mass_le m hT) k hk hbound
  obtain ⟨Q,hQ,hE⟩ := exists_matrixWordRow α (durationMeasure m T₀) p (m+1) k h.1 read hread
  refine ⟨Q, hQ.trans (ENNReal.ofReal_le_ofReal ?_), hE⟩
  calc _ ≤ (Fintype.card κ:ℝ)*((U*M)*rowRate (Real.exp 1*(c*T₀*M)) n m) :=
        mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)
    _ = _ := by ring

section Marked

open Bost.An Bost.An.Ops Bost.An.Kernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [DiscreteTopology X]
  [Countable X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

omit [IsIsometricSMul G X] in
private theorem exists_matrixMarkedLayer {l : ℕ} (p : Matrix κ κ B) (k : ResidualKind) {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (x : History G) (v : ℤ → ℝ) (initial : Fin (l+1) → X)
    (old : Fin l → ℝ) (I : Finset ℤ) {a b M n c U : ℝ} (hab : b ≤ a)
    (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hp : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ)
    (hM' : ‖scalarMatrix α p‖+(∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M)
    (w : (m : ℕ) → WordMark m → WordLayerDomain G m → ℝ) (hw : ∀ m J, Measurable (w m J))
    (hbound : ∀ m (J : WordMark m),
      ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
        |w m J z*residualWordCoefficient k C x v I J.val z.1 z.2| ≤
          U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (b*totalLength (displacement o) (m+1) z.1))
    (R : ℝ) (m : ℕ) (J : WordMark m) :
    ∃ K KL : RowMeasure (MarkedWindow X) (Matrix κ κ B),
      K.variation univ ≤ ENNReal.ofReal ((((Fintype.card κ:ℝ)*U)*M)*rowRate (Real.exp 1*(c*9*M)) n m) ∧
      KL.variation univ ≤ ENNReal.ofReal ((Real.exp ((b-a)*R)*(((Fintype.card κ:ℝ)*U)*M))*rowRate (Real.exp 1*(c*9*M)) n m) ∧
      RepresentsMatrixLayer α p m 9 (fun z => w m J z*residualWordCoefficient k C x v I J.val z.1 z.2)
        (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) K ∧
      RepresentsMatrixLayer α p m 9
        ({z : WordLayerDomain G m | R ≤ totalLength (displacement o) (m+1) z.1}.indicator
          (fun z => w m J z*residualWordCoefficient k C x v I J.val z.1 z.2))
        (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) KL := by
  have hell : Measurable (displacement (G := G) o) :=
    (continuous_const.dist (continuous_id.smul (continuous_const (y := o)))).measurable
  have hell₀ : displacement (G := G) o 1 = 0 := by simp [displacement]
  let F := fun z : WordLayerDomain G m => w m J z*residualWordCoefficient k C x v I J.val z.1 z.2
  let read := fun z : WordLayerDomain G m => markedNormalizedWindow o initial old v J.val z.1 z.2
  let LEN := fun z : WordLayerDomain G m => totalLength (displacement o) (m+1) z.1
  have hLEN : Measurable LEN := (Finset.measurable_sum _ (fun i _ =>
    hell.comp (HaarLabel.measurable_groupValue.comp (measurable_pi_apply i)))).comp measurable_fst
  have hF : Measurable F := (hw m J).mul (continuous_residualWordCoefficient k hC x v I J.val).measurable
  have hread : Measurable read := measurable_markedNormalizedWindow o initial old v J.val
  have hbound' : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
      |F z| ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*LEN z) := by
    filter_upwards [hbound m J] with z hz
    have hl : 0 ≤ LEN z := Finset.sum_nonneg fun _ _ => dist_nonneg
    exact hz.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hl)) (by positivity))
  let H := {z : WordLayerDomain G m | R ≤ LEN z}
  have hH : MeasurableSet H := measurableSet_le measurable_const hLEN
  have hboundL : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
      |H.indicator F z| ≤ (Real.exp ((b-a)*R)*U)*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*LEN z) := by
    filter_upwards [hbound m J] with z hz
    by_cases h : z ∈ H
    · rw [indicator_of_mem h]
      refine hz.trans ?_
      have hR : R ≤ LEN z := h
      have he : Real.exp (b*LEN z) ≤ Real.exp ((b-a)*R)*Real.exp (a*LEN z) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonpos_left hR (sub_nonpos.mpr hab)]
      exact (mul_le_mul_of_nonneg_left he (by positivity :
        0 ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m)).trans_eq (by ring)
    · rw [indicator_of_notMem h,abs_zero]
      positivity
  obtain ⟨K,hK,hK'⟩ := exists_matrixDegreeRow α p hell hell₀ a hp hM hn hc hU
    (by norm_num : (0:ℝ) ≤ 9) hM' m F hF.aestronglyMeasurable hbound' read hread
  obtain ⟨KL,hKL,hKL'⟩ := exists_matrixDegreeRow α p hell hell₀ a hp hM hn hc
    (mul_nonneg (Real.exp_nonneg _) hU) (by norm_num : (0:ℝ) ≤ 9) hM' m (H.indicator F)
    (hF.indicator hH).aestronglyMeasurable hboundL read hread
  exact ⟨K, KL, hK, hKL.trans_eq (by congr 1; ring), hK', hKL'⟩

omit [T2Space G] in
private theorem markedLayer_coeff_eq {l m N : ℕ} {o : X} (hm : m < N)
    (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ) (initial : Fin (l+1) → X)
    (old : Fin l → ℝ) (hOld : ∀ i, old i ≤ 0) (I : Finset ℤ)
    (J : WordMark m) (R : ℝ) (w : WordLayerDomain G m → ℝ) (z : WordLayerDomain G m)
    (hz : N < (markedNormalizedWindow o initial old v J.val z.1 z.2).1.2.1 ∨
      R < Timeline.coordinateVariation o (markedNormalizedWindow o initial old v J.val z.1 z.2).1) :
    let f := fun z : WordLayerDomain G m => w z*residualWordCoefficient k C x v I J.val z.1 z.2
    f z = {z : WordLayerDomain G m | R ≤ totalLength (displacement o) (m+1) z.1}.indicator f z := by
  intro f
  let A' := {z : WordLayerDomain G m | R ≤ totalLength (displacement o) (m+1) z.1}
  change f z = A'.indicator f z
  by_cases hl : z ∈ A'
  · exact (indicator_of_mem hl _).symm
  by_cases hT : 2 ≤ ∑ i, (z.2 i:ℝ)
  · have hL : totalLength (displacement o) (m+1) z.1 ≤ R :=
      (lt_of_not_ge (show ¬ R ≤ totalLength (displacement o) (m+1) z.1 from hl)).le
    have ht := markedNormalizedWindow_retained o initial old v J.val z.1 z.2 hOld
      ((by norm_num : (1:ℝ) ≤ 2).trans hT) hm.le hL
    exact (hz.elim (not_lt_of_ge ht.1) (not_lt_of_ge ht.2)).elim
  · rw [indicator_of_notMem hl]
    have he := residualWordForm_zero_of_length k C x v z.1 z.2 (Or.inl (lt_of_not_ge hT))
    simp [f,residualWordCoefficient,he,entry]

theorem exists_matrixMarkedRow {l : ℕ} (p : Matrix κ κ B) (k : ResidualKind) {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (x : History G) (v : ℤ → ℝ) (initial : Fin (l+1) → X)
    (old : Fin l → ℝ) (hOld : ∀ i, old i ≤ 0) (I : Finset ℤ) {a b M n c U : ℝ} (hab : b ≤ a)
    (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hp : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ)
    (hM' : ‖scalarMatrix α p‖+(∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M)
    (hrate : 2*(2*(Real.exp 1*(c*9*M))) ≤ 1/2)
    (w : (m : ℕ) → WordMark m → WordLayerDomain G m → ℝ) (hw : ∀ m J, Measurable (w m J))
    (hbound : ∀ m (J : WordMark m),
      ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
        |w m J z*residualWordCoefficient k C x v I J.val z.1 z.2| ≤
          U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (b*totalLength (displacement o) (m+1) z.1))
    (N : ℕ) (hN : n ≤ N) (R : ℝ) :
    ∃ (K : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X) (Matrix κ κ B))
      (Q : RowMeasure (MarkedWindow X) (Matrix κ κ B)),
      (∀ m J, RepresentsMatrixLayer α p m 9
        (fun z => w m J z*residualWordCoefficient k C x v I J.val z.1 z.2)
        (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) (K m J)) ∧
      (∀ E, Q E = ∑' m, (∑ J, K m J) E) ∧
      Q.variation univ ≤ ENNReal.ofReal ((((Fintype.card κ:ℝ)*U)*M)*
        (Real.exp (2*(2*(Real.exp 1*(c*9*M)))*n)+2)) ∧
      Q.variation {y : MarkedWindow X | N < y.1.2.1 ∨ R < Timeline.coordinateVariation o y.1} ≤
        ENNReal.ofReal ((((Fintype.card κ:ℝ)*U)*M)*(2*(1/2:ℝ)^N))+
        ENNReal.ofReal ((Real.exp ((b-a)*R)*(((Fintype.card κ:ℝ)*U)*M))*
          (Real.exp (2*(2*(Real.exp 1*(c*9*M)))*n)+2)) := by
  let d := Real.exp 1*(c*9*M)
  have hd : 0 ≤ d := by positivity
  have hU₀ : 0 ≤ ((Fintype.card κ:ℝ)*U)*M := by positivity
  let E := {y : MarkedWindow X | N < y.1.2.1 ∨ R < Timeline.coordinateVariation o y.1}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst.snd.fst).union
    (measurableSet_lt measurable_const ((Timeline.measurable_coordinateVariation o).comp measurable_fst))
  have hlayer (m : ℕ) (J : WordMark m) :=
    exists_matrixMarkedLayer α p k hC x v initial old I hab hM hn hc hU hp hM' w hw hbound R m J
  choose K KL hK hKL hK' hKL' using hlayer

  have he (m : ℕ) (hm : m < N) (J : WordMark m) : (K m J).restrict E = (KL m J).restrict E := by
    apply RepresentsMatrixLayer.restrict_eq α (measurable_markedNormalizedWindow o initial old v J.val)
      (hK' m J) (hKL' m J) hE
    intro z hz
    exact markedLayer_coeff_eq hm k C x v initial old hOld I J R (w m J) z hz
  obtain ⟨Q,hQ,hQb,hQT⟩ := sum_marked_layers K KL
    (A := ((Fintype.card κ:ℝ)*U)*M) (L := Real.exp ((b-a)*R)*(((Fintype.card κ:ℝ)*U)*M))
    (d := d) (n := n) hU₀ (mul_nonneg (Real.exp_nonneg _) hU₀) hd hn hrate hK hKL N hN hE he
  exact ⟨K,Q,hK',hQ,hQb,hQT⟩

end Marked

end Haar

end Bost.Bounds
