module

public import Bost.LocallyCompact.HaarPathKernel
public import Bost.LocallyCompact.HaarTimeSimplex
public import Bost.An.Ops.CausalKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.An.Rows

variable {G : Type*} [Group G] {m : ℕ}

private theorem ae_cutFunctional_ne_zero (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) {x : Fin m → ℝ} (hx : f x ≠ 0) :
    ∀ᵐ u ∂volume, f u ≠ 0 := by
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    apply hx
    rw [← LinearMap.mem_ker,h]
    trivial
  have hz := Measure.addHaar_submodule volume (LinearMap.ker f) hker
  rw [ae_iff]
  rw [show {a | ¬ f a ≠ 0} = (LinearMap.ker f : Set (Fin m → ℝ)) by
    ext a
    exact not_not.trans LinearMap.mem_ker.symm]
  exact hz

theorem ae_durationMeasure_positive (m : ℕ) (T : ℝ) :
    ∀ᵐ t ∂durationMeasure m T, ∀ i, (0:ℝ) < t i := by
  have hmeas : MeasurableSet {t : Fin m → NNReal | ∀ i, (0:ℝ) < t i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_coe_nnreal_real.comp (measurable_pi_apply i))
  unfold durationMeasure
  rw [ae_map_iff (measurable_durationMap m).aemeasurable hmeas]
  have hn (i : Fin m) : ∀ᵐ t : Fin m → ℝ ∂volume, t i - previousTime t i ≠ 0 := by
    by_cases hi : i.val = 0
    · simpa only [previousTime,ite_eq_left hi,sub_zero,LinearMap.proj_apply] using
        ae_cutFunctional_ne_zero (LinearMap.proj i) (x := fun _ => (1:ℝ)) one_ne_zero
    · let j : Fin m := ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩
      have hj : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
      let f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
        (LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ)-(LinearMap.proj j : (Fin m → ℝ) →ₗ[ℝ] ℝ)
      have hf : f (Pi.single i 1) ≠ 0 := by simp [f,hj]
      simpa only [f,previousTime,ite_eq_right hi,j,LinearMap.sub_apply,LinearMap.proj_apply] using ae_cutFunctional_ne_zero f hf
  filter_upwards [ae_restrict_mem (isCompact_orderedTimeSimplex m T).measurableSet,
    ae_restrict_of_ae (ae_all_iff.mpr hn)] with t ht hne
  intro i
  have h : 0 ≤ t i - previousTime t i := by
    unfold previousTime
    split_ifs
    · simpa using (ht.2 i).1
    · exact sub_nonneg.mpr (ht.1 (show (⟨i.val-1,_⟩ : Fin m) ≤ i from Nat.sub_le _ _))
  rw [durationMap,Real.coe_toNNReal _ h]
  exact h.lt_of_ne (hne i).symm

theorem ae_orderedTime_strict (m : ℕ) (T : ℝ) :
    ∀ᵐ t ∂(volume : Measure (Fin m → ℝ)).restrict (orderedTimeSimplex m T),
      StrictMono t ∧ ∀ i, 0 < t i := by
  have hmeas : MeasurableSet {t : Fin m → NNReal | ∀ i, (0:ℝ) < t i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_coe_nnreal_real.comp (measurable_pi_apply i))
  have hm := ae_durationMeasure_positive m T
  rw [durationMeasure,ae_map_iff (measurable_durationMap m).aemeasurable hmeas] at hm
  filter_upwards [hm,ae_restrict_mem (isCompact_orderedTimeSimplex m T).measurableSet] with t hpos ht
  rw [← funext (durationCumulative_durationMap ht)]
  exact durationCumulative_strict (durationMap t) hpos

private theorem ae_cutFunctional_ne (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) {x : Fin m → ℝ}
    (hx : f x ≠ 0) (c : ℝ) : ∀ᵐ y ∂volume, f y ≠ c := by
  let x₀ := (c / f x) • x
  have hx₀ : f x₀ = c := by
    rw [show x₀ = (c / f x) • x from rfl,LinearMap.map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
  have h := ae_cutFunctional_ne_zero f hx
  have h' : ∀ᵐ y : Fin m → ℝ ∂volume, f (y+(-x₀)) ≠ 0 :=
    (measurePreserving_add_right volume (-x₀)).quasiMeasurePreserving.ae h
  filter_upwards [h'] with y hy
  rw [map_add,map_neg,hx₀,← sub_eq_add_neg,sub_ne_zero] at hy
  exact hy

theorem ae_relativeDurationCut_ne (m : ℕ) (T c : ℝ) (i : Fin (m+1)) (hi : i ≠ Fin.last m) :
    ∀ᵐ t ∂durationMeasure (m+1) T, durationCumulative t i-durationCumulative t (Fin.last m) ≠ c := by
  have hmeas (j : Fin (m+1)) : Measurable (fun t : Fin (m+1) → NNReal => durationCumulative t j) :=
    Finset.measurable_sum _ (fun k _ => measurable_coe_nnreal_real.comp (measurable_pi_apply k))
  have hs : MeasurableSet {t : Fin (m+1) → NNReal | durationCumulative t i-durationCumulative t (Fin.last m) ≠ c} :=
    (measurableSet_eq_fun ((hmeas i).sub (hmeas (Fin.last m))) (measurable_const (a := c))).compl
  unfold durationMeasure
  rw [ae_map_iff (measurable_durationMap (m+1)).aemeasurable hs]
  let f : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ)-(LinearMap.proj (Fin.last m) : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ)
  have hf : f (Pi.single i 1) ≠ 0 := by simp [f,hi.symm]
  filter_upwards [ae_restrict_mem (isCompact_orderedTimeSimplex (m+1) T).measurableSet,
    ae_restrict_of_ae (ae_cutFunctional_ne f hf c)] with t ht hne
  rw [durationCumulative_durationMap ht,durationCumulative_durationMap ht]
  exact hne

theorem ae_totalDuration_ne (m : ℕ) (T c : ℝ) :
    ∀ᵐ t ∂durationMeasure (m+1) T, (∑ j, (t j:ℝ)) ≠ c := by
  have hset : Finset.Iic (Fin.last m) = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic,Finset.mem_univ,iff_true]
    exact Fin.le_last i
  have hmeas : Measurable (fun t : Fin (m+1) → NNReal => ∑ j, (t j:ℝ)) :=
    Finset.measurable_sum _ (fun k _ => measurable_coe_nnreal_real.comp (measurable_pi_apply k))
  have hs : MeasurableSet {t : Fin (m+1) → NNReal | (∑ j, (t j:ℝ)) ≠ c} :=
    (measurableSet_eq_fun hmeas (measurable_const (a := c))).compl
  unfold durationMeasure
  rw [ae_map_iff (measurable_durationMap (m+1)).aemeasurable hs]
  let f : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last m)
  have hf : f (fun _ => (1:ℝ)) ≠ 0 := one_ne_zero
  filter_upwards [ae_restrict_mem (isCompact_orderedTimeSimplex (m+1) T).measurableSet,
    ae_restrict_of_ae (ae_cutFunctional_ne f hf c)] with t ht hne
  have he : (∑ j, (durationMap t j:ℝ)) = durationCumulative (durationMap t) (Fin.last m) := by
    rw [durationCumulative,hset]
  rw [he,durationCumulative_durationMap ht]
  exact hne

theorem openCuts_kernelTimes (v : ℤ → ℝ) (hv : OpenCuts v) (t : Fin m → NNReal)
    (hpos : ∀ i, (0:ℝ) < t i) (hT : (∑ i, (t i:ℝ)) ≤ 9) : OpenCuts (kernelTimes v t) := by
  refine ⟨strictMono_int_of_lt_succ (fun i => ?_),?_⟩
  · have hcoord (a : Fin m) : kernelTimes v t (pos a) = kernelCutTimes t a := by
      have ha : 0 < pos a := by unfold pos; positivity
      have hm : pos a ≤ m := by unfold pos; omega
      simp only [kernelTimes,extendT,ite_eq_right ha.not_ge,ite_eq_left hm,time_pos]
    by_cases hi : i+1 ≤ 0
    · simp only [kernelTimes,extendT,ite_eq_left hi,ite_eq_left (show i ≤ 0 by omega)]
      exact sub_lt_sub_right (hv.strict (by omega)) _
    · by_cases hj : i+1 ≤ m
      · let a : Fin m := ⟨i.toNat,by omega⟩
        have ha : i+1 = pos a := by dsimp [pos,a]; omega
        rw [ha,hcoord]
        by_cases h₀ : i = 0
        · simp only [h₀,kernelTimes,extendT,sub_self]
          apply (hpos a).trans_le
          exact Finset.single_le_sum (fun k _ => NNReal.coe_nonneg (t k)) (Finset.mem_Iic.mpr le_rfl)
        · let b : Fin m := ⟨(i-1).toNat,by omega⟩
          have hb : i = pos b := by dsimp [pos,b]; omega
          rw [hb,hcoord]
          have hab : b < a := by change (i-1).toNat < i.toNat; omega
          have he : Finset.Iic a = insert a (Finset.Iic b) := by
            ext k
            simp only [Finset.mem_Iic,Finset.mem_insert,Fin.ext_iff,Fin.le_def]
            change k.val ≤ i.toNat ↔ k.val = i.toNat ∨ k.val ≤ (i-1).toNat
            omega
          rw [kernelCutTimes,kernelCutTimes,he,Finset.sum_insert (by simpa using hab.not_ge)]
          exact lt_add_of_pos_left _ (hpos a)
      · simp only [kernelTimes,extendT,ite_eq_right hi,ite_eq_right hj]
        by_cases h₀ : i ≤ 0
        · rw [show i = 0 by omega]
          norm_num
        · by_cases hm : i ≤ m
          · let a : Fin m := ⟨(i-1).toNat,by omega⟩
            have ha : i = pos a := by dsimp [pos,a]; omega
            rw [ite_eq_right h₀,ite_eq_left hm,ha,time_pos]
            have hk : kernelCutTimes t a ≤ 9 := (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun j _ _ => NNReal.coe_nonneg (t j))).trans hT
            push_cast
            linarith [show (0:ℝ) ≤ pos a by unfold pos; positivity]
          · simp only [ite_eq_right h₀,ite_eq_right hm]
            push_cast
            linarith
  · obtain ⟨j,hj⟩ := hv.past
    have hj₀ : j ≤ 0 := by by_contra! h; linarith [hv.strict h]
    refine ⟨j,?_⟩
    simp only [kernelTimes,extendT,ite_eq_left hj₀,ite_eq_left le_rfl,sub_self]
    linarith

private theorem residualWordCoefficient_eq_past (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (ht : OpenCuts (kernelTimes v t)) :
    let b := past (kernelLabels x u) (m:ℤ)
    let v' := kernelTimes v t
    residualWordCoefficient k C x v I J u t =
      Real.exp (C.logZ b 0 m v') * entry
        (match k with | .even => R C b v' m 0 | .odd => S C b v' m 0) m I J := by
  dsimp only
  let b := kernelLabels x u
  let w := kernelTimes v t
  have hb : Tame b := tame_kernelLabels x u
  have hp := tame_past hb (m:ℤ)
  have hh : SameCuts C (m:ℤ) b (past b (m:ℤ)) w w :=
    sameCuts C ht hb hp (fun i hi => (congrArg b (min_eq_left hi)).symm) (fun _ _ => rfl)
      (fun i hi => by simp only [past,min_eq_right hi.le,min_eq_right (show (m:ℤ) ≤ i+1 by omega)])
  unfold residualWordCoefficient residualWordForm
  dsimp only
  change Real.exp (C.logZ b 0 m w) * _ = Real.exp (C.logZ (past b m) 0 m w) * _
  rw [hh.logZ 0 m le_rfl (by positivity) le_rfl]
  cases k with
  | even => rw [hh.R_eq hb hp m le_rfl (by simp)]
  | odd => rw [hh.S_eq hb hp m le_rfl (by simp)]

variable {X : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem groupValue_endpoint_eq_prod (g : List (HaarLabel G)) :
    HaarLabel.groupValue (endpoint g) = (g.map HaarLabel.groupValue).prod := by
  induction g with
  | nil => simp [endpoint]
  | cons g gs ih => simp only [endpoint,HaarLabel.groupValue_mul,List.map_cons,List.prod_cons,ih]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
private theorem kernelLabels_pos_eq_wordPrefix (x : History G) (u : Fin (m+1) → HaarLabel G) (i : Fin m) :
    kernelLabels x u (pos i) = wordPrefix u ⟨i.val+1,by omega⟩ := by
  have hk : 0 < pos i := by unfold pos; positivity
  have hpos : (pos i).toNat = i.val+1 := by unfold pos; omega
  unfold kernelLabels extendB wordPrefix groupEndpoint walk
  rw [ite_eq_right hk.not_ge,hpos,groupValue_endpoint_eq_prod,List.map_ofFn]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn,min_eq_left (show i.val+1 ≤ m+1 by omega)]
  · intro j h₁ h₂
    simp only [List.getElem_take,List.getElem_ofFn,Function.comp_def]
    have he (j : Fin (m+1)) :
        (Fin.cons (α := fun _ => G) (HaarLabel.groupValue (u 0)) (fun i => HaarLabel.groupValue (u i.succ))) j =
          HaarLabel.groupValue (u j) := by
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    exact he _

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem residualWordCoefficient_eq_of_labelKey {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (k : ResidualKind) (x : History G) (v : ℤ → ℝ) (I J : Finset ℤ)
    {l : ℕ} (initial : Fin (l+1) → X) {u u' : Fin (m+1) → HaarLabel G}
    (h : labelKey o initial u = labelKey o initial u') (t : Fin m → NNReal)
    (ht : OpenCuts (kernelTimes v t)) :
    residualWordCoefficient k C x v I J u t = residualWordCoefficient k C x v I J u' t := by
  let b := past (kernelLabels x u) m
  let b' := past (kernelLabels x u') m
  have hb := tame_past (tame_kernelLabels x u) (m:ℤ)
  have hb' := tame_past (tame_kernelLabels x u') (m:ℤ)
  have hp : ∀ i, b i • o = b' i • o := by
    intro i
    let j := min i (m:ℤ)
    have hj : j ≤ (m:ℤ) := min_le_right _ _
    change kernelLabels x u j • o = kernelLabels x u' j • o
    by_cases hj₀ : j ≤ 0
    · simp only [kernelLabels,extendB,ite_eq_left hj₀]
    · let a : Fin m := ⟨(j-1).toNat,by omega⟩
      have ha : pos a = j := by dsimp only [pos,a]; omega
      rw [← ha,kernelLabels_pos_eq_wordPrefix,kernelLabels_pos_eq_wordPrefix]
      exact congrFun (congrArg Prod.fst h) a
  rw [residualWordCoefficient_eq_past k C x v I J u t ht,
    residualWordCoefficient_eq_past k C x v I J u' t ht]
  rw [hC.logZ hb hb' hp]
  cases k with
  | even => rw [hC.R hb hb' hp]
  | odd => rw [hC.S hb hb' hp]

theorem ae_residualWordCoefficient_eq_on_labelBlock [TopologicalSpace X] [ContinuousSMul G X]
    [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
    {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (k : ResidualKind)
    (x : History G) (v : ℤ → ℝ) (hv : OpenCuts v) (I J : Finset ℤ)
    {l : ℕ} (initial : Fin (l+1) → X) (key : LabelKey X m l)
    {u₀ : Fin (m+1) → HaarLabel G} (hu₀ : u₀ ∈ labelBlock o initial key)
    (ν : Measure (Fin (m+1) → HaarLabel G)) [SigmaFinite ν] :
    ∀ᵐ z ∂(ν.restrict (labelBlock o initial key)).prod (durationMeasure m 9),
      residualWordCoefficient k C x v I J z.1 z.2 = residualWordCoefficient k C x v I J u₀ z.2 := by
  have hblock := measurableSet_labelBlock (G := G) o initial key
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hblock),
    Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_positive m 9),
    Measure.quasiMeasurePreserving_snd.ae (ae_durationMeasure_sum_le m (by norm_num : (0:ℝ) ≤ 9))] with z hz hp hT
  change z.1 ∈ labelBlock o initial key at hz
  have he : labelKey o initial z.1 = labelKey o initial u₀ :=
    (mem_singleton_iff.mp hz).trans (mem_singleton_iff.mp hu₀).symm
  exact residualWordCoefficient_eq_of_labelKey hC k x v I J initial he z.2 (openCuts_kernelTimes v hv z.2 hp hT)

end Bost.LocallyCompact.HaarWords
