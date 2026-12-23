module

public import Bost.Lafforgue.Poincare.EquivariantKernelChainSchur

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def chainFrom (H : V → TForm V) : (j : ℕ) → (Fin (j + 1) → V) → TForm V
  | 0, xs => H (xs 0)
  | j+1, xs => C.avgHom (xs (Fin.last (j+1))) (chainFrom H j (Fin.init xs))

noncomputable def termKFrom (H : V → TForm V) (j : ℕ) (xs : Fin (j+1) → V) : TForm V :=
  TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chainFrom H j xs))

noncomputable def KlocFrom (H : V → TForm V) : TForm V := fun k y =>
  ∑ j ∈ Finset.range (Module.finrank ℝ V+1), ((-1:ℝ)^j) •
    ∫ xs, C.termKFrom H j xs k y ∂(Measure.pi fun _ : Fin (j+1) => C.vol)

theorem chainFrom_avgHom (ω : TForm V) (j : ℕ) (xs : Fin (j+1) → V) :
    C.chainFrom (fun x => C.avgHom x ω) j xs = C.chain j xs ω := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [chainFrom,chain, Function.comp_apply, ih]

theorem KlocFrom_avgHom (ω : TForm V) : C.KlocFrom (fun x => C.avgHom x ω) = C.Kloc ω := by
  funext k y
  change (∑ j ∈ Finset.range (Module.finrank ℝ V+1), ((-1:ℝ)^j) • ∫ xs, C.termKFrom (fun x => C.avgHom x ω) j xs k y ∂(Measure.pi fun _ : Fin (j+1) => C.vol)) = _
  rw [Kloc]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply integral_congr_ae
  refine .of_forall fun xs => ?_
  change TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chainFrom (fun x => C.avgHom x ω) j xs)) k y =
    TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain j xs ω)) k y
  rw [C.chainFrom_avgHom]

theorem chainFrom_measurable (H : V → TForm V) (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (j k : ℕ) : StronglyMeasurable fun q : (Fin (j+1) → V) × V => C.chainFrom H j q.1 k q.2 := by
  induction j generalizing k with
  | zero =>
    have hm : Measurable fun q : (Fin (0+1) → V) × V => (q.1 0,q.2) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
    simpa only [Function.comp_def,chainFrom] using (hH k).comp_measurable hm
  | succ j ih =>
    have hm1 : Measurable fun p : (Fin (j+1+1) → V) × V => (Fin.init p.1,p.2) :=
      ((sch_measurable_init j).comp measurable_fst).prodMk measurable_snd
    have h := C.sch_sm_avgHom (fun a : Fin (j+1+1) → V => C.chainFrom H j (Fin.init a))
      (fun k => (ih k).comp_measurable hm1) k
    have hm : Measurable fun q : (Fin (j+1+1) → V) × V => (q.1,q.1 (Fin.last (j+1)),q.2) :=
      measurable_fst.prodMk (((measurable_pi_apply (Fin.last (j+1))).comp measurable_fst).prodMk measurable_snd)
    simpa only [Function.comp_def,chainFrom] using h.comp_measurable hm

theorem termKFrom_measurable (H : V → TForm V) (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (j k : ℕ) : StronglyMeasurable fun q : (Fin (j+1) → V) × V => C.termKFrom H j q.1 k q.2 :=
  (C.sch_sm_tauW0 j).smul (C.sch_sm_wedges j (fun a => a) measurable_id (fun a => C.chainFrom H j a)
    (C.chainFrom_measurable H hH j) k)

theorem KlocFrom_measurable (H : V → TForm V) (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (k : ℕ) : StronglyMeasurable (C.KlocFrom H k) := by
  change StronglyMeasurable (fun y => ∑ j ∈ Finset.range (Module.finrank ℝ V+1), ((-1:ℝ)^j) •
    ∫ xs, C.termKFrom H j xs k y ∂(Measure.pi fun _ : Fin (j+1) => C.vol))
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (((C.termKFrom_measurable H hH j k).comp_measurable measurable_swap).integral_prod_right'
    (ν := Measure.pi fun _ : Fin (j+1) => C.vol)).const_smul ((-1:ℝ)^j)

theorem avgHomSet_measurable (T : Set ℝ) (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (k : ℕ) :
    StronglyMeasurable fun q : V × V => C.avgHomSet T q.1 ω k q.2 := by
  have hw : ∀ k, StronglyMeasurable (fun p : Unit × V => ω k p.2) := fun k => (hω k).comp_measurable measurable_snd
  have h := C.sch_sm_avgHomSet T (fun _ : Unit => ω) hw k
  have hm : Measurable fun q : V × V => ((),q) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using h.comp_measurable hm

theorem avgHom_param_measurable (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (k : ℕ) :
    StronglyMeasurable fun q : V × V => C.avgHom q.1 ω k q.2 := by
  have hw : ∀ k, StronglyMeasurable (fun p : Unit × V => ω k p.2) := fun k => (hω k).comp_measurable measurable_snd
  have h := C.sch_sm_avgHom (fun _ : Unit => ω) hw k
  have hm : Measurable fun q : V × V => ((),q) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using h.comp_measurable hm

theorem schPSet_le {T : Set ℝ} (hTs : T ⊆ Ioc (0:ℝ) 1) (x : V) (F : V → ℝ≥0∞) (y : V) :
    C.schPSet T x F y ≤ C.schP x F y := by
  unfold schPSet schP
  exact lintegral_mono fun u => mul_le_mul_right (lintegral_mono_set hTs) _

theorem schChainSet_le {T : Set ℝ} (hTs : T ⊆ Ioc (0:ℝ) 1) (j : ℕ) (xs : Fin (j+1) → V) (F : V → ℝ≥0∞) (y : V) :
    C.schChainSet T j xs F y ≤ C.schChain C.schP j xs F y := by
  induction j generalizing y with
  | zero => exact C.schPSet_le hTs _ _ _
  | succ j ih => exact C.sch_fr_P_mono _ (ih (Fin.init xs)) _

theorem schTSet_le {T : Set ℝ} (hTs : T ⊆ Ioc (0:ℝ) 1) (j : ℕ) (F : V → ℝ≥0∞) (y : V) :
    C.schTSet T j F y ≤ C.schT C.schP j F y :=
  lintegral_mono fun xs => Set.indicator_mono (fun xs => C.schChainSet_le hTs j xs F y) xs

theorem schNrm_chainFromSet {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1)
    (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (j : ℕ) (xs : Fin (j+1) → V) (y : V) :
    C.schNrm (C.chainFrom (fun x => C.avgHomSet T x ω) j xs) y ≤
      (Module.finrank ℝ V + 1 : ℝ≥0∞)^(j+1) * C.schChainSet T j xs (C.schNrm ω) y := by
  induction j generalizing y with
  | zero => simpa [chainFrom, schChainSet] using C.avgHomSet_nrm_bound hT hTs (xs 0) ω hω y
  | succ j ih =>
    let N := (Module.finrank ℝ V + 1 : ℝ≥0∞)
    have hN : N^(j+1) ≠ ∞ := ENNReal.pow_ne_top (by simp [N])
    change C.schNrm (C.avgHom (xs (Fin.last (j+1))) (C.chainFrom _ j (Fin.init xs))) y ≤ _
    calc _ ≤ N * C.schP (xs (Fin.last (j+1))) (C.schNrm (C.chainFrom _ j (Fin.init xs))) y := C.sch_nrm_avgHom _ _ _
      _ ≤ N * C.schP (xs (Fin.last (j+1))) (fun z => N^(j+1)*C.schChainSet T j (Fin.init xs) (C.schNrm ω) z) y :=
        mul_le_mul_right (C.sch_fr_P_mono _ (ih (Fin.init xs)) _) _
      _ = _ := by rw [C.sch_fr_P_const_mul _ hN]; simp only [schChainSet]; dsimp [N]; ring

theorem schLocal_chainFromSet {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1)
    (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (hωl : C.SchLocal (C.schNrm ω)) (j : ℕ) (xs : Fin (j+1) → V) :
    C.SchLocal (C.schNrm (C.chainFrom (fun x => C.avgHomSet T x ω) j xs)) := by
  intro c R
  have hN : (Module.finrank ℝ V+1 : ℝ≥0∞)^(j+1) ≠ ∞ := ENNReal.pow_ne_top (by simp)
  refine (lintegral_mono (fun y => (C.schNrm_chainFromSet hT hTs ω hω j xs y).trans
    (mul_le_mul_right (C.schChainSet_le hTs j xs (C.schNrm ω) y) _))).trans_lt ?_
  rw [lintegral_const_mul' _ _ hN]
  exact ENNReal.mul_lt_top hN.lt_top (C.sch_local_chain (C.sch_measurable_nrm hω) hωl j xs c R)

theorem chainFrom_split {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {ω : TForm V}
    (hω : ∀ k, StronglyMeasurable (ω k)) (hωl : C.SchLocal (C.schNrm ω)) (j : ℕ) (xs : Fin (j+1) → V) :
    ∀ᵐ y ∂C.vol, ∀ k, C.chain j xs ω k y = C.chainFrom (fun x => C.avgHomSet (Ioc 0 b) x ω) j xs k y +
      C.chainFrom (fun x => C.avgHomSet (Ioc b 1) x ω) j xs k y := by
  have h1 : Ioc (0:ℝ) b ⊆ Ioc 0 1 := fun t ht => ⟨ht.1,ht.2.trans hb'⟩
  have h2 : Ioc b 1 ⊆ Ioc 0 1 := fun t ht => ⟨hb.trans_lt ht.1,ht.2⟩
  induction j with
  | zero =>
    filter_upwards [C.sch_chain_ae_lt_top (C.sch_measurable_nrm hω) hωl 0 xs] with y hy
    exact fun k => C.avgHom_split hb hb' hω (xs 0) y k hy
  | succ j ih =>
    let A := C.chainFrom (fun x => C.avgHomSet (Ioc 0 b) x ω) j (Fin.init xs)
    let B := C.chainFrom (fun x => C.avgHomSet (Ioc b 1) x ω) j (Fin.init xs)
    have hA : ∀ k, StronglyMeasurable (A k) := fun k => (C.chainFrom_measurable _ (C.avgHomSet_measurable _ ω hω) j k).comp_measurable (measurable_const.prodMk measurable_id)
    have hB : ∀ k, StronglyMeasurable (B k) := fun k => (C.chainFrom_measurable _ (C.avgHomSet_measurable _ ω hω) j k).comp_measurable (measurable_const.prodMk measurable_id)
    have hAl : C.SchLocal (C.schNrm A) := C.schLocal_chainFromSet measurableSet_Ioc h1 ω hω hωl j _
    have hBl : C.SchLocal (C.schNrm B) := C.schLocal_chainFromSet measurableSet_Ioc h2 ω hω hωl j _
    simp only [chain,Function.comp_apply,chainFrom]
    rw [C.sch_avgHom_congr (ih (Fin.init xs))]
    filter_upwards [C.sch_chain_ae_lt_top (C.sch_measurable_nrm hA) hAl 0 (fun _ => xs (Fin.last (j+1))),
      C.sch_chain_ae_lt_top (C.sch_measurable_nrm hB) hBl 0 (fun _ => xs (Fin.last (j+1)))] with y hy hy'
    exact fun k => C.sch_avgHom_add_at hA hB _ y hy hy' k

end Chart

end Bost.Lafforgue
