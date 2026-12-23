module

public import Bost.Lafforgue.Poincare.BoundsGeo

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem sch_continuous_wedge1 (k : ℕ) :
    Continuous fun p : (V →L[ℝ] ℝ) × Alt V k => wedge1 p.1 p.2 :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).continuous.comp
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := V) (F := Alt V k)).continuous

omit [FiniteDimensional ℝ V] in
theorem sch_continuous_curryComp (k : ℕ) :
    Continuous fun p : Alt V (k + 1) × V × (V →L[ℝ] V) =>
      (p.1.curryLeft p.2.1).compContinuousLinearMap p.2.2 := by
  have h1 : Continuous fun p : Alt V (k + 1) × V × (V →L[ℝ] V) =>
      ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℂ) (n := k) p.1 p.2.1 :=
    ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℂ) (n := k)).continuous.comp
      continuous_fst).clm_apply (continuous_fst.comp continuous_snd)
  have h2 := ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ) (E := V)
    (F := V) (G := ℂ) (ι := Fin k)).comp (continuous_snd.comp continuous_snd)).clm_apply h1
  exact h2.congr fun p => rfl

omit [FiniteDimensional ℝ V] in
theorem sch_continuous_constOfIsEmpty :
    Continuous fun c : ℂ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := V) (ι := Fin 0) (F := ℂ)).continuous

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem sch_sm_schG {α : Type} [MeasurableSpace α] (ω : α → TForm V)
    (hω : ∀ k, StronglyMeasurable fun p : α × V => ω p.1 k p.2) (k : ℕ) :
    StronglyMeasurable fun q : α × V × ℝ × V => C.schG (ω q.1) k q.2.1 q.2.2.1 q.2.2.2 := by
  have hA : StronglyMeasurable fun q : α × V × ℝ × V =>
      ω q.1 (k + 1) (C.geod q.2.1 q.2.2.1 q.2.2.2) :=
    (hω (k + 1)).comp_measurable
      (measurable_fst.prodMk (C.sch_continuous_geod.measurable.comp measurable_snd))
  have hv : StronglyMeasurable fun q : α × V × ℝ × V =>
      fderiv ℝ (fun s => C.geod q.2.1 s q.2.2.2) q.2.2.1 1 :=
    (C.sch_continuous_fderiv_geod_t.clm_apply continuous_const).stronglyMeasurable.comp_measurable
      measurable_snd
  have hL : StronglyMeasurable fun q : α × V × ℝ × V =>
      fderiv ℝ (fun y => C.geod q.2.1 q.2.2.1 y) q.2.2.2 :=
    C.sch_continuous_fderiv_geod_x.stronglyMeasurable.comp_measurable measurable_snd
  have h := (sch_continuous_curryComp k).comp_stronglyMeasurable (hA.prodMk (hv.prodMk hL))
  exact h

theorem sch_sm_radialAt {α : Type} [MeasurableSpace α] (ω : α → TForm V)
    (hω : ∀ k, StronglyMeasurable fun p : α × V => ω p.1 k p.2) (k : ℕ) :
    StronglyMeasurable fun q : α × V × V => C.radialAt q.2.1 (ω q.1) k q.2.2 := by
  have heq : (fun q : α × V × V => C.radialAt q.2.1 (ω q.1) k q.2.2) =
      fun q => ∫ t in Ioc (0 : ℝ) 1, C.schG (ω q.1) k q.2.1 t q.2.2 :=
    funext fun q => C.sch_radialAt_eq _ _ _ _
  rw [heq]
  have hm : Measurable fun r : (α × V × V) × ℝ => (r.1.1, r.1.2.1, r.2, r.1.2.2) :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))
  have h := (C.sch_sm_schG ω hω k).comp_measurable hm
  exact h.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))

theorem sch_sm_avgHom {α : Type} [MeasurableSpace α] (ω : α → TForm V)
    (hω : ∀ k, StronglyMeasurable fun p : α × V => ω p.1 k p.2) (k : ℕ) :
    StronglyMeasurable fun q : α × V × V => C.avgHom q.2.1 (ω q.1) k q.2.2 := by
  have hm1 : Measurable fun r : (α × V × V) × V => (r.1.1, r.2, r.1.2.2) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)
  have hr := (C.sch_sm_radialAt ω hω k).comp_measurable hm1
  have hm2 : Measurable fun r : (α × V × V) × V => (r.1.2.1, r.2) :=
    measurable_fst.snd.fst.prodMk measurable_snd
  have ht := C.sch_continuous_tauW.stronglyMeasurable.comp_measurable hm2
  have h := (ht.smul hr).integral_prod_right' (ν := C.vol)
  exact h

theorem sch_sm_epsAt {α : Type} [MeasurableSpace α] (ω : α → TForm V)
    (hω : ∀ k, StronglyMeasurable fun p : α × V => ω p.1 k p.2) :
    StronglyMeasurable fun q : α × V => C.epsAt q.2 (ω q.1) := by
  have hm1 : Measurable fun r : (α × V) × V => (r.1.1, r.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have he := (continuous_eval_const (Fin.elim0 : Fin 0 → V)).comp_stronglyMeasurable
    ((hω 0).comp_measurable hm1)
  have hm2 : Measurable fun r : (α × V) × V => (r.1.2, r.2) :=
    measurable_fst.snd.prodMk measurable_snd
  have ht := C.sch_continuous_tauW.stronglyMeasurable.comp_measurable hm2
  have h := (ht.smul he).integral_prod_right' (ν := C.vol)
  exact h

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem sch_measurable_init (j : ℕ) :
    Measurable fun a : Fin (j + 1 + 1) → V => Fin.init a :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem sch_sm_chain (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (j k : ℕ) :
    StronglyMeasurable fun p : (Fin (j + 1) → V) × V => C.chain j p.1 ω k p.2 := by
  induction j generalizing k with
  | zero =>
    have h := C.sch_sm_avgHom (fun _ : Fin (0 + 1) → V => ω)
      (fun k => (hω k).comp_measurable measurable_snd) k
    have hm : Measurable fun p : (Fin (0 + 1) → V) × V => (p.1, p.1 0, p.2) :=
      measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
    have h2 := h.comp_measurable hm
    exact h2
  | succ j ih =>
    have hm1 : Measurable fun p : (Fin (j + 1 + 1) → V) × V => (Fin.init p.1, p.2) :=
      ((sch_measurable_init j).comp measurable_fst).prodMk measurable_snd
    have h := C.sch_sm_avgHom (fun a : Fin (j + 1 + 1) → V => C.chain j (Fin.init a) ω)
      (fun k => (ih k).comp_measurable hm1) k
    have hm : Measurable fun p : (Fin (j + 1 + 1) → V) × V => (p.1, p.1 (Fin.last (j + 1)), p.2) :=
      measurable_fst.prodMk
        (((measurable_pi_apply (Fin.last (j + 1))).comp measurable_fst).prodMk measurable_snd)
    have h2 := h.comp_measurable hm
    exact h2

theorem sch_sm_wedges (j : ℕ) {α : Type} [MeasurableSpace α] (xsf : α → Fin (j + 1) → V)
    (hxsf : Measurable xsf) (η : α → TForm V)
    (hη : ∀ k, StronglyMeasurable fun p : α × V => η p.1 k p.2) (k : ℕ) :
    StronglyMeasurable fun p : α × V => C.wedges j (xsf p.1) (η p.1) k p.2 := by
  induction j generalizing η k with
  | zero => exact hη k
  | succ j ih =>
    have hη' : ∀ k, StronglyMeasurable fun p : α × V =>
        TForm.wedge (C.dtau (xsf p.1 (Fin.last (j + 1)))) (η p.1) k p.2 := by
      intro k
      cases k with
      | zero => exact (stronglyMeasurable_const : StronglyMeasurable fun _ : α × V => (0 : Alt V 0))
      | succ k =>
        have hm : Measurable fun p : α × V => (xsf p.1 (Fin.last (j + 1)), p.2) :=
          (((measurable_pi_apply (Fin.last (j + 1))).comp hxsf).comp measurable_fst).prodMk
            measurable_snd
        have hd := C.sch_continuous_dtau.stronglyMeasurable.comp_measurable hm
        have h := (sch_continuous_wedge1 k).comp_stronglyMeasurable (hd.prodMk (hη k))
        exact h
    have h := ih (fun a => Fin.init (xsf a)) ((sch_measurable_init j).comp hxsf)
      (fun a => TForm.wedge (C.dtau (xsf a (Fin.last (j + 1)))) (η a)) hη' k
    exact h

theorem sch_sm_tauW0 (j : ℕ) :
    StronglyMeasurable fun p : (Fin (j + 1) → V) × V => C.tauW (p.1 0) p.2 := by
  have hm : Measurable fun p : (Fin (j + 1) → V) × V => (p.1 0, p.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have h := C.sch_continuous_tauW.stronglyMeasurable.comp_measurable hm
  exact h

theorem sch_sm_termK (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (j k : ℕ) :
    StronglyMeasurable fun p : (Fin (j + 1) → V) × V => C.termK j p.1 ω k p.2 := by
  have hw := C.sch_sm_wedges j (fun a => a) measurable_id (fun a => C.chain j a ω)
    (fun k => C.sch_sm_chain ω hω j k) k
  have h := (C.sch_sm_tauW0 j).smul hw
  exact h

omit [BorelSpace V] in
theorem sch_sm_constForm {α : Type} [MeasurableSpace α] (c : α → ℂ) (hc : StronglyMeasurable c)
    (k : ℕ) : StronglyMeasurable fun p : α × V => constForm (c p.1) k p.2 := by
  cases k with
  | zero =>
    have hc' : StronglyMeasurable fun p : α × V => c p.1 := hc.comp_measurable measurable_fst
    have h := (sch_continuous_constOfIsEmpty (V := V)).comp_stronglyMeasurable hc'
    exact h
  | succ k => exact (stronglyMeasurable_const : StronglyMeasurable fun _ : α × V => (0 : Alt V (k + 1)))

theorem sch_sm_termE (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (j k : ℕ) :
    StronglyMeasurable fun p : (Fin (j + 1) → V) × V => C.termE j p.1 ω k p.2 := by
  cases j with
  | zero =>
    have hm : Measurable fun a : Fin (0 + 1) → V => (a, a 0) :=
      measurable_id.prodMk (measurable_pi_apply 0)
    have he := (C.sch_sm_epsAt (fun _ : Fin (0 + 1) → V => ω)
      (fun k => (hω k).comp_measurable measurable_snd)).comp_measurable hm
    have h := (C.sch_sm_tauW0 0).smul (sch_sm_constForm _ he k)
    exact h
  | succ j =>
    have hm1 : Measurable fun p : (Fin (j + 1 + 1) → V) × V => (Fin.init p.1, p.2) :=
      ((sch_measurable_init j).comp measurable_fst).prodMk measurable_snd
    have hm : Measurable fun a : Fin (j + 1 + 1) → V => (a, a (Fin.last (j + 1))) :=
      measurable_id.prodMk (measurable_pi_apply (Fin.last (j + 1)))
    have he := (C.sch_sm_epsAt (fun a : Fin (j + 1 + 1) → V => C.chain j (Fin.init a) ω)
      (fun k => (C.sch_sm_chain ω hω j k).comp_measurable hm1)).comp_measurable hm
    have hw := C.sch_sm_wedges (j + 1) (fun a => a) measurable_id
      (fun a => constForm (C.epsAt (a (Fin.last (j + 1))) (C.chain j (Fin.init a) ω)))
      (sch_sm_constForm _ he) k
    have h := (C.sch_sm_tauW0 (j + 1)).smul hw
    exact h

theorem sch_sm_Kloc (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (k : ℕ) :
    StronglyMeasurable (C.Kloc ω k) := by
  have h : C.Kloc ω k = fun y => ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ((-1 : ℝ) ^ j) • ∫ xs, C.termK j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := rfl
  rw [h]
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  have h1 := ((C.sch_sm_termK ω hω j k).comp_measurable measurable_swap).integral_prod_right'
    (ν := Measure.pi fun _ : Fin (j + 1) => C.vol)
  exact h1.const_smul ((-1 : ℝ) ^ j)

theorem sch_sm_Eloc (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (k : ℕ) :
    StronglyMeasurable (C.Eloc ω k) := by
  have h : C.Eloc ω k = fun y => ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := rfl
  rw [h]
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  have h1 := ((C.sch_sm_termE ω hω j k).comp_measurable measurable_swap).integral_prod_right'
    (ν := Measure.pi fun _ : Fin (j + 1) => C.vol)
  exact h1

theorem sch_sm_unfrm {f : V → Lam V} (hf : StronglyMeasurable f) (k : ℕ) :
    StronglyMeasurable (C.unfrm f k) := by
  by_cases hk : k < Module.finrank ℝ V + 1
  · have hsymm : Continuous fun x : Fib V k => ((toFib V k).symm x : Alt V k) :=
      LinearMap.continuous_of_finiteDimensional (toFib V k).symm.toLinearMap
    have hproj : Continuous fun x : Lam V => (WithLp.ofLp x ⟨k, hk⟩ : Fib V k) :=
      (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
    have hc : Continuous fun q : Lam V × V =>
        ((toFib V k).symm (WithLp.ofLp q.1 ⟨k, hk⟩)).compContinuousLinearMap
          (C.frame q.2 : V →L[ℝ] V) :=
      ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ) (E := V)
        (F := V) (G := ℂ) (ι := Fin k)).comp (C.sch_continuous_frame.comp continuous_snd)).clm_apply
        ((hsymm.comp hproj).comp continuous_fst)
    have h := hc.comp_stronglyMeasurable (hf.prodMk stronglyMeasurable_id)
    have he : C.unfrm f k = fun A => ((toFib V k).symm (WithLp.ofLp (f A) ⟨k, hk⟩)).compContinuousLinearMap
        (C.frame A : V →L[ℝ] V) := by
      funext A
      simp only [unfrm, hk, ↓reduceDIte]
    rw [he]
    exact h
  · have he : C.unfrm f k = 0 := by
      funext A
      simp [unfrm, hk]
    rw [he]
    exact stronglyMeasurable_const

theorem sch_sm_frm {k : ℕ} {η : V → Alt V k} (hη : StronglyMeasurable η) :
    StronglyMeasurable (C.frm η) := by
  have : FiniteDimensional ℂ (Alt V k) := LinearEquiv.finiteDimensional (toFib V k).symm
  have hto : Continuous fun a : Alt V k => (toFib V k a : Fib V k) :=
    LinearMap.continuous_of_finiteDimensional (toFib V k).toLinearMap
  have hc : Continuous fun q : Alt V k × V =>
      toFib V k (q.1.compContinuousLinearMap ((C.frame q.2).symm : V →L[ℝ] V)) :=
    hto.comp (((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ) (E := V)
      (F := V) (G := ℂ) (ι := Fin k)).comp (C.sch_continuous_frame_symm.comp continuous_snd)).clm_apply
      continuous_fst)
  exact hc.comp_stronglyMeasurable (hη.prodMk stronglyMeasurable_id)

theorem sch_sm_frmT {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k)) :
    StronglyMeasurable (C.frmT ω) := by
  have he : C.frmT ω = fun A => ∑ k : Fin (Module.finrank ℝ V + 1),
      WithLp.toLp 2 (Pi.single k (C.frm (ω k) A) : (k : Fin (Module.finrank ℝ V + 1)) → Fib V k) := by
    funext A
    simp only [frmT]
    rw [← WithLp.toLp_sum]
    congr 1
    exact (Finset.univ_sum_single _).symm
  rw [he]
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_single k)).comp_stronglyMeasurable
    (C.sch_sm_frm (hω k))

end Chart

end Bost.Lafforgue
