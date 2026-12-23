module

public import Bost.Lafforgue.Poincare.Prop336
public import Bost.Lafforgue.Poincare.GraphCutoff
public import Bost.Lafforgue.Poincare.Weil

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem ehat_smul_aux {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx0 : x.2.1 = 0) (bx : C.wLp s p)
    (hbx : (bx : C.Amb) = (x.2.2 : C.Amb) - x.1.1 • C.oneAmb) (hx : (x.1.2, bx) ∈ C.Edom s p) :
    (c • x).2.1 = 0 ∧ ∃ b : C.wLp s p, (b : C.Amb) = ((c • x).2.2 : C.Amb) - (c • x).1.1 • C.oneAmb ∧
      ((c • x).1.2, b) ∈ C.Edom s p := by
  refine ⟨by simp [hx0], c • bx, ?_, (C.Edom s p).smul_mem c hx⟩
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [C.amb_coe_smul, C.amb_coe_smul, hbx, C.amb_smul_sub, C.amb_smul_smul]

noncomputable def Ehat (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p)) where
  carrier := {x | x.2.1 = 0 ∧ ∃ b : C.wLp s p, (b : C.Amb) = (x.2.2 : C.Amb) - x.1.1 • C.oneAmb ∧
    (x.1.2, b) ∈ C.Edom s p}
  add_mem' := by
    rintro x y ⟨hx0, bx, hbx, hx⟩ ⟨hy0, cy, hcy, hy⟩
    refine ⟨by simp [hx0, hy0], bx + cy, ?_, (C.Edom s p).add_mem hx hy⟩
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    rw [hbx, hcy, C.amb_add_smul]
    abel
  zero_mem' := ⟨rfl, 0, by simp [C.amb_zero_smul], by exact (C.Edom s p).zero_mem⟩
  smul_mem' := by
    rintro c x ⟨hx0, bx, hbx, hx⟩
    exact C.ehat_smul_aux c x hx0 bx hbx hx

noncomputable def oneW {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) : C.wLp s p :=
  ⟨C.oneAmb, C.oneAmb_mem hz⟩

theorem coe_oneW {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) : (C.oneW hz : C.Amb) = C.oneAmb := rfl

theorem mem_Ehat_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) :
    x ∈ C.Ehat s p ↔ x.2.1 = 0 ∧ (x.1.2, x.2.2 - x.1.1 • C.oneW hz) ∈ C.Edom s p := by
  constructor
  · rintro ⟨h0, b, hb, hE⟩
    have hb' : b = x.2.2 - x.1.1 • C.oneW hz := by
      apply Subtype.ext
      rw [Submodule.coe_sub, C.amb_coe_smul, C.coe_oneW]
      exact hb
    exact ⟨h0, hb' ▸ hE⟩
  · rintro ⟨h0, hE⟩
    refine ⟨h0, _, ?_, hE⟩
    simp only [Submodule.coe_sub, C.amb_coe_smul, C.coe_oneW]

theorem isClosed_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    IsClosed (C.Ehat s p : Set ((ℂ × C.wLp s p) × (ℂ × C.wLp s p))) := by
  have hc : Continuous fun x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p) =>
      (x.2.1, (x.1.2, x.2.2 - x.1.1 • C.oneW hz)) :=
    continuous_snd.fst.prodMk
      (continuous_fst.snd.prodMk (continuous_snd.snd.sub
        ((ContinuousLinearMap.toSpanSingleton ℂ (C.oneW hz)).continuous.comp continuous_fst.fst)))
  have hS : IsClosed ({(0 : ℂ)} ×ˢ
      ((C.testGraph s p).topologicalClosure : Set (C.wLp s p × C.wLp s p))) :=
    isClosed_singleton.prod (C.testGraph s p).isClosed_topologicalClosure
  convert hS.preimage hc using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, SetLike.mem_coe]
  exact C.mem_Ehat_iff hz x

theorem mem_Edom_d {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : C.wLp s p}
    (h : (a, b) ∈ C.Edom s p) : (b, 0) ∈ C.Edom s p := by
  let T : (C.wLp s p × C.wLp s p) →L[ℂ] (C.wLp s p × C.wLp s p) :=
    (ContinuousLinearMap.inl ℂ (C.wLp s p) (C.wLp s p)).comp
      (ContinuousLinearMap.snd ℂ (C.wLp s p) (C.wLp s p))
  have hle : C.Edom s p ≤
      (C.Edom s p).comap (T : (C.wLp s p × C.wLp s p) →ₗ[ℂ] (C.wLp s p × C.wLp s p)) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro y ⟨ω, hω, h1, h2⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_ofPred.2 ?_))
      refine ⟨ω.d, GraphCutoff.isTest_d hω, h2, ?_⟩
      show ((0 : C.wLp s p) : C.Amb) = C.ambOf (C.frmT ω.d.d)
      rw [GraphCutoff.d_d fun k => (hω k).1, C.frmT_zero, C.ambOf_zero, Submodule.coe_zero]
    · exact (C.testGraph s p).isClosed_topologicalClosure.preimage T.continuous
  exact hle h

theorem one_mem_Edom {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (C.oneW hz, (0 : C.wLp s p)) ∈ C.Edom s p := by
  have h2 : C.ambOf (C.frmT (constForm (V := V) 1).d) ∈ C.wLp s p := by
    rw [GraphCutoff.d_constForm, C.frmT_zero, C.ambOf_zero]
    exact (C.wLp s p).zero_mem
  have e : (C.oneW hz, (0 : C.wLp s p)) =
      ((⟨_, C.oneAmb_mem hz⟩ : C.wLp s p), (⟨_, h2⟩ : C.wLp s p)) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (0 : C.Amb) = C.ambOf (C.frmT (constForm (V := V) 1).d)
    rw [GraphCutoff.d_constForm, C.frmT_zero, C.ambOf_zero]
  rw [e]
  exact C.smooth_mem_Edom hz.2.1 (constForm 1) (GraphCutoff.smooth_constForm 1) _ h2

theorem Jop_eq {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (c : ℂ) (ω : TForm V)
    (hω : AEStronglyMeasurable (C.frmT ω) C.vol)
    (hζ : AEStronglyMeasurable (C.frmT (C.Jaug (c, ω)).2) C.vol)
    (u : C.wLp s p) (hu : (u : C.Amb) = C.ambOf (C.frmT ω)) :
    (C.Jop s p (c, u)).1 = (C.Jaug (c, ω)).1 ∧
      ((C.Jop s p (c, u)).2 : C.Amb) = C.ambOf (C.frmT (C.Jaug (c, ω)).2) := by
  have h12 := C.Jop_apply hz (c, u)
  have hae : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] C.frmT ω := by
    rw [hu]
    exact C.coeFn_ambOf hω
  have h34 := C.Jraw_congr_ae c hae
  have h5 : C.Jraw (c, C.frmT ω) = ((C.Jaug (c, ω)).1, C.frmT (C.Jaug (c, ω)).2) := by
    simp only [Jraw, C.unfrm_frmT]
  rw [h5] at h34
  refine ⟨h12.1.trans h34.1, h12.2.trans ?_⟩
  exact C.eq_ambOf hζ ((C.coeFn_ambOf (hζ.congr h34.2.symm)).trans h34.2)

theorem smooth_Jaug (c : ℂ) {ω : TForm V} (hω : ω.IsTest) : (C.Jaug (c, ω)).2.Smooth := fun k =>
  ((C.isTest_Kloc ω hω) k).1.add
    (C.smooth_radialAt 0 (C.Eloc ω) (fun j => (C.isTest_Eloc ω hω j).1) k)

theorem Jaug_daug_fst (c : ℂ) {ω : TForm V} (hω : ω.IsTest) :
    (C.Jaug (0, ω.d + constForm c)).1 = c := by
  have h := congrArg Prod.fst (C.Jaug_homotopy c ω hω)
  simpa [daug] using h

theorem frmT_Jaug_daug (c : ℂ) {ω : TForm V} (hω : ω.IsTest) :
    C.frmT (C.Jaug (0, ω.d + constForm c)).2 =
      C.frmT ω - C.frmT (C.Jaug (c, ω)).2.d - (C.Jaug (c, ω)).1 • C.frmT (constForm 1) := by
  have h : (C.Jaug (0, ω.d + constForm c)).2 +
      ((C.Jaug (c, ω)).2.d + constForm (C.Jaug (c, ω)).1) = ω :=
    congrArg Prod.snd (C.Jaug_homotopy c ω hω)
  rw [(eq_sub_of_add_eq h).trans (sub_add_eq_sub_sub _ _ _), C.frmT_sub, C.frmT_sub,
    GraphCutoff.constForm_eq_smul (C.Jaug (c, ω)).1, C.frmT_smul]

private theorem frmT_amb_Jaug_derivative (c : ℂ) (ω : TForm V) (hω : ω.IsTest) :
    C.ambOf (C.frmT ω) - C.ambOf (C.frmT (C.Jaug (0, ω.d+constForm c)).2) -
      (C.Jaug (c,ω)).1 • C.oneAmb = C.ambOf (C.frmT (C.Jaug (c,ω)).2.d) := by
  have hζs := C.smooth_Jaug c hω
  have hF : Continuous (C.frmT ω) := C.continuous_frmT fun k => (hω k).1.continuous
  have hF1 : Continuous (C.frmT (constForm (V := V) 1)) :=
    C.continuous_frmT fun k => (GraphCutoff.smooth_constForm 1 k).continuous
  have hZd := C.continuous_frmT (continuous_d hζs)
  have hZ1eq := C.frmT_Jaug_daug c hω
  have hZ1 : Continuous (C.frmT (C.Jaug (0,ω.d+constForm c)).2) := by
    rw [hZ1eq]
    exact (hF.sub hZd).sub (continuous_const.smul hF1)
  have he : C.frmT (C.Jaug (c,ω)).2.d = C.frmT ω-C.frmT (C.Jaug (0,ω.d+constForm c)).2-
      (C.Jaug (c,ω)).1 • C.frmT (constForm 1) := by
    rw [hZ1eq]
    abel
  rw [he,C.ambOf_sub (hF.sub hZ1).aestronglyMeasurable
    (hF1.aestronglyMeasurable.const_smul _),C.ambOf_sub hF.aestronglyMeasurable hZ1.aestronglyMeasurable,
    C.ambOf_smul _ hF1.aestronglyMeasurable]
  rfl

private theorem Jaug_values_mem_Edom {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (c : ℂ)
    (ω : TForm V) (hω : ω.IsTest) (u : C.wLp s p) (j k : ℂ × C.wLp s p)
    (hu : (u : C.Amb) = C.ambOf (C.frmT ω))
    (hj : j.1 = (C.Jaug (c,ω)).1 ∧ (j.2 : C.Amb) = C.ambOf (C.frmT (C.Jaug (c,ω)).2))
    (hk : (k.2 : C.Amb) = C.ambOf (C.frmT (C.Jaug (0,ω.d+constForm c)).2)) :
    (j.2,u-k.2-j.1 • C.oneW hz) ∈ C.Edom s p := by
  let L := u-k.2-j.1 • C.oneW hz
  have hYa : (L : C.Amb) =
      C.ambOf (C.frmT ω)-C.ambOf (C.frmT (C.Jaug (0,ω.d+constForm c)).2)-
        (C.Jaug (c,ω)).1 • C.oneAmb := by
    change (↑(u-k.2-j.1 • C.oneW hz) : C.Amb) = _
    rw [Submodule.coe_sub,Submodule.coe_sub,C.amb_coe_smul,C.coe_oneW]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) hu hk) (congrArg (· • C.oneAmb) hj.1)
  have hY := hYa.trans (C.frmT_amb_Jaug_derivative c ω hω)
  have hmem₁ : C.ambOf (C.frmT (C.Jaug (c,ω)).2) ∈ C.wLp s p := hj.2 ▸ j.2.property
  have hmem₂ : C.ambOf (C.frmT (C.Jaug (c,ω)).2.d) ∈ C.wLp s p := hY ▸ L.property
  have e : (j.2,L) = ((⟨_,hmem₁⟩ : C.wLp s p),(⟨_,hmem₂⟩ : C.wLp s p)) :=
    Prod.ext (Subtype.ext hj.2) (Subtype.ext hY)
  exact e.symm ▸ C.smooth_mem_Edom hz.2.1 _ (C.smooth_Jaug c hω) hmem₁ hmem₂

private theorem Jaug_daug_continuous (c : ℂ) (ω : TForm V) (hω : ω.IsTest) :
    Continuous (C.frmT (C.Jaug (0,ω.d+constForm c)).2) := by
  rw [C.frmT_Jaug_daug c hω]
  have hF := C.continuous_frmT (fun k => (hω k).1.continuous)
  have hZd := C.continuous_frmT (continuous_d (C.smooth_Jaug c hω))
  have hF1 := C.continuous_frmT (fun k => (GraphCutoff.smooth_constForm (V := V) 1 k).continuous)
  exact (hF.sub hZd).sub (continuous_const.smul hF1)

theorem test_mem_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (c : ℂ)
    (ω : TForm V) (hω : ω.IsTest) (u w : C.wLp s p) (hu : (u : C.Amb) = C.ambOf (C.frmT ω))
    (hw : (w : C.Amb) = C.ambOf (C.frmT (ω.d + constForm c))) :
    (C.Jop s p (c,u), (c,u)-C.Jop s p (0,w)) ∈ C.Ehat s p := by
  let j := C.Jop s p (c,u)
  let k := C.Jop s p (0,w)
  have hF := C.continuous_frmT (fun i => (hω i).1.continuous)
  have hZ := C.continuous_frmT (fun i => (C.smooth_Jaug c hω i).continuous)
  have hωs : ω.Smooth := fun i => (hω i).1
  have hFdc : Continuous (C.frmT (ω.d+constForm c)) := C.continuous_frmT (fun i =>
    ((continuous_d hωs) i).add (GraphCutoff.smooth_constForm c i).continuous)
  have hj := C.Jop_eq hz c ω hF.aestronglyMeasurable hZ.aestronglyMeasurable u hu
  have hk := C.Jop_eq hz 0 (ω.d+constForm c) hFdc.aestronglyMeasurable
    (C.Jaug_daug_continuous c ω hω).aestronglyMeasurable w hw
  have h0 : c-k.1=0 := (congrArg (c-·) (hk.1.trans (C.Jaug_daug_fst c hω))).trans (sub_self c)
  exact (C.mem_Ehat_iff hz (j,(c,u)-k)).2 ⟨h0,C.Jaug_values_mem_Edom hz c ω hω u j k hu hj hk.2⟩

noncomputable def Lmap (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (C.wLp s p × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) × (ℂ × C.wLp s p) :=
  ((C.Jop s p).comp ((ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp
    (ContinuousLinearMap.fst ℂ (C.wLp s p) (C.wLp s p)))).prod
    ((ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp
      (ContinuousLinearMap.fst ℂ (C.wLp s p) (C.wLp s p)) -
      (C.Jop s p).comp ((ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp
        (ContinuousLinearMap.snd ℂ (C.wLp s p) (C.wLp s p))))

theorem Lmap_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (y : C.wLp s p × C.wLp s p) :
    C.Lmap s p y = (C.Jop s p (0, y.1), (0, y.1) - C.Jop s p (0, y.2)) := rfl

private theorem Lmap_test_mem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (y : C.wLp s p × C.wLp s p) (ω : TForm V) (hω : ω.IsTest)
    (h1 : (y.1 : C.Amb) = C.ambOf (C.frmT ω))
    (h2 : (y.2 : C.Amb) = C.ambOf (C.frmT ω.d)) :
    C.Lmap s p y ∈ C.Ehat s p := by
  rw [C.Lmap_apply]
  refine C.test_mem_Ehat hz 0 ω hω y.1 y.2 h1 ?_
  rw [GraphCutoff.constForm_zero,add_zero]
  exact h2

theorem L_mem_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) {a b : C.wLp s p}
    (h : (a, b) ∈ C.Edom s p) : (C.Jop s p (0, a), (0, a) - C.Jop s p (0, b)) ∈ C.Ehat s p := by
  let L := C.Lmap s p
  let D := (C.Ehat s p).comap L.toLinearMap
  have hc : IsClosed (D : Set (C.wLp s p × C.wLp s p)) := (C.isClosed_Ehat hz).preimage L.continuous
  have hLE : C.Edom s p ≤ D := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hc
    · rintro y ⟨ω, hω, h1, h2⟩
      exact C.Lmap_test_mem hz y ω hω h1 h2
  have he : L (a,b) ∈ C.Ehat s p := hLE h
  exact C.Lmap_apply (a,b) ▸ he

theorem Psi_mem_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (c : ℂ) :
    (C.Jop s p (c, 0), (c, 0) - C.Jop s p (0, c • C.oneW hz)) ∈ C.Ehat s p := by
  have hF1 : Continuous (C.frmT (constForm (V := V) 1)) :=
    C.continuous_frmT fun k => (GraphCutoff.smooth_constForm 1 k).continuous
  refine C.test_mem_Ehat hz c 0 GraphCutoff.isTest_zero 0 (c • C.oneW hz) ?_ ?_
  · rw [C.frmT_zero, C.ambOf_zero, Submodule.coe_zero]
  · rw [GraphCutoff.d_zero, zero_add, GraphCutoff.constForm_eq_smul c, C.frmT_smul,
      C.ambOf_smul c hF1.aestronglyMeasurable, C.amb_coe_smul, C.coe_oneW, oneAmb]

private theorem Jop_graph_pair_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E →L[ℂ] E) (u v : E × E) :
    (J (u+v).1,(u+v).1-J (u+v).2) = (J u.1,u.1-J u.2)+(J v.1,v.1-J v.2) := by
  apply Prod.ext
  · exact J.map_add u.1 v.1
  · change u.1+v.1-J (u.2+v.2)=(u.1-J u.2)+(v.1-J v.2)
    rw [map_add]
    abel

private theorem graph_pair_add_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : Submodule ℂ (E × E)) (J : E →L[ℂ] E) (u v x : E × E) (hx : u+v=x)
    (hu : (J u.1,u.1-J u.2) ∈ G) (hv : (J v.1,v.1-J v.2) ∈ G) :
    (J x.1,x.1-J x.2) ∈ G := by
  rw [← hx,Jop_graph_pair_add]
  exact G.add_mem hu hv

set_option backward.isDefEq.respectTransparency false in
private theorem Jop_mem_Ehat_split {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (c : ℂ) (u v : C.wLp s p) (h : (u,v-c • C.oneW hz) ∈ C.Edom s p) :
    (C.Jop s p (c,u),(c,u)-C.Jop s p (0,v)) ∈ C.Ehat s p := by
  let X := ℂ × C.wLp s p
  let a : X × X := ((0,u),(0,v-c • C.oneW hz))
  let b : X × X := ((c,0),(0,c • C.oneW hz))
  have ha := C.L_mem_Ehat hz h
  have hb := C.Psi_mem_Ehat hz c
  have hs : a+b=((c,u),(0,v)) :=
    Prod.ext (Prod.ext (zero_add _) (add_zero _)) (Prod.ext (zero_add _) (sub_add_cancel _ _))
  exact graph_pair_add_mem (C.Ehat s p) (C.Jop s p) a b ((c,u),(0,v)) hs ha hb

private theorem graph_pair_mem_of_second_scalar_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : Submodule ℂ ((ℂ × E) × (ℂ × E))) (J : (ℂ × E) →L[ℂ] (ℂ × E))
    (x : (ℂ × E) × (ℂ × E)) (hx : x.2.1 = 0)
    (h : (J (x.1.1,x.1.2),(x.1.1,x.1.2)-J (0,x.2.2)) ∈ G) :
    (J x.1,x.1-J x.2) ∈ G := by
  rcases x with ⟨⟨c,u⟩,⟨b,v⟩⟩
  change b = 0 at hx
  subst b
  exact h

theorem Jop_mem_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.Ehat s p) :
    (C.Jop s p x.1, x.1 - C.Jop s p x.2) ∈ C.Ehat s p :=
  let h := (C.mem_Ehat_iff hz x).1 hx
  graph_pair_mem_of_second_scalar_zero (C.Ehat s p) (C.Jop s p) x h.1
    (C.Jop_mem_Ehat_split hz x.1.1 x.1.2 x.2.2 h.2)

private theorem graph_add_closed_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Submodule ℂ (E × E)) (d : E) (hd : (d,0) ∈ D)
    (c : ℂ) (v : E) (hv : (v-c • d,0) ∈ D) : (v,0) ∈ D := by
  have h := D.add_mem hv (D.smul_mem c hd)
  have e : ((v-c • d,0) : E × E)+c • (d,0) = (v,0) := by
    apply Prod.ext
    · exact sub_add_cancel v (c • d)
    · change (0 : E)+c • 0=0
      rw [smul_zero,add_zero]
  exact e ▸ h

private theorem Ehat_of_Edom_zero {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : C.wLp s p) (hv : (v,0) ∈ C.Edom s p) :
    (((0,v) : ℂ × C.wLp s p),0) ∈ C.Ehat s p := by
  refine ⟨rfl,0,?_,hv⟩
  change (↑(0 : C.wLp s p) : C.Amb) = ↑(0 : C.wLp s p)-(0:ℂ) • C.oneAmb
  rw [C.amb_zero_smul,sub_zero]

private theorem mem_Ehat_d_of_coordinates {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (c : ℂ) (u v : C.wLp s p) (h : (u,v-c • C.oneW hz) ∈ C.Edom s p) :
    (((0,v) : ℂ × C.wLp s p),0) ∈ C.Ehat s p :=
  C.Ehat_of_Edom_zero v (graph_add_closed_component (C.Edom s p) (C.oneW hz)
    (C.one_mem_Edom hz) c v (C.mem_Edom_d h))

theorem mem_Ehat_d {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.Ehat s p) :
    (x.2, 0) ∈ C.Ehat s p := by
  rcases x with ⟨⟨c,u⟩,⟨b,v⟩⟩
  obtain ⟨hb,h⟩ := (C.mem_Ehat_iff hz ((c,u),(b,v))).1 hx
  change b = 0 at hb
  subst b
  exact C.mem_Ehat_d_of_coordinates hz c u v h

end Chart

end Bost.Lafforgue
