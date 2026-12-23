module

public import Bost.Lafforgue.Banach.Cycle
public import Bost.Lafforgue.Homotopy.Path

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

section Restrict

variable {𝕜 : Type} [RCLike 𝕜] {C M : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C] [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  (p : Submodule 𝕜 M)

def coneRestrictCLM (f : M →L[𝕜] M) (h : ∀ x ∈ p, f x ∈ p) : p →L[𝕜] p :=
  (f.comp p.subtypeL).codRestrict p fun x => h x x.2

@[simp] theorem coneRestrictCLM_apply (f : M →L[𝕜] M) (h : ∀ x ∈ p, f x ∈ p) (x : p) :
    (coneRestrictCLM p f h x : M) = f x :=
  rfl

theorem norm_coneRestrictCLM_le (f : M →L[𝕜] M) (h : ∀ x ∈ p, f x ∈ p) : ‖coneRestrictCLM p f h‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [← Submodule.norm_coe, coneRestrictCLM_apply, ← Submodule.norm_coe x]
    exact f.le_opNorm x

def restrictFamily (F : C →L[𝕜] M →L[𝕜] M) (h : ∀ c, ∀ x ∈ p, F c x ∈ p) : C →L[𝕜] p →L[𝕜] p :=
  LinearMap.mkContinuous
    { toFun := fun c => coneRestrictCLM p (F c) (h c)
      map_add' := fun c d => ContinuousLinearMap.ext fun x => Subtype.ext (by simp)
      map_smul' := fun r c => ContinuousLinearMap.ext fun x => Subtype.ext (by simp) }
    ‖F‖ fun c => (norm_coneRestrictCLM_le p (F c) (h c)).trans (F.le_opNorm c)

@[simp] theorem restrictFamily_apply (F : C →L[𝕜] M →L[𝕜] M) (h : ∀ c, ∀ x ∈ p, F c x ∈ p) (c : C)
    (x : p) : (restrictFamily p F h c x : M) = F c x :=
  rfl

end Restrict

section Generic

variable {𝕜 : Type} [RCLike 𝕜] {B V W : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

def coneEq (f : W →L[𝕜] V) : C(I, V) × W →L[𝕜] V :=
  (ContinuousMap.evalCLM 𝕜 (0 : I)).comp (ContinuousLinearMap.fst 𝕜 _ _) -
    f.comp (ContinuousLinearMap.snd 𝕜 _ _)

def coneSub (f : W →L[𝕜] V) : Submodule 𝕜 (C(I, V) × W) := LinearMap.ker (coneEq f).toLinearMap

theorem mem_coneSub {f : W →L[𝕜] V} {p : C(I, V) × W} : p ∈ coneSub f ↔ p.1 0 = f p.2 := by
  change coneEq f p = 0 ↔ _
  simp [coneEq, sub_eq_zero]

instance coneSub_complete [CompleteSpace V] [CompleteSpace W] (f : W →L[𝕜] V) :
    CompleteSpace (coneSub f) :=
  (ContinuousLinearMap.isClosed_ker (coneEq f)).completeSpace_coe

def coneAmbient (actY : B →L[𝕜] V →L[𝕜] V) (actX : B →L[𝕜] W →L[𝕜] W) :
    C(I, B) →L[𝕜] (C(I, V) × W) →L[𝕜] (C(I, V) × W) :=
  ContinuousLinearMap.prodMapL 𝕜 _ _ _ _ ∘L
    ((sectionBilinear actY).prod (actX ∘L ContinuousMap.evalCLM 𝕜 (0 : I)))

variable (actY : B →L[𝕜] V →L[𝕜] V) (actX : B →L[𝕜] W →L[𝕜] W) (f : W →L[𝕜] V)

@[simp] theorem coneAmbient_fst (b : C(I, B)) (p : C(I, V) × W) (t : I) :
    (coneAmbient actY actX b p).1 t = actY (b t) (p.1 t) :=
  rfl

@[simp] theorem coneAmbient_snd (b : C(I, B)) (p : C(I, V) × W) :
    (coneAmbient actY actX b p).2 = actX (b 0) p.2 :=
  rfl

theorem coneAmbient_mem (hf : ∀ b w, f (actX b w) = actY b (f w)) (b : C(I, B)) :
    ∀ p ∈ coneSub f, coneAmbient actY actX b p ∈ coneSub f := by
  intro p hp
  rw [mem_coneSub] at hp ⊢
  rw [coneAmbient_fst, coneAmbient_snd, hp, hf]

def coneAct (hf : ∀ b w, f (actX b w) = actY b (f w)) : C(I, B) →L[𝕜] coneSub f →L[𝕜] coneSub f :=
  restrictFamily (coneSub f) (coneAmbient actY actX) (coneAmbient_mem actY actX f hf)

theorem coneAct_comp (hf : ∀ b w, f (actX b w) = actY b (f w))
    (a b c : C(I, B))
    (hY : ∀ t y, actY (a t) y = actY (b t) (actY (c t) y))
    (hX : ∀ x, actX (a 0) x = actX (b 0) (actX (c 0) x)) (p : coneSub f) :
    coneAct actY actX f hf a p =
      coneAct actY actX f hf b (coneAct actY actX f hf c p) := by
  exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => hY t (p.1.1 t)) (hX p.1.2))

def coneSpan (hf : ∀ b w, f (actX b w) = actY b (f w)) (S : Set C(I, B)) : Submodule 𝕜 (coneSub f) :=
  Submodule.span 𝕜 {p | ∃ b ∈ S, ∃ q, coneAct actY actX f hf b q = p}

def oneSubI : C(I, 𝕜) :=
  ⟨fun s => ((1 - (s : ℝ) : ℝ) : 𝕜), RCLike.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)⟩

def coeI : C(I, 𝕜) := ⟨fun s => ((s : ℝ) : 𝕜), RCLike.continuous_ofReal.comp continuous_subtype_val⟩

def coneConst : W →L[𝕜] coneSub f :=
  ((constSection (𝕜 := 𝕜) ∘L f).prod (ContinuousLinearMap.id 𝕜 W)).codRestrict (coneSub f) fun w => by
    rw [mem_coneSub]
    rfl

def coneLin : W →L[𝕜] coneSub f :=
  ((wconstCLM (oneSubI (𝕜 := 𝕜)) ∘L f).prod (ContinuousLinearMap.id 𝕜 W)).codRestrict (coneSub f) fun w => by
    rw [mem_coneSub]
    change ((1 - ((0 : I) : ℝ) : ℝ) : 𝕜) • f w = f w
    simp

def coneFill0 : C(I, V) →L[𝕜] coneSub f :=
  (ContinuousLinearMap.prod (ContinuousLinearMap.id 𝕜 C(I, V) -
    constSection (𝕜 := 𝕜) ∘L ContinuousMap.evalCLM 𝕜 (0 : I)) 0).codRestrict (coneSub f) fun k => by
    rw [mem_coneSub]
    change k 0 - k 0 = f 0
    rw [sub_self, map_zero]

def coneFill01 : C(I, V) →L[𝕜] coneSub f :=
  (ContinuousLinearMap.prod (ContinuousLinearMap.id 𝕜 C(I, V) -
    wconstCLM (oneSubI (𝕜 := 𝕜)) ∘L ContinuousMap.evalCLM 𝕜 (0 : I) -
      wconstCLM (coeI (𝕜 := 𝕜)) ∘L ContinuousMap.evalCLM 𝕜 (1 : I)) 0).codRestrict (coneSub f) fun k => by
    rw [mem_coneSub]
    change k 0 - ((1 - ((0 : I) : ℝ) : ℝ) : 𝕜) • k 0 - (((0 : I) : ℝ) : 𝕜) • k 1 = f 0
    simp

theorem mem_closure_span_vanishing (act : B →L[𝕜] V →L[𝕜] V)
    (h : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, act b y = x} : Set V))
    {S : Set I} (hS : S.Nonempty) (k : C(I, V)) (hk : ∀ s ∈ S, k s = 0) :
    k ∈ (Submodule.span 𝕜 {x | ∃ b : C(I, B), (∀ s ∈ S, b s = 0) ∧ ∃ y : C(I, V), (∀ s ∈ S, y s = 0) ∧
      sectionBilinear act b y = x}).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hk'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous k.continuous) (ε / 2) (by positivity)
  have hsmall (s : I) (hs : Metric.infDist s S < δ) : ‖k s‖ < ε / 2 := by
    obtain ⟨s', hs', hd⟩ := (Metric.infDist_lt_iff hS).mp hs
    have := hk' hd
    rwa [dist_eq_norm, hk s' hs', sub_zero] at this
  obtain ⟨η, hη, hkη⟩ := Metric.mem_closure_iff.mp (dense_pathSpan act h k) (ε / 2) (by positivity)
  rw [dist_eq_norm] at hkη
  let r : C(I, ℝ) := ⟨fun s => min 1 (Metric.infDist s S / δ),
    continuous_const.min ((Metric.continuous_infDist_pt S).div_const δ)⟩
  let φ : C(I, 𝕜) := ⟨fun s => (r s : 𝕜), RCLike.continuous_ofReal.comp r.continuous⟩
  have hr0 (s : I) : 0 ≤ r s := le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδ.le)
  have hr1 (s : I) : r s ≤ 1 := min_le_left _ _
  have hrS (s : I) (hs : s ∈ S) : φ s = 0 := by
    change ((min 1 (Metric.infDist s S / δ) : ℝ) : 𝕜) = 0
    rw [Metric.infDist_zero_of_mem hs, zero_div, min_eq_right zero_le_one, RCLike.ofReal_zero]
  refine ⟨scalarPath φ (scalarPath φ η), ?_, ?_⟩
  · have key : ∀ η ∈ Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set C(I, B)), ∃ y, sectionBilinear act b y = x},
        scalarPath φ (scalarPath φ η) ∈ Submodule.span 𝕜 {x | ∃ b : C(I, B), (∀ s ∈ S, b s = 0) ∧
          ∃ y : C(I, V), (∀ s ∈ S, y s = 0) ∧ sectionBilinear act b y = x} := by
      intro η hη
      induction hη using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨b, -, y, rfl⟩ := hv
        refine Submodule.subset_span ⟨scalarPath φ b, fun s hs => ?_, scalarPath φ y, fun s hs => ?_, ?_⟩
        · rw [scalarPath_apply, hrS s hs, zero_smul]
        · rw [scalarPath_apply, hrS s hs, zero_smul]
        · apply ContinuousMap.ext
          intro s
          change act (φ s • b s) (φ s • y s) = φ s • φ s • act (b s) (y s)
          simp only [map_smul, smul_apply]
      | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu hv => rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hu
    exact key η hη
  · rw [dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s => ?_
    have hrr0 : 0 ≤ r s * r s := mul_nonneg (hr0 s) (hr0 s)
    have hrr1 : r s * r s ≤ 1 := by nlinarith [hr0 s, hr1 s]
    have h1 : (1 - r s * r s) * ‖k s‖ ≤ ε / 2 := by
      by_cases hs : Metric.infDist s S < δ
      · exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hsmall s hs).le
      · have : r s = 1 := min_eq_left ((one_le_div hδ).mpr (not_lt.mp hs))
        rw [this, mul_one, sub_self, zero_mul]
        positivity
    have hs2 : ‖k s - η s‖ < ε / 2 := lt_of_le_of_lt ((k - η).norm_coe_le_norm s) hkη
    have h2 : r s * r s * ‖k s - η s‖ < ε / 2 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hrr1) hs2
    have heq : (k - scalarPath φ (scalarPath φ η)) s =
        ((1 - r s * r s : ℝ) : 𝕜) • k s + ((r s * r s : ℝ) : 𝕜) • (k s - η s) := by
      change k s - (r s : 𝕜) • (r s : 𝕜) • η s = _
      rw [smul_smul, ← RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul,
        smul_sub]
      abel
    rw [heq]
    calc ‖((1 - r s * r s : ℝ) : 𝕜) • k s + ((r s * r s : ℝ) : 𝕜) • (k s - η s)‖
        ≤ ‖((1 - r s * r s : ℝ) : 𝕜) • k s‖ + ‖((r s * r s : ℝ) : 𝕜) • (k s - η s)‖ := norm_add_le _ _
      _ = (1 - r s * r s) * ‖k s‖ + r s * r s * ‖k s - η s‖ := by
        rw [norm_smul, norm_smul, RCLike.norm_of_nonneg (by linarith), RCLike.norm_of_nonneg hrr0]
      _ < ε := by linarith

variable (hf : ∀ b w, f (actX b w) = actY b (f w))

theorem coneSpan_mem_of_fill
    (hY : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actY b y = x} : Set V))
    {S : Set I} (hS : S.Nonempty) (h0 : (0 : I) ∈ S) (T : Set C(I, B))
    (hT : ∀ b : C(I, B), (∀ s ∈ S, b s = 0) → b ∈ T) (j : C(I, V) →L[𝕜] coneSub f)
    (hj : ∀ k : C(I, V), (∀ s ∈ S, k s = 0) → (j k : C(I, V) × W) = (k, 0)) (k : C(I, V))
    (hk : ∀ s ∈ S, k s = 0) : j k ∈ (coneSpan actY actX f hf T).topologicalClosure := by
  let M := (coneSpan actY actX f hf T).topologicalClosure.comap j.toLinearMap
  have hM : IsClosed (M : Set C(I, V)) :=
    (coneSpan actY actX f hf T).isClosed_topologicalClosure.preimage j.continuous
  have hsub : Submodule.span 𝕜 {x | ∃ b : C(I, B), (∀ s ∈ S, b s = 0) ∧ ∃ y : C(I, V),
      (∀ s ∈ S, y s = 0) ∧ sectionBilinear actY b y = x} ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, y, hy, rfl⟩
    have hvan : ∀ s ∈ S, sectionBilinear actY b y s = 0 := fun s hs => by
      change actY (b s) (y s) = 0
      rw [hb s hs, map_zero, zero_apply]
    have hq : ((y, 0) : C(I, V) × W) ∈ coneSub f := by
      rw [mem_coneSub]
      change y 0 = f 0
      rw [hy 0 h0, map_zero]
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, hT b hb, ⟨(y, 0), hq⟩, ?_⟩)
    apply Subtype.ext
    change _ = ((j (sectionBilinear actY b y) : coneSub f) : C(I, V) × W)
    rw [hj _ hvan]
    exact Prod.ext rfl (map_zero (actX (b 0)))
  have hk' := mem_closure_span_vanishing actY hY hS k hk
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hk'
  exact closure_minimal (fun x hx => hsub hx) hM hk'

theorem coneSpan_mem_of_dense
    (hX : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actX b y = x} : Set W))
    (T : Set C(I, B)) (c : W →L[𝕜] coneSub f)
    (hc : ∀ b w, ∃ b' ∈ T, ∃ q, coneAct actY actX f hf b' q = c (actX b w)) (w : W) :
    c w ∈ (coneSpan actY actX f hf T).topologicalClosure := by
  let M := (coneSpan actY actX f hf T).topologicalClosure.comap c.toLinearMap
  have hM : IsClosed (M : Set W) :=
    (coneSpan actY actX f hf T).isClosed_topologicalClosure.preimage c.continuous
  have hsub : Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actX b y = x} ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨b, -, y, rfl⟩
    obtain ⟨b', hb', q, hq⟩ := hc b y
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b', hb', q, hq⟩)
  exact closure_minimal (fun x hx => hsub hx) hM (hX w)

theorem coneAct_const (b : B) (w : W) :
    coneAct actY actX f hf (constSection (𝕜 := 𝕜) b) (coneConst f w) = coneConst f (actX b w) :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => (hf b w).symm) rfl)

theorem coneAct_lin (b : B) (w : W) :
    coneAct actY actX f hf (wconstCLM (oneSubI (𝕜 := 𝕜)) b) (coneConst f w) = coneLin f (actX b w) := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    change actY (oneSubI (𝕜 := 𝕜) t • b) (f w) = oneSubI (𝕜 := 𝕜) t • f (actX b w)
    rw [map_smul, smul_apply, hf]
  · change actX (oneSubI (𝕜 := 𝕜) 0 • b) w = actX b w
    simp [oneSubI]

theorem coneFill0_eq (k : C(I, V)) (hk : ∀ s ∈ ({0} : Set I), k s = 0) :
    (coneFill0 f k : C(I, V) × W) = (k, 0) :=
  Prod.ext (ContinuousMap.ext fun t => by
    change k t - k 0 = k t
    rw [hk 0 rfl, sub_zero]) rfl

theorem coneFill01_eq (k : C(I, V)) (hk : ∀ s ∈ ({0, 1} : Set I), k s = 0) :
    (coneFill01 f k : C(I, V) × W) = (k, 0) :=
  Prod.ext (ContinuousMap.ext fun t => by
    change k t - oneSubI (𝕜 := 𝕜) t • k 0 - coeI (𝕜 := 𝕜) t • k 1 = k t
    rw [hk 0 (by simp), hk 1 (by simp), smul_zero, smul_zero, sub_zero, sub_zero]) rfl

theorem dense_coneSpan
    (hY : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actY b y = x} : Set V))
    (hX : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actX b y = x} : Set W)) :
    Dense (coneSpan actY actX f hf Set.univ : Set (coneSub f)) := by
  intro p
  rw [← Submodule.topologicalClosure_coe]
  have hk0 : ∀ s ∈ ({0} : Set I), (p.1.1 - constSection (𝕜 := 𝕜) (p.1.1 0)) s = 0 := fun s hs => by
    rw [Set.mem_singleton_iff.mp hs]
    exact sub_self (p.1.1 0)
  have h1 := coneSpan_mem_of_fill actY actX f hf hY (Set.singleton_nonempty 0) rfl Set.univ
    (fun _ _ => trivial) (coneFill0 f) (coneFill0_eq f) _ hk0
  have h2 := coneSpan_mem_of_dense actY actX f hf hX Set.univ (coneConst f)
    (fun b w => ⟨_, trivial, _, coneAct_const actY actX f hf b w⟩) p.1.2
  have hp : p = coneFill0 f (p.1.1 - constSection (𝕜 := 𝕜) (p.1.1 0)) + coneConst f p.1.2 := by
    apply Subtype.ext
    rw [Submodule.coe_add, coneFill0_eq f _ hk0]
    apply Prod.ext
    · apply ContinuousMap.ext
      intro t
      change p.1.1 t = p.1.1 t - p.1.1 0 + f p.1.2
      rw [mem_coneSub.mp p.2, sub_add_cancel]
    · exact (zero_add _).symm
  rw [hp]
  exact Submodule.add_mem _ h1 h2

theorem coneSpan_ker0
    (hY : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actY b y = x} : Set V))
    (p : coneSub f) (hp : (p : C(I, V) × W).2 = 0) :
    p ∈ (coneSpan actY actX f hf {b | b 0 = 0}).topologicalClosure := by
  have hk0 : ∀ s ∈ ({0} : Set I), p.1.1 s = 0 := fun s hs => by
    rw [Set.mem_singleton_iff.mp hs, mem_coneSub.mp p.2, hp, map_zero]
  have h1 := coneSpan_mem_of_fill actY actX f hf hY (Set.singleton_nonempty 0) rfl {b | b 0 = 0}
    (fun b hb => hb 0 rfl) (coneFill0 f) (coneFill0_eq f) _ hk0
  have hp' : p = coneFill0 f p.1.1 := by
    apply Subtype.ext
    rw [coneFill0_eq f _ hk0, ← hp]
  rw [hp']
  exact h1

theorem coneSpan_ker1
    (hY : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actY b y = x} : Set V))
    (hX : Dense (Submodule.span 𝕜 {x | ∃ b ∈ (Set.univ : Set B), ∃ y, actX b y = x} : Set W))
    (p : coneSub f) (hp : (p : C(I, V) × W).1 1 = 0) :
    p ∈ (coneSpan actY actX f hf {b | b 1 = 0}).topologicalClosure := by
  have hk : ∀ s ∈ ({0, 1} : Set I),
      (p.1.1 - wconstCLM (oneSubI (𝕜 := 𝕜)) (p.1.1 0) - wconstCLM (coeI (𝕜 := 𝕜)) (p.1.1 1)) s = 0 := by
    intro s hs
    rcases hs with rfl | hs
    · change p.1.1 0 - oneSubI (𝕜 := 𝕜) 0 • p.1.1 0 - coeI (𝕜 := 𝕜) 0 • p.1.1 1 = 0
      simp [oneSubI, coeI]
    · rw [Set.mem_singleton_iff.mp hs]
      change p.1.1 1 - oneSubI (𝕜 := 𝕜) 1 • p.1.1 0 - coeI (𝕜 := 𝕜) 1 • p.1.1 1 = 0
      simp [oneSubI, coeI, hp]
  have h1 := coneSpan_mem_of_fill actY actX f hf hY (S := {0, 1}) ⟨0, by simp⟩ (by simp) {b | b 1 = 0}
    (fun b hb => hb 1 (by simp)) (coneFill01 f) (coneFill01_eq f) _ hk
  have h2 := coneSpan_mem_of_dense actY actX f hf hX {b | b 1 = 0} (coneLin f)
    (fun b w => ⟨_, by simp [oneSubI, wconstCLM], _, coneAct_lin actY actX f hf b w⟩) p.1.2
  have hp' : p = coneFill01 f (p.1.1 - wconstCLM (oneSubI (𝕜 := 𝕜)) (p.1.1 0) - wconstCLM (coeI (𝕜 := 𝕜)) (p.1.1 1)) +
      coneLin f p.1.2 := by
    apply Subtype.ext
    rw [Submodule.coe_add, coneFill01_eq f _ hk]
    apply Prod.ext
    · apply ContinuousMap.ext
      intro t
      change p.1.1 t = p.1.1 t - oneSubI (𝕜 := 𝕜) t • p.1.1 0 - coeI (𝕜 := 𝕜) t • p.1.1 1 + oneSubI (𝕜 := 𝕜) t • f p.1.2
      rw [hp, mem_coneSub.mp p.2, smul_zero, sub_zero, sub_add_cancel]
    · exact (zero_add _).symm
  rw [hp']
  exact Submodule.add_mem _ h1 h2

end Generic

section Pair

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

structure PairMap (X Y : BanachPair 𝕜 B) where
  left : X.Left →L[𝕜] Y.Left
  right : X.Right →L[𝕜] Y.Right
  left_coeff (b : B) (ξ : X.Left) : left (X.left b ξ) = Y.left b (left ξ)
  right_coeff (b : B) (x : X.Right) : right (X.right b x) = Y.right b (right x)
  pairing (ξ : X.Left) (x : X.Right) : Y.pairing (left ξ) (right x) = X.pairing ξ x

variable {X Y : BanachPair 𝕜 B} (u : PairMap X Y)

theorem conePair_left_mul (a b : C(I, B)) (x : coneSub u.left) :
    coneAct Y.left X.left u.left u.left_coeff (a * b) x =
      coneAct Y.left X.left u.left u.left_coeff a (coneAct Y.left X.left u.left u.left_coeff b x) := by
  have hY (t : I) : ∀ y : Y.Left, Y.left ((a * b) t) y = Y.left (a t) (Y.left (b t) y) :=
    Y.left_mul (a t) (b t)
  have hX : ∀ y : X.Left, X.left ((a * b) 0) y = X.left (a 0) (X.left (b 0) y) :=
    X.left_mul (a 0) (b 0)
  exact coneAct_comp Y.left X.left u.left u.left_coeff (a * b) a b hY hX x

theorem conePair_right_mul (a b : C(I, B)) (x : coneSub u.right) :
    coneAct Y.right X.right u.right u.right_coeff (a * b) x =
      coneAct Y.right X.right u.right u.right_coeff b (coneAct Y.right X.right u.right u.right_coeff a x) := by
  have hY (t : I) : ∀ y : Y.Right, Y.right ((a * b) t) y = Y.right (b t) (Y.right (a t) y) :=
    Y.right_mul (a t) (b t)
  have hX : ∀ y : X.Right, X.right ((a * b) 0) y = X.right (b 0) (X.right (a 0) y) :=
    X.right_mul (a 0) (b 0)
  exact coneAct_comp Y.right X.right u.right u.right_coeff (a * b) b a hY hX x

def conePairing : coneSub u.left →L[𝕜] coneSub u.right →L[𝕜] C(I, B) :=
  Y.pathPair.pairing.bilinearComp
    ((ContinuousLinearMap.fst 𝕜 _ _).comp (coneSub u.left).subtypeL)
    ((ContinuousLinearMap.fst 𝕜 _ _).comp (coneSub u.right).subtypeL)

theorem conePairing_left (a : C(I, B)) (x : coneSub u.left) (y : coneSub u.right) :
    conePairing u (coneAct Y.left X.left u.left u.left_coeff a x) y = a * conePairing u x y :=
  ContinuousMap.ext fun t => Y.pairing_left (a t) (x.1.1 t) (y.1.1 t)

theorem conePairing_right (a : C(I, B)) (x : coneSub u.left) (y : coneSub u.right) :
    conePairing u x (coneAct Y.right X.right u.right u.right_coeff a y) = conePairing u x y * a :=
  ContinuousMap.ext fun t => Y.pairing_right (a t) (x.1.1 t) (y.1.1 t)

theorem conePairing_bound (x : coneSub u.left) (y : coneSub u.right) :
    ‖conePairing u x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hx : ‖(x : C(I, Y.Left) × X.Left).1‖ ≤ ‖x‖ := (norm_fst_le _).trans_eq (Submodule.norm_coe x)
  have hy : ‖(y : C(I, Y.Right) × X.Right).1‖ ≤ ‖y‖ := (norm_fst_le _).trans_eq (Submodule.norm_coe y)
  exact (Y.pathPair.pairing_bound x.1.1 y.1.1).trans (mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _))

def conePair : BanachPair 𝕜 C(I, B) where
  Left := coneSub u.left
  Right := coneSub u.right
  leftNorm := Submodule.normedAddCommGroup (coneSub u.left)
  rightNorm := Submodule.normedAddCommGroup (coneSub u.right)
  leftSpace := Submodule.normedSpace (coneSub u.left)
  rightSpace := Submodule.normedSpace (coneSub u.right)
  leftComplete := coneSub_complete u.left
  rightComplete := coneSub_complete u.right
  left := coneAct Y.left X.left u.left u.left_coeff
  right := coneAct Y.right X.right u.right u.right_coeff
  pairing := conePairing u
  left_mul := conePair_left_mul u
  right_mul := conePair_right_mul u
  pairing_left := conePairing_left u
  pairing_right := conePairing_right u
  pairing_bound := conePairing_bound u

end Pair

end Bost.Lafforgue
