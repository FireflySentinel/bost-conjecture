module

public import Bost.Lafforgue.Homotopy.Sum

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w

section Cutoff

def cutoff (t : I) (δ : ℝ) : C(I, ℂ) :=
  ⟨fun s => ((min 1 (dist s t / δ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.min ((continuous_id.dist continuous_const).div_const δ))⟩

theorem cutoff_apply (t : I) (δ : ℝ) (s : I) : cutoff t δ s = ((min 1 (dist s t / δ) : ℝ) : ℂ) := rfl

theorem cutoff_self (t : I) (δ : ℝ) : cutoff t δ t = 0 := by
  rw [cutoff_apply, dist_self, zero_div, min_eq_right zero_le_one, Complex.ofReal_zero]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem exists_cutoff_approx (ξ : C(I, V)) (t₀ t₁ : I) (h₀ : ξ t₀ = 0) (h₁ : ξ t₁ = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ η : C(I, V), ‖ξ - η‖ < ε / 2 →
      ‖ξ - scalarPath (cutoff t₀ δ * cutoff t₁ δ) η‖ < ε := by
  have hnear (u : I) (hu : ξ u = 0) : ∃ δ > 0, ∀ s : I, dist s u < δ → ‖ξ s‖ < ε / 2 := by
    obtain ⟨δ, hδ, h'⟩ := Metric.continuous_iff.mp ξ.continuous u (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have := h' s hs
    rwa [dist_eq_norm, hu, sub_zero] at this
  obtain ⟨δ₀, hδ₀, hn₀⟩ := hnear t₀ h₀
  obtain ⟨δ₁, hδ₁, hn₁⟩ := hnear t₁ h₁
  have hδ : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  refine ⟨min δ₀ δ₁, hδ, fun η hη => ?_⟩
  set δ := min δ₀ δ₁ with hδdef
  let r : I → ℝ := fun s => min 1 (dist s t₀ / δ) * min 1 (dist s t₁ / δ)
  have hm (u s : I) : 0 ≤ min 1 (dist s u / δ) := le_min zero_le_one (div_nonneg dist_nonneg hδ.le)
  have hr0 (s : I) : 0 ≤ r s := mul_nonneg (hm t₀ s) (hm t₁ s)
  have hr1 (s : I) : r s ≤ 1 :=
    (mul_le_of_le_one_left (hm t₁ s) (min_le_left _ _)).trans (min_le_left _ _)
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s => ?_
  have h1 : (1 - r s) * ‖ξ s‖ ≤ ε / 2 := by
    by_cases hs : dist s t₀ < δ ∨ dist s t₁ < δ
    · have hξs : ‖ξ s‖ < ε / 2 := hs.elim (fun h => hn₀ s (lt_of_lt_of_le h (min_le_left _ _)))
        (fun h => hn₁ s (lt_of_lt_of_le h (min_le_right _ _)))
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr0 s])).trans hξs.le
    · push Not at hs
      have e0 : min 1 (dist s t₀ / δ) = 1 := min_eq_left ((one_le_div hδ).mpr hs.1)
      have e1 : min 1 (dist s t₁ / δ) = 1 := min_eq_left ((one_le_div hδ).mpr hs.2)
      have hrs : r s = 1 := by simp only [r, e0, e1, mul_one]
      rw [hrs, sub_self, zero_mul]
      positivity
  have hs2 : ‖ξ s - η s‖ < ε / 2 := lt_of_le_of_lt ((ξ - η).norm_coe_le_norm s) hη
  have h2 : r s * ‖ξ s - η s‖ < ε / 2 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hr1 s)) hs2
  have heq : (ξ - scalarPath (cutoff t₀ δ * cutoff t₁ δ) η) s =
      ((1 - r s : ℝ) : ℂ) • ξ s + (r s : ℂ) • (ξ s - η s) := by
    change ξ s - (cutoff t₀ δ s * cutoff t₁ δ s) • η s = _
    rw [cutoff_apply, cutoff_apply, ← Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul, smul_sub]
    abel
  rw [heq]
  calc ‖((1 - r s : ℝ) : ℂ) • ξ s + (r s : ℂ) • (ξ s - η s)‖
      ≤ ‖((1 - r s : ℝ) : ℂ) • ξ s‖ + ‖(r s : ℂ) • (ξ s - η s)‖ := norm_add_le _ _
    _ = (1 - r s) * ‖ξ s‖ + r s * ‖ξ s - η s‖ := by
      rw [norm_smul, norm_smul, Complex.norm_of_nonneg (by linarith [hr1 s]),
        Complex.norm_of_nonneg (hr0 s)]
    _ < ε := by linarith

end Cutoff

section Sub

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def restrictCLM (p : Submodule ℂ V) (f : V →L[ℂ] V) (hf : ∀ v ∈ p, f v ∈ p) : p →L[ℂ] p :=
  (f.comp p.subtypeL).codRestrict p fun v => hf v v.2

@[simp] theorem restrictCLM_apply (p : Submodule ℂ V) (f : V →L[ℂ] V) (hf : ∀ v ∈ p, f v ∈ p)
    (v : p) : (restrictCLM p f hf v : V) = f v := rfl

theorem norm_restrictCLM_le (p : Submodule ℂ V) (f : V →L[ℂ] V) (hf : ∀ v ∈ p, f v ∈ p) :
    ‖restrictCLM p f hf‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v => f.le_opNorm v

def restrictCLM₂ {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (p : Submodule ℂ V)
    (f : M →L[ℂ] V →L[ℂ] V) (hf : ∀ m, ∀ v ∈ p, f m v ∈ p) : M →L[ℂ] p →L[ℂ] p :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun m (v : p) => (⟨f m v, hf m v v.2⟩ : p))
      (fun m₁ m₂ v => Subtype.ext (by simp))
      (fun c m v => Subtype.ext (by simp))
      (fun m v₁ v₂ => Subtype.ext (by simp))
      (fun c m v => Subtype.ext (by simp)))
    ‖f‖ fun m v => f.le_opNorm₂ m v

@[simp] theorem restrictCLM₂_apply {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (p : Submodule ℂ V) (f : M →L[ℂ] V →L[ℂ] V) (hf : ∀ m, ∀ v ∈ p, f m v ∈ p) (m : M) (v : p) :
    (restrictCLM₂ p f hf m v : V) = f m v := rfl

theorem norm_restrictCLM₂_le {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (p : Submodule ℂ V) (f : M →L[ℂ] V →L[ℂ] V) (hf : ∀ m, ∀ v ∈ p, f m v ∈ p) (m : M) :
    ‖restrictCLM₂ p f hf m‖ ≤ ‖f m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => (f m).le_opNorm v

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

def restrictAction (U : WeightedAction (𝕜 := ℂ) L V) (p : Submodule ℂ V)
    (hp : ∀ g, ∀ v ∈ p, U.action g v ∈ p) : WeightedAction (𝕜 := ℂ) L p :=
  mkWeightedAction (fun g => restrictCLM p (U.action g : V →L[ℂ] V) (hp g))
    (ContinuousLinearMap.ext fun v => Subtype.ext (by
      change U.action 1 v = v
      rw [map_one]
      rfl))
    (fun g h => ContinuousLinearMap.ext fun v => Subtype.ext (by
      change U.action (g * h) v = U.action g (U.action h v)
      rw [map_mul]
      rfl))
    (fun v => (U.continuous_orbit v).subtype_mk _)
    (fun g v => U.growth g v)

end Sub

section SubPair

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}

structure SubData (P : BanachPair.{0, _, w, w} ℂ B) where
  p : Submodule ℂ P.Left
  q : Submodule ℂ P.Right
  closed_p : IsClosed (p : Set P.Left)
  closed_q : IsClosed (q : Set P.Right)
  left_mem (b : B) : ∀ v ∈ p, P.left b v ∈ p
  right_mem (b : B) : ∀ v ∈ q, P.right b v ∈ q

abbrev SubData.pair {P : BanachPair.{0, _, w, w} ℂ B} (D : SubData P) : BanachPair.{0, _, w, w} ℂ B where
  Left := D.p
  Right := D.q
  leftComplete := D.closed_p.isComplete.completeSpace_coe
  rightComplete := D.closed_q.isComplete.completeSpace_coe
  left := restrictCLM₂ D.p P.left D.left_mem
  right := restrictCLM₂ D.q P.right D.right_mem
  pairing := P.pairing.bilinearComp D.p.subtypeL D.q.subtypeL
  left_mul a b v := Subtype.ext (P.left_mul a b v)
  right_mul a b v := Subtype.ext (P.right_mul a b v)
  pairing_left a v w := P.pairing_left a v w
  pairing_right a v w := P.pairing_right a v w
  pairing_bound v w := P.pairing_bound v w

structure SubData.Invariant {P : BanachPair.{0, _, w, w} ℂ B} (D : SubData P)
    (C : WeightedPairedCovariance α β L P) : Prop where
  group_left (g : G) : ∀ v ∈ D.p, C.group.leftAction.action g v ∈ D.p
  group_right (g : G) : ∀ v ∈ D.q, C.group.rightAction.action g v ∈ D.q
  source_left (a : A) : ∀ v ∈ D.p, C.left a v ∈ D.p
  source_right (a : A) : ∀ v ∈ D.q, C.right.representation a v ∈ D.q

def SubData.covariance {P : BanachPair.{0, _, w, w} ℂ B} (D : SubData P)
    (C : WeightedPairedCovariance α β L P) (h : D.Invariant C) :
    WeightedPairedCovariance α β L D.pair where
  group :=
    { leftAction := restrictAction C.group.leftAction D.p h.group_left
      rightAction := restrictAction C.group.rightAction D.q h.group_right
      left_compatible := fun g a (v : D.p) => Subtype.ext (C.group.left_compatible g a v)
      right_compatible := fun g a (v : D.q) => Subtype.ext (C.group.right_compatible g a v)
      pairing_compatible := fun g (v : D.p) (w : D.q) => C.group.pairing_compatible g v w }
  right :=
    { action := restrictAction C.group.rightAction D.q h.group_right
      representation :=
        { toFun := fun a => restrictCLM D.q (C.right.representation a) (h.source_right a)
          map_smul' := fun c a => ContinuousLinearMap.ext fun v => Subtype.ext
            (congrArg (fun T : P.Right →L[ℂ] P.Right => T v.1) (map_smul C.right.representation c a))
          map_zero' := ContinuousLinearMap.ext fun v => Subtype.ext
            (congrArg (fun T : P.Right →L[ℂ] P.Right => T v.1) (map_zero C.right.representation))
          map_add' := fun a b => ContinuousLinearMap.ext fun v => Subtype.ext
            (congrArg (fun T : P.Right →L[ℂ] P.Right => T v.1) (map_add C.right.representation a b))
          map_mul' := fun a b => ContinuousLinearMap.ext fun v => Subtype.ext
            (congrArg (fun T : P.Right →L[ℂ] P.Right => T v.1) (map_mul C.right.representation a b)) }
      representation_bound := fun a =>
        (norm_restrictCLM_le D.q (C.right.representation a) (h.source_right a)).trans
          (C.right.representation_bound a)
      covariant := fun g a (v : D.q) => Subtype.ext (by
        have hc := C.right.covariant g a v
        rw [C.right_group] at hc
        exact hc) }
  right_group := rfl
  left := restrictCLM₂ D.p C.left h.source_left
  left_bound a := (norm_restrictCLM₂_le _ _ _ a).trans (C.left_bound a)
  left_mul a b (v : D.p) := Subtype.ext (C.left_mul a b v)
  left_covariance g a (v : D.p) := Subtype.ext (C.left_covariance g a v)
  module_operator a :=
    { left_linear := fun b (v : D.p) => Subtype.ext ((C.module_operator a).left_linear b v)
      right_linear := fun b (v : D.q) => Subtype.ext ((C.module_operator a).right_linear b v)
      pairing := fun (v : D.p) (w : D.q) => (C.module_operator a).pairing v w }

def SubData.op {P : BanachPair.{0, _, w, w} ℂ B} (D : SubData P) (T : P.Operator)
    (h₁ : ∀ v ∈ D.p, T.1 v ∈ D.p) (h₂ : ∀ v ∈ D.q, T.2 v ∈ D.q) : D.pair.Operator :=
  (restrictCLM D.p T.1 h₁, restrictCLM D.q T.2 h₂)

theorem SubData.operator_ext {P : BanachPair.{0, _, w, w} ℂ B} (D : SubData P)
    {T S : (D.p →L[ℂ] D.p) × (D.q →L[ℂ] D.q)}
    (h₁ : ∀ v, (T.1 v : P.Left) = S.1 v) (h₂ : ∀ v, (T.2 v : P.Right) = S.2 v) : T = S :=
  Prod.ext (ContinuousLinearMap.ext fun v => Subtype.ext (h₁ v))
    (ContinuousLinearMap.ext fun v => Subtype.ext (h₂ v))

theorem SubData.op_isModuleOperator {P : BanachPair.{0, _, w, w} ℂ B} (D : SubData P) {T : P.Operator}
    (h₁ : ∀ v ∈ D.p, T.1 v ∈ D.p) (h₂ : ∀ v ∈ D.q, T.2 v ∈ D.q) (hT : P.IsModuleOperator T) :
    D.pair.IsModuleOperator (D.op T h₁ h₂) where
  left_linear b (v : D.p) := Subtype.ext (hT.left_linear b v)
  right_linear b (v : D.q) := Subtype.ext (hT.right_linear b v)
  pairing (v : D.p) (w : D.q) := hT.pairing v w

end SubPair

section C0

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def c0Sub (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] : Submodule ℂ C(I, V) where
  carrier := {f | f 0 = 0}
  add_mem' {f g} hf hg := by
    change f 0 + g 0 = 0
    rw [show f 0 = 0 from hf, show g 0 = 0 from hg, add_zero]
  zero_mem' := rfl
  smul_mem' c f hf := by
    change c • f 0 = 0
    rw [show f 0 = 0 from hf, smul_zero]

theorem mem_c0Sub {f : C(I, V)} : f ∈ c0Sub V ↔ f 0 = 0 := Iff.rfl

theorem isClosed_c0Sub : IsClosed (c0Sub V : Set C(I, V)) :=
  isClosed_eq (continuous_eval_const 0) continuous_const

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]

theorem mem_closure_c0Span (act : B →L[ℂ] V →L[ℂ] V)
    (h : Dense (Submodule.span ℂ {x | ∃ b ∈ (Set.univ : Set B), ∃ y, act b y = x} : Set V))
    (t : I) (ξ : C(I, V)) (hξ₀ : ξ 0 = 0) (hξ : ξ t = 0) :
    ξ ∈ closure (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y ∈ c0Sub V,
      sectionBilinear act b y = x} : Set C(I, V)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, -, hδ⟩ := exists_cutoff_approx ξ 0 t hξ₀ hξ hε
  obtain ⟨η, hη, hξη⟩ := Metric.mem_closure_iff.mp (dense_pathSpan act h ξ) (ε / 2) (by positivity)
  rw [dist_eq_norm] at hξη
  refine ⟨scalarPath (cutoff 0 δ * cutoff t δ) η, ?_, by rw [dist_eq_norm]; exact hδ η hξη⟩
  have key : ∀ η ∈ Submodule.span ℂ {x | ∃ b ∈ (Set.univ : Set C(I, B)), ∃ y, sectionBilinear act b y = x},
      scalarPath (cutoff 0 δ * cutoff t δ) η ∈ Submodule.span ℂ {x | ∃ b ∈ {b : C(I, B) | b t = 0},
        ∃ y ∈ c0Sub V, sectionBilinear act b y = x} := by
    intro η hη
    induction hη using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, -, y, rfl⟩ := hv
      refine Submodule.subset_span ⟨scalarPath (cutoff t δ) b, ?_, scalarPath (cutoff 0 δ) y, ?_, ?_⟩
      · change cutoff t δ t • b t = 0
        rw [cutoff_self, zero_smul]
      · change cutoff 0 δ 0 • y 0 = 0
        rw [cutoff_self, zero_smul]
      · apply ContinuousMap.ext
        intro s
        change act (cutoff t δ s • b s) (cutoff 0 δ s • y s) = (cutoff 0 δ s * cutoff t δ s) • act (b s) (y s)
        rw [map_smul, map_smul, smul_apply, smul_smul, mul_comm]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  exact key η hη

end C0

section C0Cycle

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}

abbrev c0Data (E : BanachPair.{0, _, w, w} ℂ B) : SubData E.pathPair where
  p := c0Sub E.Left
  q := c0Sub E.Right
  closed_p := isClosed_c0Sub
  closed_q := isClosed_c0Sub
  left_mem b (v : C(I, E.Left)) hv := by
    change E.left (b 0) (v 0) = 0
    rw [mem_c0Sub.mp hv, map_zero]
  right_mem b (v : C(I, E.Right)) hv := by
    change E.right (b 0) (v 0) = 0
    rw [mem_c0Sub.mp hv, map_zero]

theorem c0Data_invariant (E : BanachPair.{0, _, w, w} ℂ B) (C : WeightedPairedCovariance α β L E) :
    (c0Data E).Invariant (pathCovariance C) where
  group_left g (v : C(I, E.Left)) hv := by
    change C.group.leftAction.action g (v 0) = 0
    rw [mem_c0Sub.mp hv, map_zero]
  group_right g (v : C(I, E.Right)) hv := by
    change C.group.rightAction.action g (v 0) = 0
    rw [mem_c0Sub.mp hv, map_zero]
  source_left a (v : C(I, E.Left)) hv := by
    change C.left a (v 0) = 0
    rw [mem_c0Sub.mp hv, map_zero]
  source_right a (v : C(I, E.Right)) hv := by
    change C.right.representation a (v 0) = 0
    rw [mem_c0Sub.mp hv, map_zero]

def c0Op (E : BanachPair.{0, _, w, w} ℂ B) (T : E.Operator) : (c0Data E).pair.Operator :=
  (restrictCLM (c0Sub E.Left) (pw T.1) fun v hv => by
      change T.1 (v 0) = 0
      rw [mem_c0Sub.mp hv, map_zero],
    restrictCLM (c0Sub E.Right) (pw T.2) fun v hv => by
      change T.2 (v 0) = 0
      rw [mem_c0Sub.mp hv, map_zero])

theorem c0_operator_ext {E : BanachPair.{0, _, w, w} ℂ B} {T S : (c0Data E).pair.Operator}
    (h₁ : ∀ (v : c0Sub E.Left) (t : I),
      (Subtype.val (T.1 v) : C(I, E.Left)) t = (Subtype.val (S.1 v) : C(I, E.Left)) t)
    (h₂ : ∀ (v : c0Sub E.Right) (t : I),
      (Subtype.val (T.2 v) : C(I, E.Right)) t = (Subtype.val (S.2 v) : C(I, E.Right)) t) : T = S :=
  Prod.ext (ContinuousLinearMap.ext fun v => Subtype.ext (ContinuousMap.ext (h₁ v)))
    (ContinuousLinearMap.ext fun v => Subtype.ext (ContinuousMap.ext (h₂ v)))

theorem c0Op_isModuleOperator (E : BanachPair.{0, _, w, w} ℂ B) {T : E.Operator}
    (hT : E.IsModuleOperator T) : (c0Data E).pair.IsModuleOperator (c0Op E T) where
  left_linear b (v : c0Sub E.Left) := Subtype.ext (ContinuousMap.ext fun t =>
    hT.left_linear (b t) ((v : C(I, E.Left)) t))
  right_linear b (v : c0Sub E.Right) := Subtype.ext (ContinuousMap.ext fun t =>
    hT.right_linear (b t) ((v : C(I, E.Right)) t))
  pairing (v : c0Sub E.Left) (w : c0Sub E.Right) := ContinuousMap.ext fun t =>
    hT.pairing ((v : C(I, E.Left)) t) ((w : C(I, E.Right)) t)

theorem leftSpan_subset_univ (E : BanachPair.{0, _, w, w} ℂ B) (S : Set B) :
    (leftSpan E S : Set E.Left) ⊆ leftSpan E Set.univ := fun _ hz =>
  (Submodule.span_mono (fun _ ⟨b, _, y, hy⟩ => ⟨b, Set.mem_univ _, y, hy⟩) :
    leftSpan E S ≤ leftSpan E Set.univ) hz

theorem rightSpan_subset_univ (E : BanachPair.{0, _, w, w} ℂ B) (S : Set B) :
    (rightSpan E S : Set E.Right) ⊆ rightSpan E Set.univ := fun _ hz =>
  (Submodule.span_mono (fun _ ⟨b, _, y, hy⟩ => ⟨b, Set.mem_univ _, y, hy⟩) :
    rightSpan E S ≤ rightSpan E Set.univ) hz

theorem c0_mem_closure_leftSpan (E : BanachPair.{0, _, w, w} ℂ B)
    (hE : Dense (leftSpan E Set.univ : Set E.Left)) (t : I) (ξ : c0Sub E.Left)
    (hξ : (ξ : C(I, E.Left)) t = 0) :
    ξ ∈ closure (leftSpan (c0Data E).pair {b | b t = 0} : Set (c0Data E).pair.Left) := by
  have hmap : ∀ z ∈ Submodule.span ℂ {x | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y ∈ c0Sub E.Left,
      sectionBilinear E.left b y = x},
      ∃ w : c0Sub E.Left, w ∈ leftSpan (c0Data E).pair {b | b t = 0} ∧ (w : C(I, E.Left)) = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, y, hy, rfl⟩ := hv
      exact ⟨(c0Data E).pair.left b ⟨y, hy⟩, ⟨Submodule.subset_span ⟨b, hb, ⟨y, hy⟩, rfl⟩, rfl⟩⟩
    | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨w₁, hw₁, rfl⟩ := hu
      obtain ⟨w₂, hw₂, rfl⟩ := hv
      exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, rfl⟩
    | smul c u _ hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      exact ⟨c • w, Submodule.smul_mem _ c hw, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp
    (mem_closure_c0Span E.left hE t (ξ : C(I, E.Left)) ξ.2 hξ) ε hε
  obtain ⟨w, hw, rfl⟩ := hmap z hz
  exact ⟨w, hw, hd⟩

theorem c0_mem_closure_rightSpan (E : BanachPair.{0, _, w, w} ℂ B)
    (hE : Dense (rightSpan E Set.univ : Set E.Right)) (t : I) (ξ : c0Sub E.Right)
    (hξ : (ξ : C(I, E.Right)) t = 0) :
    ξ ∈ closure (rightSpan (c0Data E).pair {b | b t = 0} : Set (c0Data E).pair.Right) := by
  have hmap : ∀ z ∈ Submodule.span ℂ {x | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y ∈ c0Sub E.Right,
      sectionBilinear E.right b y = x},
      ∃ w : c0Sub E.Right, w ∈ rightSpan (c0Data E).pair {b | b t = 0} ∧ (w : C(I, E.Right)) = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, y, hy, rfl⟩ := hv
      exact ⟨(c0Data E).pair.right b ⟨y, hy⟩, ⟨Submodule.subset_span ⟨b, hb, ⟨y, hy⟩, rfl⟩, rfl⟩⟩
    | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨w₁, hw₁, rfl⟩ := hu
      obtain ⟨w₂, hw₂, rfl⟩ := hv
      exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, rfl⟩
    | smul c u _ hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      exact ⟨c • w, Submodule.smul_mem _ c hw, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp
    (mem_closure_c0Span E.right hE t (ξ : C(I, E.Right)) ξ.2 hξ) ε hε
  obtain ⟨w, hw, rfl⟩ := hmap z hz
  exact ⟨w, hw, hd⟩

theorem zeroPair_left_eq (u v : (BanachCycle.zero.{w} α β L).E.Left) : u = v :=
  Subsingleton.elim (α := (zeroPair.{w} (B := B)).Left) u v

theorem zeroPair_right_eq (u v : (BanachCycle.zero.{w} α β L).E.Right) : u = v :=
  Subsingleton.elim (α := (zeroPair.{w} (B := B)).Right) u v

structure BanachCycle.Degenerate (x : BanachCycle.{w} α β L) : Prop where
  commute (a : A) : composeOperator x.op (x.cov.sourceOperator a) =
    composeOperator (x.cov.sourceOperator a) x.op
  square (a : A) : composeOperator (composeOperator x.op x.op - operatorId x.E) (x.cov.sourceOperator a) = 0
  invariant (g : G) (a : A) :
    composeOperator (x.cov.group.translate g x.op - x.op) (x.cov.sourceOperator a) = 0

def BanachCycle.c0Cov (x : BanachCycle.{w} α β L) :
    WeightedPairedCovariance α (sectionAction (J := I) β) L (c0Data x.E).pair :=
  (c0Data x.E).covariance (pathCovariance x.cov) (c0Data_invariant x.E x.cov)

namespace BanachCycle.Degenerate

variable {x : BanachCycle.{w} α β L} (hx : x.Degenerate)
include hx

theorem commutator_zero (a : A) :
    composeOperator (E := (c0Data x.E).pair) (c0Op x.E x.op) (x.c0Cov.sourceOperator a) -
      composeOperator (E := (c0Data x.E).pair) (x.c0Cov.sourceOperator a) (c0Op x.E x.op) = 0 :=
  c0_operator_ext
    (fun v t => sub_eq_zero.mpr (congrArg (fun T : x.E.Operator => T.1 ((v : C(I, x.E.Left)) t))
      (hx.commute a)))
    (fun v t => sub_eq_zero.mpr (congrArg (fun T : x.E.Operator => T.2 ((v : C(I, x.E.Right)) t))
      (hx.commute a)))

theorem conj_zero (g : G) (a : A) :
    composeOperator (E := (c0Data x.E).pair) (x.c0Cov.group.translate g (c0Op x.E x.op) -
      c0Op x.E x.op) (x.c0Cov.sourceOperator a) = 0 :=
  c0_operator_ext
    (fun v t => congrArg (fun T : x.E.Operator => T.1 ((v : C(I, x.E.Left)) t)) (hx.invariant g a))
    (fun v t => congrArg (fun T : x.E.Operator => T.2 ((v : C(I, x.E.Right)) t)) (hx.invariant g a))

theorem square_zero (a : A) :
    composeOperator (E := (c0Data x.E).pair) (composeOperator (E := (c0Data x.E).pair)
      (c0Op x.E x.op) (c0Op x.E x.op) - operatorId (c0Data x.E).pair) (x.c0Cov.sourceOperator a) = 0 :=
  c0_operator_ext
    (fun v t => congrArg (fun T : x.E.Operator => T.1 ((v : C(I, x.E.Left)) t)) (hx.square a))
    (fun v t => congrArg (fun T : x.E.Operator => T.2 ((v : C(I, x.E.Right)) t)) (hx.square a))

def cycle : BanachCycle.{w} α (sectionAction (J := I) β) L where
  E := (c0Data x.E).pair
  cov := x.c0Cov
  dense_left ξ := closure_mono (leftSpan_subset_univ _ _)
    (c0_mem_closure_leftSpan x.E x.dense_left 0 ξ (ξ : c0Sub x.E.Left).2)
  dense_right ξ := closure_mono (rightSpan_subset_univ _ _)
    (c0_mem_closure_rightSpan x.E x.dense_right 0 ξ (ξ : c0Sub x.E.Right).2)
  grading := c0Op x.E x.grading
  grading_module := c0Op_isModuleOperator x.E x.grading_module
  grading_sq := c0_operator_ext
    (fun v t => congrArg (fun T : x.E.Operator => T.1 ((v : C(I, x.E.Left)) t)) x.grading_sq)
    (fun v t => congrArg (fun T : x.E.Operator => T.2 ((v : C(I, x.E.Right)) t)) x.grading_sq)
  grading_source a := c0_operator_ext
    (fun v t => congrArg (fun T : x.E.Operator => T.1 ((v : C(I, x.E.Left)) t)) (x.grading_source a))
    (fun v t => congrArg (fun T : x.E.Operator => T.2 ((v : C(I, x.E.Right)) t)) (x.grading_source a))
  grading_translate g := c0_operator_ext
    (fun v t => congrArg (fun T : x.E.Operator => T.1 ((v : C(I, x.E.Left)) t)) (x.grading_translate g))
    (fun v t => congrArg (fun T : x.E.Operator => T.2 ((v : C(I, x.E.Right)) t)) (x.grading_translate g))
  op := c0Op x.E x.op
  op_module := c0Op_isModuleOperator x.E x.op_module
  op_odd := c0_operator_ext
    (fun v t => congrArg (fun T : x.E.Operator => T.1 ((v : C(I, x.E.Left)) t)) x.op_odd)
    (fun v t => congrArg (fun T : x.E.Operator => T.2 ((v : C(I, x.E.Right)) t)) x.op_odd)
  defects :=
    { commutator := fun a => by
        rw [hx.commutator_zero a]
        exact Submodule.zero_mem _
      localizedConjugate := fun g a => by
        rw [hx.conj_zero g a]
        exact Submodule.zero_mem _
      continuous_localizedConjugate := fun a => by
        have h : (fun g => composeOperator (E := (c0Data x.E).pair) (x.c0Cov.group.translate g
            (c0Op x.E x.op) - c0Op x.E x.op) (x.c0Cov.sourceOperator a)) = fun _ => 0 :=
          funext fun g => hx.conj_zero g a
        rw [h]
        exact continuous_const }
  square a := by
    rw [hx.square_zero a]
    exact Submodule.zero_mem _

def ramp : C(I, ℂ) := ⟨fun s => ((s : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

def evalOne : hx.cycle.Evaluation 1 x where
  left := (ContinuousMap.evalCLM ℂ 1 : C(I, x.E.Left) →L[ℂ] x.E.Left).comp (c0Sub x.E.Left).subtypeL
  right := (ContinuousMap.evalCLM ℂ 1 : C(I, x.E.Right) →L[ℂ] x.E.Right).comp (c0Sub x.E.Right).subtypeL
  left_surjective v := ⟨⟨weightedConstant ramp v, by
      change ((0 : ℝ) : ℂ) • v = 0
      rw [Complex.ofReal_zero, zero_smul]⟩, by
      change ((1 : ℝ) : ℂ) • v = v
      rw [Complex.ofReal_one, one_smul]⟩
  right_surjective v := ⟨⟨weightedConstant ramp v, by
      change ((0 : ℝ) : ℂ) • v = 0
      rw [Complex.ofReal_zero, zero_smul]⟩, by
      change ((1 : ℝ) : ℂ) • v = v
      rw [Complex.ofReal_one, one_smul]⟩
  left_ker ξ hξ := c0_mem_closure_leftSpan x.E x.dense_left 1 ξ hξ
  right_ker y hy := c0_mem_closure_rightSpan x.E x.dense_right 1 y hy
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

def evalZero : hx.cycle.Evaluation 0 (BanachCycle.zero.{w} α β L) where
  left := 0
  right := 0
  left_surjective _ := ⟨0, zeroPair_left_eq _ _⟩
  right_surjective _ := ⟨0, zeroPair_right_eq _ _⟩
  left_ker ξ _ := c0_mem_closure_leftSpan x.E x.dense_left 0 ξ (ξ : c0Sub x.E.Left).2
  right_ker y _ := c0_mem_closure_rightSpan x.E x.dense_right 0 y (y : c0Sub x.E.Right).2
  left_coeff _ _ := zeroPair_left_eq _ _
  right_coeff _ _ := zeroPair_right_eq _ _
  pairing (ξ : c0Sub x.E.Left) (y : c0Sub x.E.Right) := by
    change (0 : B) = x.E.pairing ((ξ : C(I, x.E.Left)) 0) ((y : C(I, x.E.Right)) 0)
    rw [mem_c0Sub.mp ξ.2, map_zero, zero_apply]
  left_group _ _ := zeroPair_left_eq _ _
  right_group _ _ := zeroPair_right_eq _ _
  left_source _ _ := zeroPair_left_eq _ _
  right_source _ _ := zeroPair_right_eq _ _
  left_grading _ := zeroPair_left_eq _ _
  right_grading _ := zeroPair_right_eq _ _
  left_op _ := zeroPair_left_eq _ _
  right_op _ := zeroPair_right_eq _ _

def homotopy : BanachHomotopy (BanachCycle.zero.{w} α β L) x := ⟨hx.cycle, hx.evalZero, hx.evalOne⟩

theorem toKK_eq_zero : x.toKK = (BanachCycle.zero.{w} α β L).toKK :=
  (BanachCycle.toKK_eq_of_homotopy hx.homotopy).symm

end BanachCycle.Degenerate

end C0Cycle

end Bost.Lafforgue
