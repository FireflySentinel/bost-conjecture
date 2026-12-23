module

public import Bost.Graph.Cells.Family
public import Bost.KTheory.Suspension
public import Bost.LocallyCompact.CellEvaluation

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty
open Bost.Analytic Bost.KTheory Bost.LocallyCompact.CellBoundary Function

namespace Bost.Graph.Cells

universe v

namespace Suspend

variable {Q : Type} [Fintype Q] [DecidableEq Q]

section Shapes

variable (sh : Shape Q)

omit [Fintype Q] in
theorem pinAt_proj_of_ne {q r : Q} (h : r ≠ q) (x : Q → I) :
    (sh.pinAt q).proj x r = sh.proj x r := by
  simp [Shape.proj, Shape.pinAt, h]

omit [Fintype Q] in
theorem pinAt_proj_self (q : Q) (x : Q → I) : (sh.pinAt q).proj x q = 1 := by
  simp [Shape.proj, Shape.pinAt]

omit [Fintype Q] in
theorem proj_update_of_ne {q r : Q} (h : r ≠ q) (x : Q → I) (t : I) :
    sh.proj (update x q t) r = sh.proj x r := by
  simp [Shape.proj, h]

omit [Fintype Q] in
theorem pinAt_proj_proj (q : Q) (x : Q → I) :
    (sh.pinAt q).proj (sh.proj x) = (sh.pinAt q).proj x := by
  funext r
  by_cases h : r = q
  · subst h
    rw [pinAt_proj_self, pinAt_proj_self]
  · rw [pinAt_proj_of_ne sh h, pinAt_proj_of_ne sh h, sh.proj_proj]

omit [Fintype Q] in
theorem update_pinAt_proj {q : Q} (hq : q ∉ sh.pin) (x : Q → I) (t : I) :
    update ((sh.pinAt q).proj x) q t = sh.proj (update x q t) := by
  funext r
  by_cases h : r = q
  · subst h
    rw [update_self, sh.proj_apply_of_notMem _ hq, update_self]
  · rw [update_of_ne h, pinAt_proj_of_ne sh h, proj_update_of_ne sh h]

omit [Fintype Q] in
theorem pinAt_proj_update (q : Q) (x : Q → I) (t : I) :
    (sh.pinAt q).proj (update x q t) = (sh.pinAt q).proj x := by
  funext r
  by_cases h : r = q
  · subst h
    rw [pinAt_proj_self, pinAt_proj_self]
  · rw [pinAt_proj_of_ne sh h, pinAt_proj_of_ne sh h, proj_update_of_ne sh h]

theorem act_pinAt {q : Q} (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (x : Q → I) :
    (sh.pinAt q).act x = sh.act x := by
  ext r
  rw [Shape.mem_act, Shape.mem_act]
  change sh.θ r ≤ ((sh.pinAt q).proj x r : ℝ) ↔ sh.θ r ≤ (sh.proj x r : ℝ)
  by_cases h : r = q
  · subst h
    rw [pinAt_proj_self, sh.proj_apply_of_notMem x hq, Set.Icc.coe_one]
    have h0 : (0 : ℝ) ≤ x r := (x r).2.1
    have h1 : (x r : ℝ) ≤ 1 := (x r).2.2
    rcases hθ with hθ | hθ
    · exact ⟨fun _ => hθ.trans h0, fun _ => hθ.trans zero_le_one⟩
    · exact ⟨fun h' => absurd h' (not_le.mpr hθ), fun h' => absurd (h'.trans h1) (not_le.mpr hθ)⟩
  · rw [pinAt_proj_of_ne sh h]

theorem pinAt_act_update (q : Q) (x : Q → I) (t : I) :
    (sh.pinAt q).act (update x q t) = (sh.pinAt q).act x := by
  ext r
  rw [Shape.mem_act, Shape.mem_act, pinAt_proj_update]

omit [Fintype Q] in
theorem vanish_update {q : Q} (hZ : ¬ sh.InZ q) {x : Q → I} (hx : (sh.pinAt q).Vanish x)
    (t : I) : sh.Vanish (update x q t) := by
  unfold Shape.Vanish at hx ⊢
  rcases hx with ⟨r, hr, hx⟩ | ⟨Z, hZ', hx⟩
  · have hrq : r ≠ q := fun h => hr (h ▸ Finset.mem_insert_self _ _)
    have hrp : r ∉ sh.pin := fun h => hr (Finset.mem_insert_of_mem h)
    refine Or.inl ⟨r, hrp, ?_⟩
    rw [update_of_ne hrq]
    exact hx
  · refine Or.inr ⟨Z, hZ', fun r hr => ?_⟩
    have hrq : r ≠ q := fun h => hZ ⟨Z, hZ', h ▸ hr⟩
    rw [proj_update_of_ne sh hrq, ← pinAt_proj_of_ne sh hrq]
    exact hx r hr

omit [Fintype Q] in
theorem vanish_cases {q : Q} (hZ : ¬ sh.InZ q) {x : Q → I} (hx : sh.Vanish x) :
    (x q = 0 ∨ x q = 1) ∨ (sh.pinAt q).Vanish x := by
  unfold Shape.Vanish at hx ⊢
  rcases hx with ⟨r, hr, hx⟩ | ⟨Z, hZ', hx⟩
  · by_cases hrq : r = q
    · subst hrq
      exact Or.inl (hx.imp id And.left)
    · exact Or.inr (Or.inl ⟨r, fun h => (Finset.mem_insert.mp h).elim hrq hr, hx⟩)
  · refine Or.inr (Or.inr ⟨Z, hZ', fun r hr => ?_⟩)
    have hrq : r ≠ q := fun h => hZ ⟨Z, hZ', h ▸ hr⟩
    rw [pinAt_proj_of_ne sh hrq]
    exact hx r hr

end Shapes

section Maps

variable {E : Type v} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] {𝒜 : Finset Q → NonUnitalSubalgebra ℂ E} {sh : Shape Q} {q : Q}

def slice (q : Q) (φ : C(Q → I, E)) : C(I, C(Q → I, E)) :=
  (φ.comp ⟨fun p : I × (Q → I) => update p.2 q p.1,
    continuous_snd.update q continuous_fst⟩).curry

omit [Fintype Q] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem slice_apply (q : Q) (φ : C(Q → I, E)) (t : I) (x : Q → I) :
    slice q φ t x = φ (update x q t) := rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem slice_mem (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q)
    {φ : C(Q → I, E)} (hφ : φ ∈ sections 𝒜 sh) (t : I) :
    slice q φ t ∈ sections 𝒜 (sh.pinAt q) := by
  obtain ⟨h1, h2, h3⟩ := mem_sections.mp hφ
  refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [slice_apply, slice_apply, update_pinAt_proj sh hq, h1]
  · rw [slice_apply]
    exact h2 _ (vanish_update sh hZ hx t)
  · rw [slice_apply, ← pinAt_act_update sh q x t, act_pinAt sh hq hθ]
    exact h3 _

def sliceB (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q)
    (φ : sections 𝒜 sh) : C(Fin 1 → I, sections 𝒜 (sh.pinAt q)) :=
  ⟨fun w => ⟨slice q (φ : C(Q → I, E)) (w 0), slice_mem hq hθ hZ φ.2 (w 0)⟩, by
    have h : Continuous fun w : Fin 1 → I => slice q (φ : C(Q → I, E)) (w 0) :=
      (slice q (φ : C(Q → I, E))).continuous.comp (continuous_apply (0 : Fin 1))
    exact h.subtype_mk _⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem sliceB_apply (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q)
    (φ : sections 𝒜 sh) (w : Fin 1 → I) (x : Q → I) :
    (sliceB hq hθ hZ φ w : C(Q → I, E)) x = (φ : C(Q → I, E)) (update x q (w 0)) := rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem sliceB_boundary (hq : q ∉ sh.pin) (hopen : q ∉ sh.open1)
    (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q) (φ : sections 𝒜 sh) :
    ∀ w ∉ cubeInterior (Fin 1), sliceB hq hθ hZ φ w = 0 := by
  intro w hw
  obtain ⟨i, hi⟩ := mem_boundary_of_notMem hw
  have hi0 : w 0 = 0 ∨ w 0 = 1 := by rwa [Subsingleton.elim i 0] at hi
  apply Subtype.ext
  refine ContinuousMap.ext fun x => ?_
  change (φ : C(Q → I, E)) (update x q (w 0)) = 0
  apply (mem_sections.mp φ.2).2.1
  unfold Shape.Vanish
  refine Or.inl ⟨q, hq, ?_⟩
  rw [update_self]
  rcases hi0 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hopen⟩

def fwd (hq : q ∉ sh.pin) (hopen : q ∉ sh.open1) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q)
    (hZ : ¬ sh.InZ q) :
    sections 𝒜 sh →ₙₐ[ℂ] C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q)) where
  toFun φ := restrictInterior (sliceB hq hθ hZ φ) (sliceB_boundary hq hopen hθ hZ φ)
  map_smul' c φ := by
    refine ZeroAtInftyContinuousMap.ext fun w => Subtype.ext (ContinuousMap.ext fun x => ?_)
    rfl
  map_zero' := by
    refine ZeroAtInftyContinuousMap.ext fun w => Subtype.ext (ContinuousMap.ext fun x => ?_)
    rfl
  map_add' φ ψ := by
    refine ZeroAtInftyContinuousMap.ext fun w => Subtype.ext (ContinuousMap.ext fun x => ?_)
    rfl
  map_mul' φ ψ := by
    refine ZeroAtInftyContinuousMap.ext fun w => Subtype.ext (ContinuousMap.ext fun x => ?_)
    rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem fwd_apply (hq : q ∉ sh.pin) (hopen : q ∉ sh.open1) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q)
    (hZ : ¬ sh.InZ q) (φ : sections 𝒜 sh) :
    fwd (𝒜 := 𝒜) hq hopen hθ hZ φ = restrictInterior (sliceB (𝒜 := 𝒜) hq hθ hZ φ)
      (sliceB_boundary hq hopen hθ hZ φ) := rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem norm_fwd_le (hq : q ∉ sh.pin) (hopen : q ∉ sh.open1) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q)
    (hZ : ¬ sh.InZ q) (φ : sections 𝒜 sh) : ‖fwd (𝒜 := 𝒜) hq hopen hθ hZ φ‖ ≤ ‖φ‖ := by
  change ‖(fwd (𝒜 := 𝒜) hq hopen hθ hZ φ).toBCF‖ ≤ ‖(φ : C(Q → I, E))‖
  refine (BoundedContinuousFunction.norm_le (norm_nonneg (φ : C(Q → I, E)))).mpr fun w => ?_
  change ‖(sliceB hq hθ hZ φ w.val : C(Q → I, E))‖ ≤ ‖(φ : C(Q → I, E))‖
  refine (ContinuousMap.norm_le _ (norm_nonneg (φ : C(Q → I, E)))).mpr fun x => ?_
  exact ContinuousMap.norm_coe_le_norm (φ : C(Q → I, E)) (update x q (w.val 0))

def ev (g : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) (x : Q → I) :
    sections 𝒜 (sh.pinAt q) :=
  evaluateInterior (𝕜 := ℂ) (A := sections 𝒜 (sh.pinAt q)) (isOpen_cubeInterior (Fin 1))
    (fun _ => x q) g

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem continuous_ev (g : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) :
    Continuous (ev g) := by
  have h : Continuous fun x : Q → I => ((fun _ : Fin 1 => x q), g) :=
    (continuous_pi fun _ => continuous_apply q).prodMk continuous_const
  exact (continuous_evaluateInterior (𝕜 := ℂ) (A := sections 𝒜 (sh.pinAt q))
    (isOpen_cubeInterior (Fin 1))).comp h

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem ev_of_boundary (g : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) {x : Q → I}
    (h : x q = 0 ∨ x q = 1) : ev g x = 0 :=
  extendZeroC0_apply_of_notMem (isOpen_cubeInterior (Fin 1)) g (fun _ => x q)
    (fun hi => hi ⟨0, h⟩)

def lift (g : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) : C(Q → I, E) :=
  ⟨fun x => (ev g x : C(Q → I, E)) x,
    (continuous_subtype_val.comp (continuous_ev g)).eval continuous_id⟩

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem lift_apply (g : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) (x : Q → I) :
    lift g x = (ev g x : C(Q → I, E)) x := rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem lift_mem (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q)
    (g : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) : lift g ∈ sections 𝒜 sh := by
  refine mem_sections.mpr ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [lift_apply, lift_apply]
    have he : ev g (sh.proj x) = ev g x := by
      unfold ev
      rw [sh.proj_apply_of_notMem x hq]
    rw [he]
    obtain ⟨h1, -, -⟩ := mem_sections.mp (ev g x).2
    rw [← h1 (sh.proj x), pinAt_proj_proj, h1 x]
  · rw [lift_apply]
    rcases vanish_cases sh hZ hx with h | h
    · rw [ev_of_boundary g h]
      rfl
    · exact (mem_sections.mp (ev g x).2).2.1 x h
  · rw [lift_apply, ← act_pinAt sh hq hθ x]
    exact (mem_sections.mp (ev g x).2).2.2 x

def bwd (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q) :
    C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q)) →ₙₐ[ℂ] sections 𝒜 sh where
  toFun g := ⟨lift g, lift_mem hq hθ hZ g⟩
  map_smul' c g := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change lift (c • g) x = c • lift g x
    rw [lift_apply, lift_apply]
    unfold ev
    rw [map_smul]
    rfl
  map_zero' := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change lift (0 : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) x = 0
    rw [lift_apply]
    unfold ev
    rw [map_zero]
    rfl
  map_add' g h := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change lift (g + h) x = lift g x + lift h x
    rw [lift_apply, lift_apply, lift_apply]
    unfold ev
    rw [map_add]
    rfl
  map_mul' g h := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change lift (g * h) x = lift g x * lift h x
    rw [lift_apply, lift_apply, lift_apply]
    unfold ev
    rw [map_mul]
    rfl

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem norm_bwd_le (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q)
    (g : C₀(cubeInterior (Fin 1), sections 𝒜 (sh.pinAt q))) :
    ‖bwd (𝒜 := 𝒜) hq hθ hZ g‖ ≤ ‖g‖ := by
  change ‖lift g‖ ≤ ‖g‖
  refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x => ?_
  rw [lift_apply]
  have h1 : ‖((ev g x : sections 𝒜 (sh.pinAt q)) : C(Q → I, E)) x‖ ≤
      ‖((ev g x : sections 𝒜 (sh.pinAt q)) : C(Q → I, E))‖ :=
    ContinuousMap.norm_coe_le_norm _ x
  exact h1.trans (norm_evaluateInterior_le (𝕜 := ℂ) (A := sections 𝒜 (sh.pinAt q))
    (isOpen_cubeInterior (Fin 1)) _ g)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem bwd_fwd (hq : q ∉ sh.pin) (hopen : q ∉ sh.open1) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q)
    (hZ : ¬ sh.InZ q) (φ : sections 𝒜 sh) : bwd (𝒜 := 𝒜) hq hθ hZ (fwd hq hopen hθ hZ φ) = φ := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change lift (fwd (𝒜 := 𝒜) hq hopen hθ hZ φ) x = (φ : C(Q → I, E)) x
  rw [lift_apply]
  unfold ev
  rw [fwd_apply, evaluateInterior_restrictInterior, sliceB_apply]
  exact congrArg _ (update_eq_self q x)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem continuous_fwd (hq : q ∉ sh.pin) (hopen : q ∉ sh.open1) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q)
    (hZ : ¬ sh.InZ q) : Continuous (fwd (𝒜 := 𝒜) hq hopen hθ hZ) :=
  AddMonoidHomClass.continuous_of_bound (fwd (𝒜 := 𝒜) hq hopen hθ hZ) 1 fun φ => by
    rw [one_mul]
    exact norm_fwd_le hq hopen hθ hZ φ

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem continuous_bwd (hq : q ∉ sh.pin) (hθ : sh.θ q ≤ 0 ∨ 1 < sh.θ q) (hZ : ¬ sh.InZ q) :
    Continuous (bwd (𝒜 := 𝒜) hq hθ hZ) :=
  AddMonoidHomClass.continuous_of_bound (bwd (𝒜 := 𝒜) hq hθ hZ) 1 fun g => by
    rw [one_mul]
    exact norm_bwd_le hq hθ hZ g

theorem suspension_trivialK {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (h : ∀ j : ℤ, TrivialK A j) (j : ℤ) :
    TrivialK C₀(cubeInterior (Fin 1), A) j := by
  unfold TrivialK at h ⊢
  have hbase := h (j + ((1 : ℕ) : ℤ))
  exact (suspensionK (𝕜 := ℂ) (A := A) 1 j).toEquiv.subsingleton

end Maps

end Suspend

open Suspend in
theorem suspendStep : SuspendStep.{v} := by
  intro Q _ _ E _ _ _ _ _ 𝒜 _ sh q hq hopen hθ hZ hK j
  have hS := suspension_trivialK hK j
  exact trivialK_of_retract (fwd (𝒜 := 𝒜) hq hopen hθ hZ) (bwd (𝒜 := 𝒜) hq hθ hZ)
    (continuous_fwd (𝒜 := 𝒜) hq hopen hθ hZ) (continuous_bwd (𝒜 := 𝒜) hq hθ hZ)
    (bwd_fwd (𝒜 := 𝒜) hq hopen hθ hZ) j hS

end Bost.Graph.Cells
