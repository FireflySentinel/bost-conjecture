module

public import Bost.Analytic.RelativeRepresentatives
public import Bost.Analytic.RelativeK
public import Bost.TopK.SizedMap

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop

namespace Bost.KTheory

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {E F QE QF : Type*} [NormedRing E] [NormedRing F] [NormedRing QE] [NormedRing QF]
    [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 F] [NormedAlgebra 𝕜 QE] [NormedAlgebra 𝕜 QF]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem normalized_transAt (q : E →A[𝕜] QE) {ι N : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq N] (i : N) {p p' : Cubes E ι N} (hp : IsNormalized q p)
    (hp' : IsNormalized q p') : IsNormalized q (transAt i p p') := by
  intro x
  simp only [transAt, GenLoop.coe_copy]
  change onProj q (if (x i : ℝ) ≤ 1 / 2 then _ else _) = _
  split
  · exact hp _
  · exact hp' _

theorem homotopic_of_eq {X : Type*} [TopologicalSpace X] {N : Type*} {x : X} {p p' : Ω^ N X x}
    (h : p = p') : GenLoop.Homotopic p p' :=
  h ▸ GenLoop.Homotopic.refl p

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem normalizeCube_eq_right (q : E →A[𝕜] QE) (s : QE →A[𝕜] E)
    (hqs : q.comp s = ContinuousAlgHom.id 𝕜 QE) {ι N : Type} [Fintype ι] [DecidableEq ι]
    {p : Cubes E ι N} (hp : IsNormalized q p) :
    normalizeCube q s hqs p = Cubes.right ι p :=
  GenLoop.ext _ _ fun x => normalizeProj_of_normalized q s hqs ⟨p x, hp x⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem homotopic_normalizeCube (q : E →A[𝕜] QE) (s : QE →A[𝕜] E)
    (hqs : q.comp s = ContinuousAlgHom.id 𝕜 QE) {ι N : Type} [Fintype ι] [DecidableEq ι]
    {p p' : Cubes E ι N} (h : GenLoop.Homotopic p p') :
    ∃ H : I × (N → I) → Proj E (ι ⊕ ι), Continuous H ∧
      (∀ z, onProj q (H z) = reference QE (ι ⊕ ι)) ∧
      (∀ x, H (0, x) = normalizeCube q s hqs p x) ∧ (∀ x, H (1, x) = normalizeCube q s hqs p' x) ∧
      (∀ t x, x ∈ Cube.boundary N → H (t, x) = reference E (ι ⊕ ι)) := by
  obtain ⟨H⟩ := h
  refine ⟨fun z => (normalizeProj q s hqs (H z)).val,
    continuous_subtype_val.comp ((continuous_normalizeProj q s hqs).comp H.continuous),
    fun z => (normalizeProj q s hqs (H z)).property, ?_, ?_, ?_⟩
  · intro x
    change (normalizeProj q s hqs (H (0, x))).val = _
    rw [H.apply_zero]
    rfl
  · intro x
    change (normalizeProj q s hqs (H (1, x))).val = _
    rw [H.apply_one]
    rfl
  · intro t x hx
    have he : H (t, x) = p x := H.prop' t x hx
    have hpx : p x = reference E ι := p.property x hx
    change (normalizeProj q s hqs (H (t, x))).val = _
    rw [he, hpx, normalizeProj_ref]
    rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem normalized_right (q : E →A[𝕜] QE) {ι N : Type} [Fintype ι] [DecidableEq ι] (κ : Type)
    [Fintype κ] [DecidableEq κ] {p : Cubes E ι N} (hp : IsNormalized q p) :
    IsNormalized q (Cubes.right κ p) := by
  intro x
  change onProj q (blockSum (p x) (reference E κ)) = _
  rw [onBlockSum, hp x, onProj_ref, blockSum_ref]

theorem classAt_right {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {j : ℤ} (a : ℕ) {ι : Type}
    [Fintype ι] [DecidableEq ι] (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : Cubes A ι (axis 𝕜 j (a + 1))) : classAt a (Cubes.right κ p) = classAt a p :=
  (congrArg (classAt a) (Cubes.inCoords_refl (Cubes.right κ p))).symm.trans
    (classAt_place a (Equiv.refl _) p)

structure CubeTransfer (qE : E →A[𝕜] QE) (qF : F →A[𝕜] QF) (j k : ℤ) where
  sec : QE →A[𝕜] E
  sec_spec : qE.comp sec = ContinuousAlgHom.id 𝕜 QE
  S : ℕ → ℕ → Prop
  start : ℕ
  succ : ∀ {m b : ℕ}, S m b → S (m + 1) (b + 1)
  unique : ∀ {m b b' : ℕ}, S m b → S m b' → b = b'
  exists_stage : ∀ {m : ℕ}, start ≤ m → ∃ b, S m b
  T : ∀ {m b : ℕ}, S m b → ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes E ι (axis 𝕜 j (m + 1))), IsNormalized qE p → Cubes F ι (axis 𝕜 k (b + 1))
  normalized : ∀ {m b : ℕ} (h : S m b) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p), IsNormalized qF (T h p hp)
  place : ∀ {m b : ℕ} (h : S m b) {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype α] [DecidableEq α] (e : ι ⊕ α ≃ κ)
    (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p),
    GenLoop.Homotopic (T h (Cubes.place e p) (normalized_place qE e hp)) (Cubes.place e (T h p hp))
  susp : ∀ {m b : ℕ} (h : S m b) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p),
    GenLoop.Homotopic (T (succ h) (Cubes.susp (𝕜 := 𝕜) p) (normalized_susp qE hp))
      (Cubes.susp (T h p hp))
  hom : ∀ {m b : ℕ} (h : S m b) {ι : Type} [Fintype ι] [DecidableEq ι]
    {p p' : Cubes E ι (axis 𝕜 j (m + 1))} (hp : IsNormalized qE p) (hp' : IsNormalized qE p')
    (H : I × (axis 𝕜 j (m + 1) → I) → Proj E ι), Continuous H →
    (∀ z, onProj qE (H z) = reference QE ι) → (∀ x, H (0, x) = p x) → (∀ x, H (1, x) = p' x) →
    (∀ t x, x ∈ Cube.boundary (axis 𝕜 j (m + 1)) → H (t, x) = reference E ι) →
    GenLoop.Homotopic (T h p hp) (T h p' hp')

namespace CubeTransfer

variable {qE : E →A[𝕜] QE} {qF : F →A[𝕜] QF} {j k : ℤ} (C : CubeTransfer qE qF j k)

def W {m b : ℕ} (h : C.S m b) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p) : K 𝕜 F k :=
  classAt b (C.T h p hp)

section

variable {m b : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem W_congr (h : C.S m b) {p p' : Cubes E ι (axis 𝕜 j (m + 1))} (he : p = p')
    (hp : IsNormalized qE p) (hp' : IsNormalized qE p') : C.W h p hp = C.W h p' hp' := by
  subst he
  rfl

theorem W_indep {b' : ℕ} (h : C.S m b) (h' : C.S m b') (p : Cubes E ι (axis 𝕜 j (m + 1)))
    (hp : IsNormalized qE p) : C.W h p hp = C.W h' p hp := by
  obtain rfl := C.unique h h'
  rfl

theorem W_place (h : C.S m b) {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α]
    [DecidableEq α] (e : ι ⊕ α ≃ κ) (p : Cubes E ι (axis 𝕜 j (m + 1)))
    (hp : IsNormalized qE p) (hp' : IsNormalized qE (Cubes.place e p)) :
    C.W h (Cubes.place e p) hp' = C.W h p hp := by
  unfold W
  exact (classAt_hom b (C.place h e p hp)).trans (classAt_place b e _)

theorem W_right (h : C.S m b) (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p)
    (hp' : IsNormalized qE (Cubes.right κ p)) :
    C.W h (Cubes.right κ p) hp' = C.W h p hp :=
  (C.W_congr h (Cubes.inCoords_refl (Cubes.right κ p)).symm hp' (normalized_place qE _ hp)).trans
    (C.W_place h _ p hp _)

theorem W_susp (h : C.S m b) (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p)
    (hp' : IsNormalized qE (Cubes.susp (𝕜 := 𝕜) p)) :
    C.W (C.succ h) (Cubes.susp (𝕜 := 𝕜) p) hp' = C.W h p hp := by
  unfold W
  exact (classAt_hom (b + 1) (C.susp h p hp)).trans (classAt_susp b _)

theorem W_hom (h : C.S m b) {p p' : Cubes E ι (axis 𝕜 j (m + 1))} (hp : IsNormalized qE p)
    (hp' : IsNormalized qE p') (hh : GenLoop.Homotopic p p') : C.W h p hp = C.W h p' hp' := by
  obtain ⟨H, hc, hn, h0, h1, hb⟩ := homotopic_normalizeCube qE C.sec C.sec_spec hh
  have hq := normalizeCube_normalized qE C.sec C.sec_spec p
  have hq' := normalizeCube_normalized qE C.sec C.sec_spec p'
  have hT := C.hom h hq hq' H hc hn h0 h1 hb
  have e₁ : C.W h (normalizeCube qE C.sec C.sec_spec p) hq = C.W h p hp := by
    have hr := normalizeCube_eq_right qE C.sec C.sec_spec hp
    have hpr : IsNormalized qE (Cubes.right ι p) := hr ▸ hq
    exact (C.W_congr h hr hq hpr).trans (C.W_right h ι p hp hpr)
  have e₂ : C.W h (normalizeCube qE C.sec C.sec_spec p') hq' = C.W h p' hp' := by
    have hr := normalizeCube_eq_right qE C.sec C.sec_spec hp'
    have hpr : IsNormalized qE (Cubes.right ι p') := hr ▸ hq'
    exact (C.W_congr h hr hq' hpr).trans (C.W_right h ι p' hp' hpr)
  rw [← e₁, ← e₂]
  exact classAt_hom b hT

end

theorem W_advance {m b : ℕ} (h : C.S m b) (p : Family 𝕜 E j m) (hp : IsNormalized qE p) :
    C.W (C.succ h) (advance p) (normalized_advance qE hp) = C.W h p hp :=
  (C.W_right (C.succ h) _ (Cubes.susp (𝕜 := 𝕜) p) (normalized_susp qE hp) _).trans
    (C.W_susp h p hp _)

theorem W_later {m b : ℕ} (hm : C.start ≤ m) (h : C.S m b) (p : Family 𝕜 E j m)
    (hp : IsNormalized qE p) : ∀ (m' : ℕ) (hmm : m ≤ m') (b' : ℕ) (h' : C.S m' b'),
    C.W h' (laterFamily hmm p) (normalized_laterFamily qE hp hmm) = C.W h p hp := by
  intro m' hmm
  induction m', hmm using Nat.le_induction with
  | base =>
    intro b' h'
    obtain rfl := C.unique h h'
    exact C.W_congr h (laterFamily_self p) _ hp
  | succ m' hmm ih =>
    intro b' h'
    obtain ⟨b'', h''⟩ := C.exists_stage (hm.trans hmm)
    have hs := C.succ h''
    rw [C.W_indep h' hs]
    have hl : laterFamily (Nat.le.step hmm) p = advance (laterFamily hmm p) := laterFamily_succ hmm p
    have hn : IsNormalized qE (advance (laterFamily hmm p)) :=
      normalized_advance qE (normalized_laterFamily qE hp hmm)
    exact (C.W_congr hs hl _ hn).trans ((C.W_advance h'' _ _).trans (ih b'' h''))

theorem W_eq_of_classOf_same {m b : ℕ} (hm : C.start ≤ m) (h : C.S m b)
    (p p' : Family 𝕜 E j m) (hp : IsNormalized qE p) (hp' : IsNormalized qE p')
    (he : classOf p = classOf p') : C.W h p hp = C.W h p' hp' := by
  have h0 : AddCommGroup.DirectLimit.of (Stage 𝕜 E j) (transition 𝕜 E j) m
      (element p - element p') = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he
  obtain ⟨m', hmm, hz⟩ := AddCommGroup.DirectLimit.of.zero_exact m _ h0
  rw [map_sub, transition_element_later, transition_element_later, sub_eq_zero,
    element_eq] at hz
  obtain ⟨b', h'⟩ := C.exists_stage (hm.trans hmm)
  rw [← C.W_later hm h p hp m' hmm b' h', ← C.W_later hm h p' hp' m' hmm b' h']
  exact C.W_hom h' _ _ hz

theorem W_eq_of_classOf {m b m' b' : ℕ} (hm : C.start ≤ m) (hm' : C.start ≤ m')
    (h : C.S m b) (h' : C.S m' b') (p : Family 𝕜 E j m) (p' : Family 𝕜 E j m')
    (hp : IsNormalized qE p) (hp' : IsNormalized qE p') (he : classOf p = classOf p') :
    C.W h p hp = C.W h' p' hp' := by
  obtain ⟨c, hc⟩ := C.exists_stage (hm.trans (le_max_left m m'))
  rw [← C.W_later hm h p hp _ (le_max_left m m') c hc,
    ← C.W_later hm' h' p' hp' _ (le_max_right m m') c hc]
  refine C.W_eq_of_classOf_same (hm.trans (le_max_left m m')) hc _ _ _ _ ?_
  rw [classOf_laterFamily, classOf_laterFamily, he]

theorem W_classAt {m b : ℕ} (hm : C.start ≤ m) (h : C.S m b) {ι : Type} [Fintype ι]
    [DecidableEq ι] (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p) :
    ∃ (m₁ b₁ : ℕ) (h₁ : C.S m₁ b₁) (_ : C.start ≤ m₁) (f : Family 𝕜 E j m₁)
      (hf : IsNormalized qE f), classOf f = classAt m p ∧ C.W h₁ f hf = C.W h p hp := by
  refine size_induction j m (fun m {ι} _ _ p => C.start ≤ m → ∀ (b : ℕ) (h : C.S m b)
    (hp : IsNormalized qE p), ∃ (m₁ b₁ : ℕ) (h₁ : C.S m₁ b₁) (_ : C.start ≤ m₁)
      (f : Family 𝕜 E j m₁) (hf : IsNormalized qE f),
      classOf f = classAt m p ∧ C.W h₁ f hf = C.W h p hp) ?_ ?_ p hm b h hp
  · intro m ι _ _ p hsize hm b h hp
    exact ⟨m, b, h, hm, Cubes.place (fit hsize) p, normalized_place qE _ hp,
      (classAt_now m p hsize).symm, C.W_place h _ p hp _⟩
  · intro m ι _ _ p ih hm b h hp
    obtain ⟨m₁, b₁, h₁, hm₁, f, hf, hc, hw⟩ :=
      ih (hm.trans (Nat.le_succ m)) (b + 1) (C.succ h) (normalized_susp qE hp)
    exact ⟨m₁, b₁, h₁, hm₁, f, hf, hc.trans (classAt_susp m p), hw.trans (C.W_susp h p hp _)⟩

theorem W_eq_of_classAt {m b m' b' : ℕ} (hm : C.start ≤ m) (hm' : C.start ≤ m')
    (h : C.S m b) (h' : C.S m' b') {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (p : Cubes E ι (axis 𝕜 j (m + 1))) (p' : Cubes E κ (axis 𝕜 j (m' + 1)))
    (hp : IsNormalized qE p) (hp' : IsNormalized qE p') (he : classAt m p = classAt m' p') :
    C.W h p hp = C.W h' p' hp' := by
  obtain ⟨m₁, b₁, h₁, hm₁, f, hf, hc, hw⟩ := C.W_classAt hm h p hp
  obtain ⟨m₂, b₂, h₂, hm₂, f', hf', hc', hw'⟩ := C.W_classAt hm' h' p' hp'
  rw [← hw, ← hw']
  exact C.W_eq_of_classOf hm₁ hm₂ h₁ h₂ f f' hf hf' (hc.trans (he.trans hc'.symm))

def Rep (x : K 𝕜 E j) (y : K 𝕜 F k) : Prop :=
  ∃ (m b : ℕ) (h : C.S m b) (_ : C.start ≤ m) (f : Family 𝕜 E j m) (hf : IsNormalized qE f),
    classOf f = x ∧ C.W h f hf = y

theorem exists_family (x : RelativeK qE j) :
    ∃ (m : ℕ) (f : Family 𝕜 E j m), C.start ≤ m ∧ IsNormalized qE f ∧ classOf f = x.1 := by
  obtain ⟨m, f, hf, hc⟩ := relativeK_normalized_family qE C.sec C.sec_spec x.1 x.2
  refine ⟨C.start + m, laterFamily (Nat.le_add_left m C.start) f, Nat.le_add_right _ _,
    normalized_laterFamily qE hf _, ?_⟩
  rw [classOf_laterFamily, hc]

theorem exists_rep (x : RelativeK qE j) : ∃ y, C.Rep x.1 y := by
  obtain ⟨m, f, hm, hf, hc⟩ := C.exists_family x
  obtain ⟨b, h⟩ := C.exists_stage hm
  exact ⟨C.W h f hf, m, b, h, hm, f, hf, hc, rfl⟩

def value (x : RelativeK qE j) : K 𝕜 F k := Classical.choose (C.exists_rep x)

theorem value_eq (x : RelativeK qE j) {m b : ℕ} (hm : C.start ≤ m) (h : C.S m b) {ι : Type}
    [Fintype ι] [DecidableEq ι] (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p)
    (hx : classAt m p = x.1) : C.value x = C.W h p hp := by
  obtain ⟨m₁, b₁, h₁, hm₁, f, hf, hc, hw⟩ := Classical.choose_spec (C.exists_rep x)
  rw [value, ← hw]
  exact C.W_eq_of_classAt hm₁ hm h₁ h f p hf hp ((classAt_family m₁ f).trans (hc.trans hx.symm))

theorem value_mem (x : RelativeK qE j) : C.value x ∈ RelativeK qF k := by
  obtain ⟨m, f, hm, hf, hc⟩ := C.exists_family x
  obtain ⟨b, h⟩ := C.exists_stage hm
  rw [C.value_eq x hm h f hf ((classAt_family m f).trans hc), AddMonoidHom.mem_ker, W,
    map_classAt, onCubes_eq_const_of_normalized qF (C.normalized h f hf), classAt_const]

def map (x : RelativeK qE j) : RelativeK qF k := ⟨C.value x, C.value_mem x⟩

theorem map_eq (x : RelativeK qE j) {m b : ℕ} (hm : C.start ≤ m) (h : C.S m b) {ι : Type}
    [Fintype ι] [DecidableEq ι] (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p)
    (hx : classAt m p = x.1) : (C.map x).1 = classAt b (C.T h p hp) :=
  C.value_eq x hm h p hp hx

theorem exists_family_at (x : RelativeK qE j) (n : ℕ) :
    ∃ (m : ℕ) (f : Family 𝕜 E j m), C.start ≤ m ∧ n ≤ m ∧ IsNormalized qE f ∧
      classOf f = x.1 := by
  obtain ⟨m, f, hm, hf, hc⟩ := C.exists_family x
  refine ⟨m + n, laterFamily (Nat.le_add_right m n) f, hm.trans (Nat.le_add_right m n),
    Nat.le_add_left n m, normalized_laterFamily qE hf _, ?_⟩
  rw [classOf_laterFamily, hc]

theorem map_add (htrans : ∀ {m b : ℕ} (h : C.S m b), ∃ i : axis 𝕜 j (m + 1),
      ∀ (p p' : Family 𝕜 E j m) (hp : IsNormalized qE p) (hp' : IsNormalized qE p'),
      ∃ i' : axis 𝕜 k (b + 1), GenLoop.Homotopic (C.T h (transAt i p p') (normalized_transAt qE i hp hp'))
        (transAt i' (C.T h p hp) (C.T h p' hp')))
    (x y : RelativeK qE j) : C.map (x + y) = C.map x + C.map y := by
  obtain ⟨m, f, hm, hf, hc⟩ := C.exists_family x
  obtain ⟨m', f', hm', hf', hc'⟩ := C.exists_family y
  let M := max m m'
  have hM : C.start ≤ M := hm.trans (le_max_left m m')
  let g := laterFamily (le_max_left m m') f
  let g' := laterFamily (le_max_right m m') f'
  have hg : IsNormalized qE g := normalized_laterFamily qE hf _
  have hg' : IsNormalized qE g' := normalized_laterFamily qE hf' _
  have hcg : classOf g = x.1 := (classOf_laterFamily _ f).trans hc
  have hcg' : classOf g' = y.1 := (classOf_laterFamily _ f').trans hc'
  obtain ⟨b, h⟩ := C.exists_stage hM
  obtain ⟨i, hi⟩ := htrans h
  obtain ⟨i', hi'⟩ := hi g g' hg hg'
  apply Subtype.ext
  change (C.map (x + y)).1 = (C.map x).1 + (C.map y).1
  rw [C.map_eq (x + y) hM h (transAt i g g') (normalized_transAt qE i hg hg')
      (by rw [classAt_family, classOf_trans, hcg, hcg']; rfl),
    C.map_eq x hM h g hg ((classAt_family M g).trans hcg),
    C.map_eq y hM h g' hg' ((classAt_family M g').trans hcg'), classAt_hom b hi', classAt_trans]

theorem map_left_inverse (C' : CubeTransfer qF qE k j) (hS : ∀ {m b : ℕ}, C.S m b → C'.S b m)
    (hlarge : ∃ m₀, ∀ {m b : ℕ}, m₀ ≤ m → C.S m b → C'.start ≤ b)
    (hinv : ∀ {m b : ℕ} (h : C.S m b) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p),
      GenLoop.Homotopic (C'.T (hS h) (C.T h p hp) (C.normalized h p hp)) p)
    (x : RelativeK qE j) : C'.map (C.map x) = x := by
  obtain ⟨m₀, hm₀⟩ := hlarge
  obtain ⟨m, f, hm, hmm, hf, hc⟩ := C.exists_family_at x m₀
  obtain ⟨b, h⟩ := C.exists_stage hm
  apply Subtype.ext
  rw [C'.map_eq (C.map x) (hm₀ hmm h) (hS h) (C.T h f hf) (C.normalized h f hf)
    (C.map_eq x hm h f hf ((classAt_family m f).trans hc)).symm, classAt_hom m (hinv h f hf),
    classAt_family, hc]

omit [NeZero (BottData.d 𝕜)] in
omit [NeZero (BottData.c 𝕜)] in
theorem T_congr {m b : ℕ} (h : C.S m b) {ι : Type} [Fintype ι] [DecidableEq ι]
    {p p' : Cubes E ι (axis 𝕜 j (m + 1))} (he : p = p') (hp : IsNormalized qE p)
    (hp' : IsNormalized qE p') : C.T h p hp = C.T h p' hp' := by
  subst he
  rfl

omit [NeZero (BottData.d 𝕜)] in
omit [NeZero (BottData.c 𝕜)] in
theorem T_right {m b : ℕ} (h : C.S m b) {ι : Type} [Fintype ι] [DecidableEq ι] (κ : Type)
    [Fintype κ] [DecidableEq κ] (p : Cubes E ι (axis 𝕜 j (m + 1))) (hp : IsNormalized qE p)
    (hp' : IsNormalized qE (Cubes.right κ p)) :
    GenLoop.Homotopic (C.T h (Cubes.right κ p) hp') (Cubes.right κ (C.T h p hp)) := by
  rw [← C.T_congr h (Cubes.inCoords_refl (Cubes.right κ p)) (normalized_place qE (Equiv.refl _) hp) hp',
    ← Cubes.inCoords_refl (Cubes.right κ (C.T h p hp))]
  exact C.place h (Equiv.refl _) p hp

theorem exists_null (x : RelativeK qE j) (hx : (C.map x).1 = 0) :
    ∃ (m c : ℕ) (h : C.S m c) (g : Cubes E (Width 𝕜 c) (axis 𝕜 j (m + 1)))
      (hg : IsNormalized qE g), classAt m g = x.1 ∧ GenLoop.Homotopic (C.T h g hg) GenLoop.const := by
  obtain ⟨m, f, hm, hf, hc⟩ := C.exists_family x
  obtain ⟨b, h⟩ := C.exists_stage hm
  have hcf : classAt m f = x.1 := (classAt_family m f).trans hc
  have h0 : classAt b (C.T h f hf) = 0 := by
    rw [← C.map_eq x hm h f hf hcf, hx]
  refine size_induction k b (fun a {ι} _ _ u => ∀ (m : ℕ) (h : C.S m a)
      (f : Cubes E ι (axis 𝕜 j (m + 1))) (hf : IsNormalized qE f), classAt m f = x.1 →
      GenLoop.Homotopic u (C.T h f hf) → classAt a u = 0 →
      ∃ (m c : ℕ) (h : C.S m c) (g : Cubes E (Width 𝕜 c) (axis 𝕜 j (m + 1)))
        (hg : IsNormalized qE g), classAt m g = x.1 ∧
          GenLoop.Homotopic (C.T h g hg) GenLoop.const) ?_ ?_ (C.T h f hf) m h f hf hcf
      (GenLoop.Homotopic.refl _) h0
  · intro a ι _ _ u hu m h f hf hcf huT hu0
    rw [classAt_now a u hu] at hu0
    let g := Cubes.place (fit hu) f
    have hg : IsNormalized qE g := normalized_place qE _ hf
    have hUg : GenLoop.Homotopic (Cubes.place (fit hu) u) (C.T h g hg) :=
      (Cubes.place_hom (fit hu) huT).trans (C.place h (fit hu) f hf).symm
    have hcg : classAt m g = x.1 := (classAt_place m (fit hu) f).trans hcf
    obtain ⟨c, hac, hnull⟩ := laterFamily_null (Cubes.place (fit hu) u : Family 𝕜 F k a) hu0
    suffices hl : ∀ c (hac : a ≤ c), ∃ (m' : ℕ) (h' : C.S m' c)
        (g' : Cubes E (Width 𝕜 c) (axis 𝕜 j (m' + 1))) (hg' : IsNormalized qE g'),
        classAt m' g' = x.1 ∧
          GenLoop.Homotopic (laterFamily hac (Cubes.place (fit hu) u : Family 𝕜 F k a))
            (C.T h' g' hg') by
      obtain ⟨m', h', g', hg', hc', hh⟩ := hl c hac
      exact ⟨m', c, h', g', hg', hc', hh.symm.trans hnull⟩
    intro c hac
    induction c, hac using Nat.le_induction with
    | base => exact ⟨m, h, g, hg, hcg, by rw [laterFamily_self]; exact hUg⟩
    | succ c hac ih =>
      obtain ⟨m', h', g', hg', hc', hh⟩ := ih
      have hs : IsNormalized qE (Cubes.susp (𝕜 := 𝕜) g') := normalized_susp qE hg'
      refine ⟨m' + 1, C.succ h', Cubes.right (Next 𝕜 (Width 𝕜 c)) (Cubes.susp (𝕜 := 𝕜) g'),
        normalized_right qE _ hs, ?_, ?_⟩
      · exact (classAt_right (m' + 1) _ (Cubes.susp (𝕜 := 𝕜) g')).trans ((classAt_susp m' g').trans hc')
      · rw [laterFamily_succ hac]
        exact ((advance_hom hh).trans (Cubes.right_hom (C.susp h' g' hg').symm)).trans
          (C.T_right (C.succ h') _ _ hs _).symm
  · intro a ι _ _ u ih m h f hf hcf huT hu0
    exact ih (m + 1) (C.succ h) (Cubes.susp (𝕜 := 𝕜) f) (normalized_susp qE hf)
      ((classAt_susp m f).trans hcf) ((Cubes.susp_hom huT).trans (C.susp h f hf).symm)
      ((classAt_susp a u).trans hu0)

end CubeTransfer

end Bost.KTheory
