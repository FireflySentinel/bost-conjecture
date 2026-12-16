import Bost.An.Channel.Defs

/-!
# Directional calculus for functions of finitely supported vectors

`Sm F`: the restriction of `F` to every finite coordinate space is smooth.  `Dd J F` is the derivative
in the direction `J`.  `Db n B g F` says that all iterated derivatives of `F` of order `≤ n` in jump
directions are bounded by `B * g` at probability vectors.
-/

open scoped BigOperators ContDiff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Bost.An

variable {H : Type} [Group H]

/-- The inclusion of a finite coordinate space. -/
def emb (S : Finset H) (x : S → ℝ) : H →₀ ℝ := ∑ h : S, Finsupp.single h.1 (x h)

open Classical in
theorem emb_apply (S : Finset H) (x : S → ℝ) (h : H) :
    emb S x h = if hh : h ∈ S then x ⟨h, hh⟩ else 0 := by
  unfold emb
  rw [Finsupp.finsetSum_apply]
  split_ifs with hh
  · rw [Finset.sum_eq_single (⟨h, hh⟩ : S)]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, ite_eq_right]
      intro h1; exact hb (Subtype.ext h1)
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [Finsupp.single_apply, ite_eq_right]
    intro h1; exact hh (h1 ▸ b.2)

theorem emb_restrict {S : Finset H} {P : H →₀ ℝ} (hP : P.support ⊆ S) :
    emb S (fun h => P h) = P := by
  classical
  ext h
  rw [emb_apply]
  split_ifs with hh
  · rfl
  · exact (Finsupp.notMem_support_iff.1 fun h1 => hh (hP h1)).symm

theorem emb_support (S : Finset H) (x : S → ℝ) : (emb S x).support ⊆ S := by
  classical
  intro h hh
  by_contra h1
  rw [Finsupp.mem_support_iff, emb_apply, dite_eq_right h1] at hh
  exact hh rfl

theorem contDiff_emb (S : Finset H) (h : H) : ContDiff ℝ ∞ fun x : S → ℝ => emb S x h := by
  classical
  by_cases hh : h ∈ S
  · simp only [emb_apply, dite_eq_left hh]; fun_prop
  · simp only [emb_apply, dite_eq_right hh]; fun_prop

/-- Smooth on every finite coordinate space. -/
def Sm (F : (H →₀ ℝ) → ℝ) : Prop := ∀ S : Finset H, ContDiff ℝ ∞ fun x : S → ℝ => F (emb S x)

/-- The directional derivative. -/
def Dd (J : H →₀ ℝ) (F : (H →₀ ℝ) → ℝ) (P : H →₀ ℝ) : ℝ := deriv (fun t : ℝ => F (P + t • J)) 0

/-- Smoothness after a map all of whose coordinates are smooth. -/
theorem Sm.comp_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (H →₀ ℝ) → ℝ}
    (hF : Sm F) (S : Finset H) (m : E → H →₀ ℝ) (hm : ∀ e, (m e).support ⊆ S)
    (hs : ∀ h, ContDiff ℝ ∞ fun e => m e h) : ContDiff ℝ ∞ fun e => F (m e) := by
  have : (fun e => F (m e)) = (fun x : S → ℝ => F (emb S x)) ∘ fun e => fun h : S => m e h := by
    funext e
    simp only [Function.comp]
    rw [emb_restrict (hm e)]
  rw [this]
  exact (hF S).comp (contDiff_pi.2 fun h => hs h)

theorem Sm.line {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (P J : H →₀ ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => F (P + t • J) := by
  classical
  refine hF.comp_map (P.support ∪ J.support) _ (fun t => ?_) (fun h => ?_)
  · exact Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; fun_prop

theorem Sm.hasDerivAt {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (P J : H →₀ ℝ) :
    HasDerivAt (fun t : ℝ => F (P + t • J)) (Dd J F P) 0 :=
  ((hF.line P J).differentiable (by simp)).differentiableAt.hasDerivAt

theorem Sm.Dd {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (J : H →₀ ℝ) : Sm (Dd J F) := by
  classical
  intro S
  have h2 : ContDiff ℝ ∞ fun p : (S → ℝ) × ℝ => F (emb S p.1 + p.2 • J) := by
    refine hF.comp_map (S ∪ J.support) _ (fun t => ?_) (fun h => ?_)
    · exact Finsupp.support_add.trans
        (Finset.union_subset_union (emb_support _ _) Finsupp.support_smul)
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact ((contDiff_emb S h).comp contDiff_fst).add (contDiff_snd.mul contDiff_const)
  have h3 : (fun x : S → ℝ => Bost.An.Dd J F (emb S x)) = fun x : S → ℝ =>
      fderiv ℝ (fun p : (S → ℝ) × ℝ => F (emb S p.1 + p.2 • J)) (x, 0) (0, 1) := by
    funext x
    have hd := ((h2.differentiable (by simp)) (x, 0)).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => ((x, t) : (S → ℝ) × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hd.comp_hasDerivAt (0 : ℝ) hl).deriv
  rw [h3]
  exact ((h2.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
    contDiff_const

theorem Sm.const (c : ℝ) : Sm (fun _ : H →₀ ℝ => c) := fun _ => contDiff_const

theorem Sm.add {F G : (H →₀ ℝ) → ℝ} (hF : Sm F) (hG : Sm G) : Sm fun P => F P + G P :=
  fun S => (hF S).add (hG S)

theorem Sm.mul {F G : (H →₀ ℝ) → ℝ} (hF : Sm F) (hG : Sm G) : Sm fun P => F P * G P :=
  fun S => (hF S).mul (hG S)

theorem Sm.comp {F : (H →₀ ℝ) → ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hF : Sm F) :
    Sm fun P => φ (F P) := fun S => hφ.comp (hF S)

theorem Sm.inv {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (h0 : ∀ P, F P ≠ 0) : Sm fun P => (F P)⁻¹ :=
  fun S => (hF S).inv fun _ => h0 _

theorem Sm.pow {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (m : ℕ) : Sm fun P => F P ^ m :=
  fun S => (hF S).pow m

theorem Sm.sum {ι : Type*} {s : Finset ι} {f : ι → (H →₀ ℝ) → ℝ} (h : ∀ i ∈ s, Sm (f i)) :
    Sm fun P => ∑ i ∈ s, f i P := fun S => ContDiff.sum fun i hi => h i hi S

theorem Dd_const (J : H →₀ ℝ) (c : ℝ) (P : H →₀ ℝ) : Dd J (fun _ => c) P = 0 := by simp [Dd]

theorem Dd_add {F G : (H →₀ ℝ) → ℝ} (hF : Sm F) (hG : Sm G) (J P : H →₀ ℝ) :
    Dd J (fun P => F P + G P) P = Dd J F P + Dd J G P :=
  ((hF.hasDerivAt P J).add (hG.hasDerivAt P J)).deriv

theorem Dd_mul {F G : (H →₀ ℝ) → ℝ} (hF : Sm F) (hG : Sm G) (J P : H →₀ ℝ) :
    Dd J (fun P => F P * G P) P = Dd J F P * G P + F P * Dd J G P := by
  have h := ((hF.hasDerivAt P J).mul (hG.hasDerivAt P J)).deriv
  simp only [zero_smul, add_zero] at h
  exact h

theorem Dd_comp {F : (H →₀ ℝ) → ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hF : Sm F) (J P : H →₀ ℝ) :
    Dd J (fun P => φ (F P)) P = deriv φ (F P) * Dd J F P := by
  have h1 : HasDerivAt φ (deriv φ (F P)) (F (P + (0 : ℝ) • J)) := by
    simpa using ((hφ.differentiable (by simp)) (F P)).hasDerivAt
  exact (h1.comp (0 : ℝ) (hF.hasDerivAt P J)).deriv

theorem Dd_inv {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (h0 : ∀ P, F P ≠ 0) (J P : H →₀ ℝ) :
    Dd J (fun P => (F P)⁻¹) P = -(Dd J F P * ((F P)⁻¹ * (F P)⁻¹)) := by
  have := ((hF.hasDerivAt P J).inv (h0 _)).deriv
  simp only [Dd] at this ⊢
  erw [this]
  simp [pow_two, div_eq_mul_inv]

theorem Dd_pow {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (m : ℕ) (J P : H →₀ ℝ) :
    Dd J (fun P => F P ^ m) P = m * F P ^ (m - 1) * Dd J F P := by
  have h := ((hF.hasDerivAt P J).pow m).deriv
  simp only [zero_smul, add_zero] at h
  exact h

theorem Dd_sum {ι : Type*} {s : Finset ι} {f : ι → (H →₀ ℝ) → ℝ} (h : ∀ i ∈ s, Sm (f i))
    (J P : H →₀ ℝ) : Dd J (fun P => ∑ i ∈ s, f i P) P = ∑ i ∈ s, Dd J (f i) P :=
  (HasDerivAt.fun_sum fun i hi => (h i hi).hasDerivAt P J).deriv

/-- A nonnegative function has zero derivatives at its zeros. -/
theorem Dd_eq_zero {F : (H →₀ ℝ) → ℝ} (h0 : ∀ P, 0 ≤ F P) (J : H →₀ ℝ) {P : H →₀ ℝ} (h : F P = 0) :
    Dd J F P = 0 := by
  apply IsLocalMin.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro t
  simpa [h] using h0 _

/-! ### Locally finite families -/

/-- On each finite coordinate space only finitely many members are nonzero. -/
def LF {ι : Type*} (f : ι → (H →₀ ℝ) → ℝ) : Prop :=
  ∀ S : Finset H, ∃ T : Finset ι, ∀ P : H →₀ ℝ, P.support ⊆ S → ∀ i, i ∉ T → f i P = 0

theorem LF.Dd {ι : Type*} {f : ι → (H →₀ ℝ) → ℝ} (hf : LF f) (J : H →₀ ℝ) :
    LF fun i => Dd J (f i) := by
  classical
  intro S
  obtain ⟨T, hT⟩ := hf (S ∪ J.support)
  refine ⟨T, fun P hP i hi => ?_⟩
  have : (fun t : ℝ => f i (P + t • J)) = fun _ => 0 := by
    funext t
    refine hT _ ?_ i hi
    exact Finsupp.support_add.trans (Finset.union_subset_union hP Finsupp.support_smul)
  simp [Bost.An.Dd, this]

theorem LF.finite {ι : Type*} {f : ι → (H →₀ ℝ) → ℝ} (hf : LF f) (P : H →₀ ℝ) :
    (Function.support fun i => f i P).Finite := by
  obtain ⟨T, hT⟩ := hf P.support
  refine T.finite_toSet.subset fun i hi => ?_
  by_contra h
  exact hi (hT P subset_rfl i h)

theorem Sm.finsum {ι : Type*} {f : ι → (H →₀ ℝ) → ℝ} (hf : LF f) (h : ∀ i, Sm (f i)) :
    Sm fun P => ∑ᶠ i, f i P := by
  intro S
  obtain ⟨T, hT⟩ := hf S
  have : (fun x : S → ℝ => ∑ᶠ i, f i (emb S x)) = fun x => ∑ i ∈ T, f i (emb S x) := by
    funext x
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra h1
    exact hi (hT _ (emb_support S x) i h1)
  rw [this]
  exact ContDiff.sum fun i _ => h i S

theorem Dd_finsum {ι : Type*} {f : ι → (H →₀ ℝ) → ℝ} (hf : LF f) (h : ∀ i, Sm (f i))
    (J P : H →₀ ℝ) : Dd J (fun P => ∑ᶠ i, f i P) P = ∑ᶠ i, Dd J (f i) P := by
  classical
  obtain ⟨T, hT⟩ := hf (P.support ∪ J.support)
  have hs : ∀ t : ℝ, (P + t • J).support ⊆ P.support ∪ J.support := fun t =>
    Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul)
  have h1 : (fun t : ℝ => ∑ᶠ i, f i (P + t • J)) = fun t => ∑ i ∈ T, f i (P + t • J) := by
    funext t
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra h1
    exact hi (hT _ (hs t) i h1)
  have h2 : ∑ᶠ i, Dd J (f i) P = ∑ i ∈ T, Dd J (f i) P := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra h1
    apply hi
    have : (fun t : ℝ => f i (P + t • J)) = fun _ => 0 := funext fun t => hT _ (hs t) i h1
    simp [Dd, this]
  rw [h2, ← Dd_sum (fun i _ => h i)]
  simp only [Dd, h1]

/-! ### Translations -/

theorem tr_apply (g : H) (P : H →₀ ℝ) (h : H) : tr g P h = P (g⁻¹ * h) := by
  have := Finsupp.mapDomain_apply_of_injective (mul_right_injective g) P (g⁻¹ * h)
  simpa [tr] using this

theorem tr_add_smul (g : H) (P J : H →₀ ℝ) (t : ℝ) : tr g (P + t • J) = tr g P + t • tr g J := by
  ext h; simp [tr_apply]

theorem tr_tr (g g' : H) (P : H →₀ ℝ) : tr g (tr g' P) = tr (g * g') P := by
  ext h; simp [tr_apply, mul_assoc]

theorem tr_jump (g h h' : H) : tr g (jump h h') = jump (g * h) (g * h') := by
  classical
  ext k
  simp [tr_apply, jump, Finsupp.single_apply, eq_inv_mul_iff_mul_eq]

theorem tr_support (g : H) (P : H →₀ ℝ) (S : Finset H) (hP : P.support ⊆ S) [DecidableEq H] :
    (tr g P).support ⊆ S.image (g * ·) := by
  intro h hh
  rw [Finsupp.mem_support_iff, tr_apply, ← Finsupp.mem_support_iff] at hh
  exact Finset.mem_image.2 ⟨g⁻¹ * h, hP hh, by simp⟩

theorem Sm.tr {F : (H →₀ ℝ) → ℝ} (hF : Sm F) (g : H) : Sm fun P => F (tr g P) := by
  classical
  intro S
  refine hF.comp_map (S.image (g * ·)) _ (fun x => tr_support g _ S (emb_support S x)) fun h => ?_
  simp only [tr_apply]
  exact contDiff_emb S _

theorem Dd_tr (F : (H →₀ ℝ) → ℝ) (g : H) (J P : H →₀ ℝ) :
    Dd J (fun P => F (tr g P)) P = Dd (tr g J) F (tr g P) := by
  simp only [Dd, tr_add_smul]

/-! ### Bounds for iterated derivatives -/

/-- All iterated derivatives of order `≤ n` in jump directions are bounded by `B * g` at probability
vectors. -/
def Db : ℕ → ℝ → ((H →₀ ℝ) → ℝ) → ((H →₀ ℝ) → ℝ) → Prop
  | 0, B, g, F => ∀ P, IsProb P → |F P| ≤ B * g P
  | n + 1, B, g, F => (∀ P, IsProb P → |F P| ≤ B * g P) ∧ ∀ h h', Db n B g (Dd (jump h h') F)

theorem Db.zero {n : ℕ} {B : ℝ} {g F : (H →₀ ℝ) → ℝ} (h : Db n B g F) :
    ∀ P, IsProb P → |F P| ≤ B * g P := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Db.weaken {B B' : ℝ} {g g' : (H →₀ ℝ) → ℝ} (hg : ∀ P, IsProb P → B * g P ≤ B' * g' P) :
    ∀ {n : ℕ} {F : (H →₀ ℝ) → ℝ}, Db n B g F → Db n B' g' F
  | 0, _, h => fun P hP => (h P hP).trans (hg P hP)
  | _ + 1, _, h => ⟨fun P hP => (h.1 P hP).trans (hg P hP), fun a b => (h.2 a b).weaken hg⟩

theorem Db.mono_const {B B' : ℝ} {g : (H →₀ ℝ) → ℝ} (hg : ∀ P, IsProb P → 0 ≤ g P) (hB : B ≤ B')
    {n : ℕ} {F : (H →₀ ℝ) → ℝ} (h : Db n B g F) : Db n B' g F :=
  h.weaken fun P hP => mul_le_mul_of_nonneg_right hB (hg P hP)

theorem Db.pred {B : ℝ} {g : (H →₀ ℝ) → ℝ} :
    ∀ {n : ℕ} {F : (H →₀ ℝ) → ℝ}, Db (n + 1) B g F → Db n B g F
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, fun a b => (h.2 a b).pred⟩

theorem Db.congr {B : ℝ} {g F G : (H →₀ ℝ) → ℝ} {n : ℕ} (h : Db n B g F) (e : ∀ P, G P = F P) :
    Db n B g G := by
  rwa [show G = F from funext e]

theorem Db.zeroFun {B : ℝ} {g : (H →₀ ℝ) → ℝ} (hB : ∀ P, IsProb P → 0 ≤ B * g P) :
    ∀ n : ℕ, Db n B g (fun _ => 0)
  | 0 => fun P hP => by simpa using hB P hP
  | n + 1 => ⟨fun P hP => by simpa using hB P hP, fun a b =>
      (Db.zeroFun hB n).congr fun P => Dd_const _ _ _⟩

theorem Db.constFun {B c : ℝ} {g : (H →₀ ℝ) → ℝ} (hB : ∀ P, IsProb P → |c| ≤ B * g P) :
    ∀ n : ℕ, Db n B g (fun _ => c)
  | 0 => fun P hP => hB P hP
  | n + 1 => ⟨fun P hP => hB P hP, fun a b =>
      (Db.zeroFun (fun P hP => (abs_nonneg c).trans (hB P hP)) n).congr fun P => Dd_const _ _ _⟩

theorem Db.add {B B' : ℝ} {g : (H →₀ ℝ) → ℝ} :
    ∀ {n : ℕ} {F G : (H →₀ ℝ) → ℝ}, Sm F → Sm G → Db n B g F → Db n B' g G →
      Db n (B + B') g fun P => F P + G P
  | 0, F, G, _, _, h, h' => fun P hP => by
      rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h P hP) (h' P hP))
  | n + 1, F, G, hF, hG, h, h' => ⟨fun P hP => by
      rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h.1 P hP) (h'.1 P hP)), fun a b =>
      (Db.add (hF.Dd _) (hG.Dd _) (h.2 a b) (h'.2 a b)).congr fun P => Dd_add hF hG _ _⟩

theorem Db.mul {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {g g' : (H →₀ ℝ) → ℝ}
    (hg : ∀ P, IsProb P → 0 ≤ g P) (hg' : ∀ P, IsProb P → 0 ≤ g' P) :
    ∀ {n : ℕ} {F G : (H →₀ ℝ) → ℝ}, Sm F → Sm G → Db n B g F → Db n B' g' G →
      Db n (2 ^ n * (B * B')) (fun P => g P * g' P) fun P => F P * G P := by
  have h0 : ∀ {F G : (H →₀ ℝ) → ℝ}, ∀ P, |F P| ≤ B * g P → |G P| ≤ B' * g' P →
      |F P * G P| ≤ B * B' * (g P * g' P) := by
    intro F G P h h'
    rw [abs_mul]
    calc _ ≤ (B * g P) * (B' * g' P) :=
          mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
      _ = _ := by ring
  have hw : ∀ P, IsProb P → 0 ≤ g P * g' P := fun P hP => mul_nonneg (hg P hP) (hg' P hP)
  intro n
  induction n with
  | zero => intro F G _ _ h h' P hP; simpa using h0 P (h P hP) (h' P hP)
  | succ n ih =>
    intro F G hF hG h h'
    refine ⟨fun P hP => (h0 P (h.1 P hP) (h'.1 P hP)).trans ?_, fun a b => ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (mul_nonneg hB hB') (one_le_pow₀ (by norm_num))) (hw P hP)
    · have h1 := ih (hF.Dd (jump a b)) hG (h.2 a b) h'.pred
      have h2 := ih hF (hG.Dd (jump a b)) h.pred (h'.2 a b)
      have h3 := (h1.add ((hF.Dd _).mul hG) (hF.mul (hG.Dd _)) h2).congr
        (fun P => Dd_mul hF hG (jump a b) P)
      rwa [← two_mul, ← mul_assoc, ← pow_succ'] at h3

theorem Db.finsum {ι : Type*} {B : ℝ} {g : ι → (H →₀ ℝ) → ℝ}
    (hg : ∀ P, IsProb P → (Function.support fun i => g i P).Finite) :
    ∀ {n : ℕ} {f : ι → (H →₀ ℝ) → ℝ}, LF f → (∀ i, Sm (f i)) → (∀ i, Db n B (g i) (f i)) →
      Db n B (fun P => ∑ᶠ i, g i P) fun P => ∑ᶠ i, f i P := by
  have h0 : ∀ {f : ι → (H →₀ ℝ) → ℝ}, LF f → ∀ P, IsProb P → (∀ i, |f i P| ≤ B * g i P) →
      |∑ᶠ i, f i P| ≤ B * ∑ᶠ i, g i P := by
    intro f hf P hP h
    classical
    set T := (hf.finite P).toFinset ∪ (hg P hP).toFinset
    rw [finsum_eq_sum_of_support_subset (s := T) _ (by intro i hi; simp [T]; left; exact hi),
      finsum_eq_sum_of_support_subset (s := T) _ (by intro i hi; simp [T]; right; exact hi),
      Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
  intro n
  induction n with
  | zero => intro f hf _ h P hP; exact h0 hf P hP fun i => h i P hP
  | succ n ih =>
    intro f hf hs h
    refine ⟨fun P hP => h0 hf P hP fun i => (h i).1 P hP, fun a b => ?_⟩
    exact (ih (hf.Dd _) (fun i => (hs i).Dd _) fun i => (h i).2 a b).congr
      fun P => Dd_finsum hf hs _ _

theorem Db.sum {ι : Type*} [Fintype ι] {B : ℝ} {g : ι → (H →₀ ℝ) → ℝ} {n : ℕ}
    {f : ι → (H →₀ ℝ) → ℝ} (hs : ∀ i, Sm (f i)) (h : ∀ i, Db n B (g i) (f i)) :
    Db n B (fun P => ∑ i, g i P) fun P => ∑ i, f i P := by
  have := Db.finsum (B := B) (g := g) (fun P _ => Set.toFinite _) (n := n) (f := f)
    (fun _ => ⟨Finset.univ, fun _ _ i hi => absurd (Finset.mem_univ i) hi⟩) hs h
  simpa only [finsum_eq_sum_of_fintype] using this

/-- Composition with a functional whose derivatives in jump directions are constants of absolute value
at most one. -/
theorem Db.comp_lin {E : (H →₀ ℝ) → ℝ} (hE : Sm E) (c : H → H → ℝ) (hc : ∀ h h', |c h h'| ≤ 1)
    (hD : ∀ h h' P, Dd (jump h h') E P = c h h') {B : ℝ} {g : (H →₀ ℝ) → ℝ} :
    ∀ {n : ℕ} {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
      (∀ k ≤ n, ∀ P, IsProb P → |iteratedDeriv k φ (E P)| ≤ B * g P) →
      Db n B g fun P => φ (E P) := by
  intro n
  induction n with
  | zero => intro φ _ h P hP; simpa using h 0 le_rfl P hP
  | succ n ih =>
    intro φ hφ h
    refine ⟨fun P hP => by simpa using h 0 (Nat.zero_le _) P hP, fun a b => ?_⟩
    have hφ' : ContDiff ℝ ∞ fun s => c a b * deriv φ s :=
      contDiff_const.mul ((contDiff_infty_iff_deriv.1 hφ).2)
    refine (ih hφ' fun k hk P hP => ?_).congr fun P => ?_
    · have h1 := h (k + 1) (by omega) P hP
      rw [iteratedDeriv_succ'] at h1
      have h2 : iteratedDeriv k (fun s => c a b * deriv φ s) (E P) =
          c a b * iteratedDeriv k (deriv φ) (E P) := by
        rw [iteratedDeriv_const_mul_field]
      rw [h2, abs_mul]
      calc _ ≤ 1 * |iteratedDeriv k (deriv φ) (E P)| :=
            mul_le_mul_of_nonneg_right (hc a b) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1
    · rw [Dd_comp hφ hE, hD, mul_comm]

/-- Inverses. -/
theorem Db.inv (n : ℕ) : ∃ (K : ℝ) (k : ℕ), 1 ≤ K ∧ ∀ (B : ℝ) (Z : (H →₀ ℝ) → ℝ), 1 ≤ B → Sm Z →
    (∀ P, 0 < Z P) → Db n B Z Z → Db n (K * B ^ k) (fun P => (Z P)⁻¹) fun P => (Z P)⁻¹ := by
  induction n with
  | zero =>
    refine ⟨1, 0, le_rfl, fun B Z _ _ h0 _ P _ => ?_⟩
    rw [abs_of_pos (inv_pos.2 (h0 P))]; simp
  | succ n ih =>
    obtain ⟨K, k, hK, ih⟩ := ih
    refine ⟨2 ^ n * (2 ^ n * (K * K)), 1 + (k + k), ?_, fun B Z hB hZ h0 h => ?_⟩
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_mul_of_one_le_of_one_le hK hK))
    have hne : ∀ P, Z P ≠ 0 := fun P => (h0 P).ne'
    have hip : ∀ P, 0 ≤ (Z P)⁻¹ := fun P => (inv_pos.2 (h0 P)).le
    have hKB : 0 ≤ K * B ^ k := by positivity
    have h1 := ih B Z hB hZ h0 h.pred
    refine ⟨fun P _ => ?_, fun a b => ?_⟩
    · rw [abs_of_pos (inv_pos.2 (h0 P))]
      refine le_mul_of_one_le_left (hip P) ?_
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_mul_of_one_le_of_one_le hK hK))) (one_le_pow₀ hB)
    · have h2 := Db.mul hKB hKB (fun P _ => hip P) (fun P _ => hip P) (hZ.inv hne) (hZ.inv hne) h1 h1
      have h3 := Db.mul (by linarith) (by positivity) (fun P _ => (h0 P).le)
        (fun P _ => mul_nonneg (hip P) (hip P)) (hZ.Dd (jump a b)) ((hZ.inv hne).mul (hZ.inv hne))
        (h.2 a b) h2
      have neg : ∀ {m : ℕ} {C : ℝ} {g F : (H →₀ ℝ) → ℝ}, Sm F → Db m C g F →
          Db m C g fun P => -F P := by
        intro m
        induction m with
        | zero => intro C g F _ h P hP; simpa using h P hP
        | succ m ihm =>
          intro C g F hF h
          refine ⟨fun P hP => by simpa using h.1 P hP, fun a b => ?_⟩
          refine (ihm (hF.Dd (jump a b)) (h.2 a b)).congr fun P => ?_
          exact (hF.hasDerivAt P _).neg.deriv
      refine ((neg ((hZ.Dd _).mul ((hZ.inv hne).mul (hZ.inv hne))) h3).congr
        (fun P => Dd_inv hZ hne _ _)).weaken fun P _ => le_of_eq ?_
      have := hne P
      field_simp
      ring

/-- Functions with controlled logarithmic derivatives. -/
theorem Db.logDeriv (n : ℕ) : ∃ (K : ℝ) (k : ℕ), 1 ≤ K ∧ ∀ (B : ℝ) (G : (H →₀ ℝ) → ℝ)
    (F : H → H → (H →₀ ℝ) → ℝ), 1 ≤ B → Sm G → (∀ P, 0 < G P) → (∀ h h', Sm (F h h')) →
    (∀ h h' P, Dd (jump h h') G P = F h h' P * G P) →
    (∀ h h', Db n B (fun _ => 1) (F h h')) → Db n (K * B ^ k) G G := by
  induction n with
  | zero =>
    refine ⟨1, 0, le_rfl, fun B G _ _ _ h0 _ _ _ P _ => ?_⟩
    rw [abs_of_pos (h0 P)]; simp
  | succ n ih =>
    obtain ⟨K, k, hK, ih⟩ := ih
    refine ⟨2 ^ n * K, 1 + k, ?_, fun B G F hB hG h0 hF hD h => ?_⟩
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hK
    have h1 := ih B G F hB hG h0 hF hD fun a b => (h a b).pred
    refine ⟨fun P _ => ?_, fun a b => ?_⟩
    · rw [abs_of_pos (h0 P)]
      refine le_mul_of_one_le_left (h0 P).le ?_
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hK) (one_le_pow₀ hB)
    · refine ((Db.mul (by linarith) (by positivity) (fun _ _ => zero_le_one) (fun P _ => (h0 P).le)
        (hF a b) hG (h a b).pred h1).congr (hD a b)).weaken fun P _ => le_of_eq ?_
      ring

theorem isProb_tr {P : H →₀ ℝ} (hP : IsProb P) (g : H) : IsProb (tr g P) := by
  refine ⟨fun h => by rw [tr_apply]; exact hP.1 _, ?_⟩
  rw [← hP.2, tr, Finsupp.sum_mapDomain_index (by simp) (by simp)]

theorem Db.tr {B : ℝ} {g : (H →₀ ℝ) → ℝ} (a : H) :
    ∀ {n : ℕ} {F : (H →₀ ℝ) → ℝ}, Db n B g F →
      Db n B (fun P => g (tr a P)) fun P => F (tr a P)
  | 0, _, h => fun P hP => h _ (isProb_tr hP a)
  | _ + 1, _, h => ⟨fun P hP => h.1 _ (isProb_tr hP a), fun b c =>
      ((h.2 (a * b) (a * c)).tr a).congr fun P => by rw [Dd_tr, tr_jump]⟩

/-! ### The iterated derivatives of fields -/

theorem dirD_append {Λ : Type} (Y : (H →₀ ℝ) → Λ → ℝ) (Js : List (H →₀ ℝ)) (J P : H →₀ ℝ) (o : Λ) :
    dirD Y (Js ++ [J]) P o = dirD (fun P o => Dd J (fun P => Y P o) P) Js P o := by
  induction Js generalizing P with
  | nil => rfl
  | cons J' Js ih => simp only [List.cons_append, dirD, ih]

theorem dirD_le {Λ : Type} {B : ℝ} {g : (H →₀ ℝ) → ℝ} (o : Λ) :
    ∀ {n : ℕ} {Y : (H →₀ ℝ) → Λ → ℝ}, Db n B g (fun P => Y P o) → ∀ js : List (H × H),
      js.length ≤ n → ∀ P, IsProb P → |dirD Y (js.map fun j => jump j.1 j.2) P o| ≤ B * g P := by
  intro n
  induction n with
  | zero =>
    intro Y h js hj P hP
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hj)]
    exact h P hP
  | succ n ih =>
    intro Y h js hj P hP
    rcases List.eq_nil_or_concat js with rfl | ⟨js', j, rfl⟩
    · exact h.1 P hP
    · rw [List.concat_eq_append, List.map_append, List.map_singleton, dirD_append]
      refine ih (Y := fun P o => Dd (jump j.1 j.2) (fun P => Y P o) P) (h.2 j.1 j.2) js' ?_ P hP
      simpa using hj

end Bost.An
