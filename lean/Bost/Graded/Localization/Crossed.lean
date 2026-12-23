module

public import Bost.Graded.Localization.Closed
public import Bost.Proper.Weak

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator unitInterval
namespace Bost.GradedLoc

open CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A ι : Type*} [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [Fintype ι] [DecidableEq ι] (α : IsometricAction 𝕜 G A)

abbrev Diagonal := (CrossedProduct.diagonal (α := α)).range

theorem isClosed_diagonal : IsClosed (Diagonal α : Set (Ell1 G (CrossedProduct α))) :=
  CrossedProduct.isClosed_range_diagonal

omit [Fintype ι] [DecidableEq ι] in
def embed (p : Matrix ι ι (CrossedProduct α)) : Matrix ι ι (Ell1 G (CrossedProduct α)) :=
  p.map (CrossedProduct.diagonal (α := α))

private def embedHom :
    Matrix ι ι (CrossedProduct α) →+* Matrix ι ι (Ell1 G (CrossedProduct α)) :=
  (CrossedProduct.diagonal (α := α)).toRingHom.mapMatrix

@[simp] theorem embed_mul (p q : Matrix ι ι (CrossedProduct α)) :
    embed α (p * q) = embed α p * embed α q :=
  map_mul (embedHom α) _ _

@[simp] theorem embed_one :
    embed α (1 : Matrix ι ι (CrossedProduct α)) = 1 := map_one (embedHom α)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem embed_add (p q : Matrix ι ι (CrossedProduct α)) :
    embed α (p + q) = embed α p + embed α q := by
  ext1 i j
  exact map_add (CrossedProduct.diagonal (α := α)) _ _

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem embed_sub (p q : Matrix ι ι (CrossedProduct α)) :
    embed α (p - q) = embed α p - embed α q := by
  ext1 i j
  exact map_sub (CrossedProduct.diagonal (α := α)) _ _

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem embed_apply (p : Matrix ι ι (CrossedProduct α)) (i j : ι) (g : G) :
    embed α p i j g = single g (p i j g) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem embed_injective : Function.Injective (embed α (ι := ι)) := by
  intro p q h
  ext1 i j
  exact diagonal_injective (congrFun (congrFun h i) j)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_embed : Continuous (embed α (ι := ι)) :=
  continuous_id.matrix_map continuous_diagonal

@[simp] theorem norm_embed (p : Matrix ι ι (CrossedProduct α)) : ‖embed α p‖ = ‖p‖ := by
  have h (i j : ι) : ‖embed α p i j‖ = ‖p i j‖ := norm_diagonal _
  refine le_antisymm (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
    (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
  · simpa only [h] using Ell1.matrix_row_sum_le p i
  · simpa only [h] using Ell1.matrix_row_sum_le (embed α p) i

theorem embed_mem (p : Matrix ι ι (CrossedProduct α)) : embed α p ∈ (Diagonal α).matrix :=
  fun i j => ⟨p i j, rfl⟩

def diagonalIso : CrossedProduct α ≃ₐ[𝕜] Diagonal α :=
  AlgEquiv.ofInjective CrossedProduct.diagonal diagonal_injective

private theorem isometry_diagonalIso_symm : Isometry (diagonalIso α).symm := by
  refine AddMonoidHomClass.isometry_of_norm (diagonalIso α).symm fun x => ?_
  have h (y : CrossedProduct α) : ‖diagonalIso α y‖ = ‖y‖ := norm_diagonal y
  rw [← h ((diagonalIso α).symm x), AlgEquiv.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] in
def recover (p : Matrix ι ι (Ell1 G (CrossedProduct α))) (hp : ∀ i j, p i j ∈ Diagonal α) :
    Matrix ι ι (CrossedProduct α) :=
  fun i j => (diagonalIso α).symm ⟨p i j, hp i j⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem embed_recover (p : Matrix ι ι (Ell1 G (CrossedProduct α)))
    (hp : ∀ i j, p i j ∈ Diagonal α) : embed α (recover α p hp) = p := by
  ext1 i j
  exact congrArg Subtype.val ((diagonalIso α).apply_symm_apply ⟨p i j, hp i j⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_recover {Z : Type*} [TopologicalSpace Z]
    {p : Z → Matrix ι ι (Ell1 G (CrossedProduct α))} (hp : Continuous p)
    (hd : ∀ x i j, p x i j ∈ Diagonal α) :
    Continuous fun x => recover α (p x) (hd x) :=
  continuous_matrix fun i j => (isometry_diagonalIso_symm α).continuous.comp
    ((hp.matrix_elem i j).subtype_mk fun x => hd x i j)

omit [Fintype ι] [DecidableEq ι] in
theorem embed_supp_iff {p : Matrix ι ι (CrossedProduct α)} {R : ι → G → ι → Prop} :
    Supp R (embed α p) ↔ ∀ i j g, p i j g ≠ 0 → R i g j := by
  constructor
  · intro h i j g hne
    exact h i j g fun hz => hne (by
      simpa using congrArg (fun x : CrossedProduct α => x g) (show single g (p i j g) = 0 from hz))
  · intro h i j g hne
    exact h i j g fun hz => hne (by rw [embed_apply, hz, single_zero])

variable [BottData 𝕜] [NormOneClass A] {m : ℕ}

def crossedProjection (z : ι → EFin G) (p : Matrix ι ι (CrossedProduct α)) (r : Fin (m + 1) → BR 𝕜) :=
  recover α (projection m z (embed α p) r)
    (projection_mem (Diagonal α) (isClosed_diagonal α) (embed_mem α p) m z r)

def crossedMoveWindows (z : ι → EFin G) (q : Matrix ι ι (CrossedProduct α))
    (s : I) (r : Fin (m + 1) → BR 𝕜) :=
  recover α (moveWindows m z (embed α q) s r) (moveWindows_mem (Diagonal α) (embed_mem α q) m z s r)

def crossedCorrectionPath (z : ι → EFin G) (q p : Matrix ι ι (CrossedProduct α))
    (s : I) (r : Fin (m + 1) → BR 𝕜) :=
  recover α (correctionPath m z (embed α q) (embed α p) s r)
    (correctionPath_mem (Diagonal α) (isClosed_diagonal α) (embed_mem α p) (embed_mem α q) m z s r)

@[simp] theorem embed_crossedProjection (z : ι → EFin G) (p : Matrix ι ι (CrossedProduct α))
    (r : Fin (m + 1) → BR 𝕜) :
    embed α (crossedProjection α z p r) = projection m z (embed α p) r :=
  embed_recover α _ _

@[simp] theorem embed_crossedMoveWindows (z : ι → EFin G) (q : Matrix ι ι (CrossedProduct α))
    (s : I) (r : Fin (m + 1) → BR 𝕜) :
    embed α (crossedMoveWindows α z q s r) = moveWindows m z (embed α q) s r :=
  embed_recover α _ _

@[simp] theorem embed_crossedCorrectionPath (z : ι → EFin G)
    (q p : Matrix ι ι (CrossedProduct α)) (s : I) (r : Fin (m + 1) → BR 𝕜) :
    embed α (crossedCorrectionPath α z q p s r) =
      correctionPath m z (embed α q) (embed α p) s r :=
  embed_recover α _ _

def crossedBottIter (q : Matrix ι ι (CrossedProduct α)) :
    (n : ℕ) → (Fin n → BR 𝕜) → Matrix (Index 𝕜 ι n) (Index 𝕜 ι n) (CrossedProduct α)
  | 0, _ => q
  | n + 1, r =>
    let v := crossedBottIter q n (fun k => r k.castSucc)
    skron v (bottE 𝕜 (r (Fin.last n))) + skron (1 - v) (bottE0 𝕜)

omit [BottData 𝕜] [NormOneClass A] [Fintype ι] [DecidableEq ι] in
private theorem embed_skron {κ : Type*} (p : Matrix ι ι (CrossedProduct α)) (e : Matrix κ κ 𝕜) :
    embed α (skron p e) = skron (embed α p) e := by
  ext1 i j
  change CrossedProduct.diagonal (e i.2 j.2 • p i.1 j.1) =
    e i.2 j.2 • CrossedProduct.diagonal (p i.1 j.1)
  exact map_smul _ _ _

omit [NormOneClass A] in
theorem embed_crossedBottIter (q : Matrix ι ι (CrossedProduct α)) (n : ℕ) (r : Fin n → BR 𝕜) :
    embed α (crossedBottIter α q n r) = bottIter (embed α q) n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [crossedBottIter, bottIter, bottMat, embed_add, embed_skron, embed_sub, embed_one]
    rw [ih]
    rfl

variable {Z : Type*} [TopologicalSpace Z]

structure CrossedLocalization (m : ℕ) (z : ι → EFin G)
    (q p : Z → Matrix ι ι (CrossedProduct α)) : Prop where
  continuous_projection : Continuous fun v : Z × (Fin (m + 1) → BR 𝕜) =>
    crossedProjection α z (p v.1) v.2
  idempotent : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), crossedProjection α z (p x) r * crossedProjection α z (p x) r =
    crossedProjection α z (p x) r
  positions : ∀ x r (i j : Index 𝕜 ι (m + 1)) g, crossedProjection α z (p x) r i j g ≠ 0 →
    finalLab m z r i = g • finalLab m z r j
  continuous_windows : Continuous fun v : I × Z × (Fin (m + 1) → BR 𝕜) =>
    crossedMoveWindows α z (q v.2.1) v.1 v.2.2
  continuous_correction : Continuous fun v : I × Z × (Fin (m + 1) → BR 𝕜) =>
    crossedCorrectionPath α z (q v.2.1) (p v.2.1) v.1 v.2.2
  idempotent_windows : ∀ (x : Z) (s : I) (r : Fin (m + 1) → BR 𝕜), crossedMoveWindows α z (q x) s r * crossedMoveWindows α z (q x) s r =
    crossedMoveWindows α z (q x) s r
  idempotent_correction : ∀ (x : Z) (s : I) (r : Fin (m + 1) → BR 𝕜),
    crossedCorrectionPath α z (q x) (p x) s r * crossedCorrectionPath α z (q x) (p x) s r =
      crossedCorrectionPath α z (q x) (p x) s r
  start : ∀ x r, crossedMoveWindows α z (q x) 0 r = crossedBottIter α (q x) (m + 1) r
  join : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), crossedCorrectionPath α z (q x) (p x) 0 r = crossedMoveWindows α z (q x) 1 r
  finish : ∀ (x : Z) (r : Fin (m + 1) → BR 𝕜), crossedCorrectionPath α z (q x) (p x) 1 r = crossedProjection α z (p x) r

theorem crossed_localize {C B δ e : ℝ} (h : Loc.Control 𝕜 m (m + 1) C B δ e)
    (z : ι → EFin G) (hz : ∀ i, (z i).1.support.ncard ≤ m)
    {p q : Z → Matrix ι ι (CrossedProduct α)} (hp : Continuous p) (hq : Continuous q)
    (hclose : ∀ x, Close B δ (embed α (q x)) (embed α (p x)))
    (hprop : ∀ x i j g, p x i j g ≠ 0 → dist1 (z i) (g • z j) ≤ e) :
    CrossedLocalization α m z q p := by
  have hloc := localize h hz ((continuous_embed α).comp hp) ((continuous_embed α).comp hq)
    hclose (fun x => (embed_supp_iff α).2 (hprop x))
  refine
    { continuous_projection := continuous_recover α hloc.continuous_projection fun v =>
        projection_mem (Diagonal α) (isClosed_diagonal α) (embed_mem α (p v.1)) m z v.2
      idempotent := ?_
      positions := ?_
      continuous_windows := continuous_recover α hloc.continuous_windows fun v =>
        moveWindows_mem (Diagonal α) (embed_mem α (q v.2.1)) m z v.1 v.2.2
      continuous_correction := continuous_recover α hloc.continuous_correction fun v =>
        correctionPath_mem (Diagonal α) (isClosed_diagonal α)
          (embed_mem α (p v.2.1)) (embed_mem α (q v.2.1)) m z v.1 v.2.2
      idempotent_windows := ?_
      idempotent_correction := ?_
      start := ?_
      join := ?_
      finish := ?_ }
  · intro x r
    apply embed_injective α
    have he := embed_crossedProjection α z (p x) r
    exact (embed_mul α _ _).trans ((congrArg₂ (· * ·) he he).trans
      ((hloc.idempotent x r).trans he.symm))
  · intro x r
    refine (embed_supp_iff α (p := crossedProjection α z (p x) r)
      (R := fun i g j => finalLab m z r i = g • finalLab m z r j)).1 ?_
    exact (embed_crossedProjection α z (p x) r).symm ▸ hloc.positions x r
  · intro x s r
    apply embed_injective α
    have he := embed_crossedMoveWindows α z (q x) s r
    exact (embed_mul α _ _).trans ((congrArg₂ (· * ·) he he).trans
      ((hloc.idempotent_windows x s r).trans he.symm))
  · intro x s r
    apply embed_injective α
    have he := embed_crossedCorrectionPath α z (q x) (p x) s r
    exact (embed_mul α _ _).trans ((congrArg₂ (· * ·) he he).trans
      ((hloc.idempotent_correction x s r).trans he.symm))
  · intro x r
    apply embed_injective α
    exact (embed_crossedMoveWindows α z (q x) 0 r).trans
      ((hloc.start x r).trans (embed_crossedBottIter α (q x) (m + 1) r).symm)
  · intro x r
    apply embed_injective α
    exact (embed_crossedCorrectionPath α z (q x) (p x) 0 r).trans
      ((hloc.join x r).trans (embed_crossedMoveWindows α z (q x) 1 r).symm)
  · intro x r
    apply embed_injective α
    exact (embed_crossedCorrectionPath α z (q x) (p x) 1 r).trans
      ((hloc.finish x r).trans (embed_crossedProjection α z (p x) r).symm)

theorem crossed_localize_of_almost {C B δ e Λ : ℝ} (h : Loc.Control 𝕜 m (m + 1) C B δ e)
    (hΛ : 2 ≤ Λ) (hB : 32 * Λ ≤ B) (z : ι → EFin G) (hz : ∀ i, (z i).1.support.ncard ≤ m)
    {p : Z → Matrix ι ι (CrossedProduct α)} (hp : Continuous p)
    (hn : ∀ x, ‖p x‖ ≤ Λ) (hd : ∀ x, ‖p x * p x - p x‖ ≤ δ)
    (hprop : ∀ x i j g, p x i j g ≠ 0 → dist1 (z i) (g • z j) ≤ e) :
    CrossedLocalization α m z (fun x => idemFix (p x)) p := by
  have hsmall x : 4 * ‖p x - p x * p x‖ < 1 := by
    rw [norm_sub_rev]
    linarith [hd x, h.eight]
  apply crossed_localize α h z hz hp (continuous_idemFix_comp hp hsmall) _ hprop
  intro x
  have hd' : ‖embed α (p x) * embed α (p x) - embed α (p x)‖ ≤ δ := by
    rw [← embed_mul, ← embed_sub, norm_embed]
    exact hd x
  have hclose := Close.initial hΛ hB h.eight (by simpa using hn x) hd'
  have he := map_idemFix (embedHom α).toNonUnitalRingHom (continuous_embed α) (hsmall x)
  change embed α (idemFix (p x)) = idemFix (embed α (p x)) at he
  rw [he]
  exact hclose

theorem crossedProjection_relative {p : Matrix ι ι (CrossedProduct α)}
    {X : Type*} [MulAction G X] {y : ι → X} (hp : ∀ i j g, p i j g ≠ 0 → y i = g • y j)
    (z : ι → EFin G) (r : Fin (m + 1) → BR 𝕜) :
    ∀ (i j : Index 𝕜 ι (m + 1)) g, crossedProjection α z p r i j g ≠ 0 →
      y (baseIndex (m + 1) i) = g • y (baseIndex (m + 1) j) := by
  have he : Ctrl y (embed α p) := (embed_supp_iff α).2 hp
  refine (embed_supp_iff α (p := crossedProjection α z p r)
    (R := fun i g j => y (baseIndex (m + 1) i) = g • y (baseIndex (m + 1) j))).1 ?_
  exact (embed_crossedProjection α z p r).symm ▸ (approxIter_ctrl he m z (m + 1) r).idemFix

theorem crossedMoveWindows_relative {q : Matrix ι ι (CrossedProduct α)}
    {X : Type*} [MulAction G X] {y : ι → X} (hq : ∀ i j g, q i j g ≠ 0 → y i = g • y j)
    (z : ι → EFin G) (s : I) (r : Fin (m + 1) → BR 𝕜) :
    ∀ (i j : Index 𝕜 ι (m + 1)) g, crossedMoveWindows α z q s r i j g ≠ 0 →
      y (baseIndex (m + 1) i) = g • y (baseIndex (m + 1) j) := by
  have he : Ctrl y (embed α q) := (embed_supp_iff α).2 hq
  refine (embed_supp_iff α (p := crossedMoveWindows α z q s r)
    (R := fun i g j => y (baseIndex (m + 1) i) = g • y (baseIndex (m + 1) j))).1 ?_
  exact (embed_crossedMoveWindows α z q s r).symm ▸
    exactIter_ctrl he m ((s : ℝ) * Loc.shift m) z (m + 1) r

theorem crossedCorrectionPath_relative {q p : Matrix ι ι (CrossedProduct α)}
    {X : Type*} [MulAction G X] {y : ι → X}
    (hq : ∀ i j g, q i j g ≠ 0 → y i = g • y j) (hp : ∀ i j g, p i j g ≠ 0 → y i = g • y j)
    (z : ι → EFin G) (s : I) (r : Fin (m + 1) → BR 𝕜) :
    ∀ (i j : Index 𝕜 ι (m + 1)) g, crossedCorrectionPath α z q p s r i j g ≠ 0 →
      y (baseIndex (m + 1) i) = g • y (baseIndex (m + 1) j) := by
  have he₁ : Ctrl y (embed α q) := (embed_supp_iff α).2 hq
  have he₂ : Ctrl y (embed α p) := (embed_supp_iff α).2 hp
  refine (embed_supp_iff α (p := crossedCorrectionPath α z q p s r)
    (R := fun i g j => y (baseIndex (m + 1) i) = g • y (baseIndex (m + 1) j))).1 ?_
  exact (embed_crossedCorrectionPath α z q p s r).symm ▸ correctionPath_ctrl (z := z) he₁ he₂ s r

theorem crossedProjection_eq_of_large (z : ι → EFin G) (p q : Matrix ι ι (CrossedProduct α))
    (r : Fin (m + 1) → BR 𝕜) (k : Fin (m + 1)) (hk : 34 ≤ ‖r k‖) :
    crossedProjection α z p r = crossedProjection α z q r := by
  apply embed_injective α
  exact (embed_crossedProjection α z p r).trans ((congrArg idemFix
    (approxIter_eq_of_large m z (embed α p) (embed α q) (m + 1) r k hk)).trans
      (embed_crossedProjection α z q r).symm)

theorem crossedComparison_eq_of_large (z : ι → EFin G) {q₀ q₁ : Matrix ι ι (CrossedProduct α)}
    (hq₀ : q₀ * q₀ = q₀) (hq₁ : q₁ * q₁ = q₁) (p₀ p₁ : Matrix ι ι (CrossedProduct α))
    (s : I) (r : Fin (m + 1) → BR 𝕜) (k : Fin (m + 1)) (hk : 34 ≤ ‖r k‖) :
    crossedMoveWindows α z q₀ s r = crossedMoveWindows α z q₁ s r ∧
    crossedCorrectionPath α z q₀ p₀ s r = crossedCorrectionPath α z q₁ p₁ s r := by
  have h₀ : embed α q₀ * embed α q₀ = embed α q₀ := by rw [← embed_mul, hq₀]
  have h₁ : embed α q₁ * embed α q₁ = embed α q₁ := by rw [← embed_mul, hq₁]
  have hw : 0 ≤ Loc.shift m := (Loc.shift_pos m).le
  constructor
  · apply embed_injective α
    have he := exactIter_eq_of_large m (mul_nonneg s.property.1 hw)
      (mul_le_of_le_one_left hw s.property.2) z h₀ h₁ _ r k hk
    exact (embed_crossedMoveWindows α z q₀ s r).trans
      (he.trans (embed_crossedMoveWindows α z q₁ s r).symm)
  · apply embed_injective α
    have he : correctionPath m z (embed α q₀) (embed α p₀) s r =
        correctionPath m z (embed α q₁) (embed α p₁) s r := by
      simp only [correctionPath]
      rw [exactIter_eq_of_large m hw le_rfl z h₀ h₁ _ r k hk,
        approxIter_eq_of_large m z (embed α p₀) (embed α p₁) (m + 1) r k hk]
    exact (embed_crossedCorrectionPath α z q₀ p₀ s r).trans
      (he.trans (embed_crossedCorrectionPath α z q₁ p₁ s r).symm)

def finalSimplexLab (m : ℕ) (z : ι → EFin G) (r : Fin (m + 1) → BR 𝕜) :
    Index 𝕜 ι (m + 1) → Proper.Simplex G :=
  fun i => ⟨finalLab m z r i⟩

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_finalSimplexLab (m : ℕ) (z : ι → EFin G)
    (hz : ∀ i, (z i).1.support.ncard ≤ m) (i : Index 𝕜 ι (m + 1)) :
    Continuous fun r : Fin (m + 1) → BR 𝕜 => finalSimplexLab m z r i := by
  let u := z (baseIndex (m + 1) i)
  have hc : Continuous fun r : Fin (m + 1) → BR 𝕜 => finalLab m z r i :=
    continuous_finalLab m (z := fun _ : (Fin (m + 1) → BR 𝕜) => z)
      (fun _ => continuous_const) continuous_id (fun _ => hz) i
  refine Proper.through_face hc u.finite_supp.toFinset ?_
  intro r g hg
  have h : g ∈ u.1.support := by
    apply support_preLab m (Loc.shift m) (windowTime (m + 1) r) u
    intro hzero
    apply hg
    change (newLab m (Loc.shift m) (windowTime (m + 1) r) u).1 g = 0
    rw [newLab_apply _ _ _ _ (hz _) _, hzero, zero_div]
  simpa using h

theorem CrossedLocalization.simplex_positions {z : ι → EFin G}
    {q p : Z → Matrix ι ι (CrossedProduct α)} (h : CrossedLocalization α m z q p)
    (x : Z) (r : Fin (m + 1) → BR 𝕜) (i j : Index 𝕜 ι (m + 1)) (g : G)
    (hne : crossedProjection α z (p x) r i j g ≠ 0) :
    finalSimplexLab m z r i = g • finalSimplexLab m z r j :=
  Proper.val_injective (h.positions x r i j g hne)

end Bost.GradedLoc
