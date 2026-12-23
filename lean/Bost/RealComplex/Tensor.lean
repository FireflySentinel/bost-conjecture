module

public import Bost.RealComplex.Stably
public import Bost.TopK.BottBlocks
public import Bost.Spec.Shear

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {D : Type*} [NormedRing D]

section Difference

variable {J : Type} [Fintype J] [DecidableEq J] {N : Type}

def diffCube (a b : C(N → I, Matrix J J D)) (ha : ∀ x, a x * a x = a x) (hb : ∀ x, b x * b x = b x)
    (h : ∀ x ∈ Cube.boundary N, a x = b x) : Cubes D J N :=
  ⟨⟨fun x => (relativeDifference ⟨a x, ha x⟩ ⟨b x, hb x⟩).val,
    (differenceMap a b).continuous.subtype_mk
      (fun x => (relativeDifference ⟨a x, ha x⟩ ⟨b x, hb x⟩).val.property)⟩,
    fun x hx => (relativeDifference ⟨a x, ha x⟩ ⟨b x, hb x⟩).property (Subtype.ext (h x hx))⟩

theorem difference_self (b : Matrix J J D) (hb : b * b = b) : difference b b = base J D :=
  congrArg Subtype.val ((relativeDifference ⟨b, hb⟩ ⟨b, hb⟩).property rfl)

theorem diffCube_hom (a b : C(I × (N → I), Matrix J J D)) (ha : ∀ z, a z * a z = a z)
    (hb : ∀ z, b z * b z = b z) (h : ∀ t x, x ∈ Cube.boundary N → a (t, x) = b (t, x))
    {p q : Cubes D J N} (hp : ∀ x, (p x).val = difference (a (0, x)) (b (0, x)))
    (hq : ∀ x, (q x).val = difference (a (1, x)) (b (1, x))) : GenLoop.Homotopic p q := by
  refine post_hom (fun z => ⟨difference (a z) (b z),
    (relativeDifference ⟨a z, ha z⟩ ⟨b z, hb z⟩).val.property⟩)
    ((differenceMap a b).continuous.subtype_mk _) (fun x => Subtype.ext (hp x).symm)
    (fun x => Subtype.ext (hq x).symm) (fun t x hx => ?_)
  exact (relativeDifference ⟨a (t, x), ha _⟩ ⟨b (t, x), hb _⟩).property (Subtype.ext (h t x hx))

theorem continuous_turn : Continuous (turn : Matrix J J D → Matrix (J ⊕ J) (J ⊕ J) D) := by
  have hu : Continuous fun x : Matrix J J D => upper (-x) :=
    continuous_const.matrix_fromBlocks continuous_id.neg continuous_const continuous_const
  have hl : Continuous fun x : Matrix J J D => lower x :=
    continuous_const.matrix_fromBlocks continuous_const continuous_id continuous_const
  exact (hu.matrix_mul hl).matrix_mul hu

theorem turn_zero : turn (0 : Matrix J J D) = 1 := by
  simp [turn, upper, lower, fromBlocks_one]

theorem turn_inv (x : Matrix J J D) : turn x * turn (-x) = 1 ∧ turn (-x) * turn x = 1 := by
  refine ⟨turn_cancel x, ?_⟩
  have h := turn_cancel (-x)
  rwa [neg_neg] at h

theorem conj_mul_conj {R : Type*} [Ring R] {d di : R} (h : di * d = 1) (a b : R) :
    (d * a * di) * (d * b * di) = d * (a * b) * di := by
  calc
    _ = d * a * (di * d) * b * di := by simp only [mul_assoc]
    _ = _ := by rw [h, mul_one, mul_assoc d a b]

theorem difference_conj {V W : Matrix J J D} (hVW : V * W = 1) (hWV : W * V = 1)
    (a b : Matrix J J D) :
    difference (V * a * W) (V * b * W) =
      fromBlocks V 0 0 V * difference a b * fromBlocks W 0 0 W := by
  have hd : fromBlocks W 0 0 W * fromBlocks V 0 0 V = (1 : Matrix (J ⊕ J) (J ⊕ J) D) := by
    simp [fromBlocks_multiply, hWV, fromBlocks_one]
  have hsub (x : Matrix J J D) : 1 - V * x * W = V * (1 - x) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVW]
  have hu (x : Matrix J J D) :
      upper (-(V * x * W)) = fromBlocks V 0 0 V * upper (-x) * fromBlocks W 0 0 W := by
    simp [upper, fromBlocks_multiply, hVW]
  have hl (x : Matrix J J D) :
      lower (V * x * W) = fromBlocks V 0 0 V * lower x * fromBlocks W 0 0 W := by
    simp [lower, fromBlocks_multiply, hVW]
  have ht (x : Matrix J J D) :
      turn (V * x * W) = fromBlocks V 0 0 V * turn x * fromBlocks W 0 0 W := by
    unfold turn
    rw [hu, hl, conj_mul_conj hd, conj_mul_conj hd]
  have hn (x : Matrix J J D) : -(V * x * W) = V * (-x) * W := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
  have hm : fromBlocks (V * a * W) 0 0 (V * (1 - b) * W) =
      fromBlocks V 0 0 V * fromBlocks a 0 0 (1 - b) * fromBlocks W 0 0 W := by
    simp [fromBlocks_multiply]
  unfold difference
  rw [hsub, hn, ht, ht, hm, conj_mul_conj hd, conj_mul_conj hd]

end Difference

variable [NormedAlgebra ℂ D]

section Mix

variable {J J' K K' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

def mix (P : Matrix J J D) (Q E : Matrix K K ℂ) : Matrix (J × K) (J × K) D :=
  skron P Q + skron (1 - P) E

omit [DecidableEq J] [DecidableEq K] in
theorem skron_mul (p p' : Matrix J J D) (e e' : Matrix K K ℂ) :
    skron p e * skron p' e' = skron (p * p') (e * e') := by
  have happ (a : Matrix J J D) (b : Matrix K K ℂ) (x y) : skron a b x y = b x.2 y.2 • a x.1 y.1 := rfl
  ext x y
  simp only [Matrix.mul_apply, happ, Fintype.sum_prod_type, Finset.sum_smul,
    Finset.smul_sum, smul_mul_smul_comm]

omit [Fintype J] [Fintype K] in
theorem skron_one : skron (1 : Matrix J J D) (1 : Matrix K K ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  change (1 : Matrix K K ℂ) k k' • (1 : Matrix J J D) i i' = _
  by_cases h : i = i' <;> by_cases h' : k = k' <;> simp [Matrix.one_apply, h, h']

theorem mix_mul (P : Matrix J J D) (hP : P * P = P) (Q Q' E E' : Matrix K K ℂ) :
    mix P Q E * mix P Q' E' = mix P (Q * Q') (E * E') := by
  have h₁ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h₂ : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have h₃ : (1 - P) * (1 - P) = 1 - P := (show IsIdempotentElem P from hP).one_sub
  have hz (e : Matrix K K ℂ) : skron (0 : Matrix J J D) e = 0 := by
    ext x y
    change e x.2 y.2 • (0 : D) = 0
    rw [smul_zero]
  simp only [mix, mul_add, add_mul, skron_mul, hP, h₁, h₂, h₃, hz, add_zero, zero_add]

theorem mix_idem {P : Matrix J J D} {Q E : Matrix K K ℂ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hE : E * E = E) : mix P Q E * mix P Q E = mix P Q E := by
  rw [mix_mul P hP, hQ, hE]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem mix_self (P : Matrix J J D) (E : Matrix K K ℂ) : mix P E E = skron 1 E := by
  ext x y
  change E x.2 y.2 • P x.1 y.1 + E x.2 y.2 • (1 - P) x.1 y.1 = E x.2 y.2 • (1 : Matrix J J D) x.1 y.1
  rw [← smul_add, Matrix.sub_apply, add_sub_cancel]

omit [Fintype J] [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] in
theorem mix_submatrix_right (f : K' ≃ K) (P : Matrix J J D) (Q E : Matrix K K ℂ) :
    mix P (Q.submatrix f f) (E.submatrix f f) =
      (mix P Q E).submatrix ((Equiv.refl J).prodCongr f) ((Equiv.refl J).prodCongr f) := rfl

omit [Fintype J] [Fintype J'] [Fintype K] [DecidableEq K] in
theorem mix_blocks_left (P : Matrix J J D) (P' : Matrix J' J' D) (Q E : Matrix K K ℂ) :
    mix (fromBlocks P 0 0 P') Q E =
      (fromBlocks (mix P Q E) 0 0 (mix P' Q E)).submatrix
        (Equiv.sumProdDistrib J J' K) (Equiv.sumProdDistrib J J' K) := by
  unfold mix
  rw [one_sub_blocks]
  ext ⟨i | i, b⟩ ⟨k | k, c⟩ <;> simp [skron]

omit [Fintype J] [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] in
theorem mix_blocks_right (P : Matrix J J D) (Q E : Matrix K K ℂ) (Q' E' : Matrix K' K' ℂ) :
    mix P (fromBlocks Q 0 0 Q') (fromBlocks E 0 0 E') =
      (fromBlocks (mix P Q E) 0 0 (mix P Q' E')).submatrix
        (Equiv.prodSumDistrib J K K') (Equiv.prodSumDistrib J K K') := by
  ext ⟨i, b | b⟩ ⟨k, c | c⟩ <;> simp [mix, skron]

theorem mix_conj_left {T Ti : Matrix J J D} (h : T * Ti = 1) (A : Matrix J J D)
    (Q E : Matrix K K ℂ) : mix (T * A * Ti) Q E =
      skron T (1 : Matrix K K ℂ) * mix A Q E * skron Ti (1 : Matrix K K ℂ) := by
  have hs : 1 - T * A * Ti = T * (1 - A) * Ti := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h]
  unfold mix
  rw [hs, Matrix.mul_add, Matrix.add_mul]
  simp only [skron_mul, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq K] in
theorem mix_conj_right (S Si : Matrix K K ℂ) (P : Matrix J J D) (Q E : Matrix K K ℂ) :
    mix P (S * Q * Si) (S * E * Si) =
      skron (1 : Matrix J J D) S * mix P Q E * skron (1 : Matrix J J D) Si := by
  unfold mix
  rw [Matrix.mul_add, Matrix.add_mul]
  simp only [skron_mul, Matrix.one_mul, Matrix.mul_one]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem continuous_mix {Z : Type*} [TopologicalSpace Z] {P : Z → Matrix J J D}
    {Q E : Z → Matrix K K ℂ} (hP : Continuous P) (hQ : Continuous Q) (hE : Continuous E) :
    Continuous fun z => mix (P z) (Q z) (E z) := by
  refine continuous_matrix fun x y => ?_
  change Continuous fun z => Q z x.2 y.2 • P z x.1 y.1 + E z x.2 y.2 • (1 - P z) x.1 y.1
  exact ((hQ.matrix_elem _ _).smul (hP.matrix_elem _ _)).add
    ((hE.matrix_elem _ _).smul ((continuous_const.sub hP).matrix_elem _ _))

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem continuous_skron {Z : Type*} [TopologicalSpace Z] {P : Z → Matrix J J D}
    {Q : Z → Matrix K K ℂ} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun z => skron (P z) (Q z) :=
  continuous_matrix fun _ _ => (hQ.matrix_elem _ _).smul (hP.matrix_elem _ _)

end Mix

variable {ι κ μ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] [Fintype α] [DecidableEq α] {N M L : Type}

theorem base_idem' (ι : Type) [Fintype ι] [DecidableEq ι] (A : Type*) [Ring A] :
    base ι A * base ι A = base ι A := (reference A ι).property

def tens (p : Cubes D ι N) (Y : Cubes ℂ κ M) : Cubes D ((ι ⊕ ι) × (κ ⊕ κ)) (N ⊕ M) :=
  have hx : Continuous fun x : N ⊕ M → I => (p (fun i => x (.inl i))).val :=
    p.val.continuous.subtype_val.comp (continuous_pi fun i => continuous_apply _)
  have hy : Continuous fun x : N ⊕ M → I => (Y (fun i => x (.inr i))).val :=
    Y.val.continuous.subtype_val.comp (continuous_pi fun i => continuous_apply _)
  diffCube
    ⟨fun x => mix (p (fun i => x (.inl i))).val (Y (fun i => x (.inr i))).val (base κ ℂ),
      continuous_mix hx hy continuous_const⟩
    ⟨fun x => mix (base ι D) (Y (fun i => x (.inr i))).val (base κ ℂ),
      continuous_mix continuous_const hy continuous_const⟩
    (fun _ => mix_idem (p _).property (Y _).property (base_idem' κ ℂ))
    (fun _ => mix_idem (base_idem' ι D) (Y _).property (base_idem' κ ℂ))
    (by
      rintro x ⟨i | i, hi⟩
      · exact congrArg (fun P : Proj D ι => mix P.val (Y (fun i => x (.inr i))).val (base κ ℂ))
          (p.property (fun i => x (.inl i)) ⟨i, hi⟩)
      · have h : (Y (fun i => x (.inr i))).val = base κ ℂ :=
          congrArg Subtype.val (Y.property (fun i => x (.inr i)) ⟨i, hi⟩)
        change mix _ (Y (fun i => x (.inr i))).val _ = mix _ (Y (fun i => x (.inr i))).val _
        rw [h, mix_self, mix_self])

theorem tens_hom_right (p : Cubes D ι N) {Y Y' : Cubes ℂ κ M} (h : GenLoop.Homotopic Y Y') :
    GenLoop.Homotopic (tens p Y) (tens p Y') := by
  obtain ⟨H⟩ := h
  have hx : Continuous fun z : I × (N ⊕ M → I) => (p (fun i => z.2 (.inl i))).val :=
    p.val.continuous.subtype_val.comp (continuous_pi fun i =>
      (continuous_apply _).comp continuous_snd)
  have hy : Continuous fun z : I × (N ⊕ M → I) => (H (z.1, fun i => z.2 (.inr i))).val :=
    continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)))
  refine diffCube_hom
    ⟨fun z => mix (p (fun i => z.2 (.inl i))).val (H (z.1, fun i => z.2 (.inr i))).val (base κ ℂ),
      continuous_mix hx hy continuous_const⟩
    ⟨fun z => mix (base ι D) (H (z.1, fun i => z.2 (.inr i))).val (base κ ℂ),
      continuous_mix continuous_const hy continuous_const⟩
    (fun _ => mix_idem (p _).property (H _).property (base_idem' κ ℂ))
    (fun _ => mix_idem (base_idem' ι D) (H _).property (base_idem' κ ℂ))
    ?_ (fun x => ?_) (fun x => ?_)
  · rintro t x ⟨i | i, hi⟩
    · exact congrArg (fun P : Proj D ι => mix P.val (H (t, fun i => x (.inr i))).val (base κ ℂ))
        (p.property (fun i => x (.inl i)) ⟨i, hi⟩)
    · have hb : (H (t, fun i => x (.inr i))).val = base κ ℂ :=
        congrArg Subtype.val ((H.prop' t (fun i => x (.inr i)) ⟨i, hi⟩).trans
          (Y.property (fun i => x (.inr i)) ⟨i, hi⟩))
      change mix _ (H (t, fun i => x (.inr i))).val _ = mix _ (H (t, fun i => x (.inr i))).val _
      rw [hb, mix_self, mix_self]
  · change _ = difference (mix _ (H (0, _)).val _) (mix _ (H (0, _)).val _)
    rw [H.apply_zero]
    rfl
  · change _ = difference (mix _ (H (1, _)).val _) (mix _ (H (1, _)).val _)
    rw [H.apply_one]
    rfl

theorem tens_inCoords_right (p : Cubes D ι N) (e : κ ≃ μ) (Y : Cubes ℂ κ M) :
    tens p (Cubes.inCoords e Y) =
      Cubes.inCoords ((Equiv.refl (ι ⊕ ι)).prodCongr (pair e)) (tens p Y) := by
  refine GenLoop.ext _ _ fun x => Subtype.ext ?_
  have hb : base μ ℂ = (base κ ℂ).submatrix (pair e.symm) (pair e.symm) :=
    (congrArg Subtype.val (relabel_ref (A := ℂ) e)).symm
  let y := Y (fun i => x (.inr i))
  let P := p (fun i => x (.inl i))
  change difference (mix P.val (y.val.submatrix (pair e.symm) (pair e.symm)) (base μ ℂ))
      (mix (base ι D) (y.val.submatrix (pair e.symm) (pair e.symm)) (base μ ℂ)) =
    (difference (mix P.val y.val (base κ ℂ)) (mix (base ι D) y.val (base κ ℂ))).submatrix
      (pair ((Equiv.refl (ι ⊕ ι)).prodCongr (pair e)).symm)
      (pair ((Equiv.refl (ι ⊕ ι)).prodCongr (pair e)).symm)
  rw [hb, mix_submatrix_right, mix_submatrix_right, difference_reindex]
  rfl

theorem tens_right (p : Cubes D ι N) (Y : Cubes ℂ κ M) :
    tens p (Cubes.right α Y) =
      Cubes.inCoords ((Equiv.prodSumDistrib (ι ⊕ ι) (κ ⊕ κ) (α ⊕ α)).symm.trans
          ((Equiv.refl (ι ⊕ ι)).prodCongr (interleave κ α).symm))
        (Cubes.right ((ι ⊕ ι) × (α ⊕ α)) (tens p Y)) := by
  refine GenLoop.ext _ _ fun x => Subtype.ext ?_
  let y := Y (fun i => x (.inr i))
  let P := p (fun i => x (.inl i))
  have hb : base (κ ⊕ α) ℂ =
      (fromBlocks (base κ ℂ) 0 0 (base α ℂ)).submatrix (interleave κ α) (interleave κ α) :=
    (congrArg Subtype.val (blockSum_ref (A := ℂ) (ι := κ) (κ := α))).symm
  have hm (Q : Matrix (ι ⊕ ι) (ι ⊕ ι) D) :
      mix Q ((fromBlocks y.val 0 0 (base α ℂ)).submatrix (interleave κ α) (interleave κ α))
          (base (κ ⊕ α) ℂ) =
        ((fromBlocks (mix Q y.val (base κ ℂ)) 0 0 (skron 1 (base α ℂ))).submatrix
          (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)).submatrix
          ((Equiv.refl (ι ⊕ ι)).prodCongr (interleave κ α))
          ((Equiv.refl (ι ⊕ ι)).prodCongr (interleave κ α)) := by
    rw [hb, mix_submatrix_right, mix_blocks_right, mix_self]
  have hr : (skron 1 (base α ℂ) : Matrix ((ι ⊕ ι) × (α ⊕ α)) _ D) * skron 1 (base α ℂ) =
      skron 1 (base α ℂ) := by
    rw [skron_mul, Matrix.one_mul, base_idem']
  change difference (mix P.val ((fromBlocks y.val 0 0 (base α ℂ)).submatrix
      (interleave κ α) (interleave κ α)) (base (κ ⊕ α) ℂ))
    (mix (base ι D) ((fromBlocks y.val 0 0 (base α ℂ)).submatrix
      (interleave κ α) (interleave κ α)) (base (κ ⊕ α) ℂ)) = _
  rw [hm, hm, difference_reindex, difference_reindex, difference_blocks,
    difference_self _ hr]
  apply Matrix.ext
  rintro (⟨a, (k | k) | (k | k)⟩ | ⟨a, (k | k) | (k | k)⟩)
    (⟨b, (l | l) | (l | l)⟩ | ⟨b, (l | l) | (l | l)⟩) <;> rfl

theorem Stably.tens (p : Cubes D ι N) {Y : Cubes ℂ κ M} {Y' : Cubes ℂ μ M} (h : Stably Y Y') :
    Stably (tens p Y) (tens p Y') := by
  obtain ⟨γ, _, _, r, r', hY, hY', H⟩ := h
  have key {β : Type} [Fintype β] [DecidableEq β] (Z : Cubes ℂ β M) (h : Cubes.Expands Z r ∨
      Cubes.Expands Z r') : ∀ s : Cubes ℂ γ M, Cubes.Expands Z s →
      Cubes.Expands (RealComplex.tens p Z) (RealComplex.tens p s) := by
    rintro s ⟨w, rfl⟩
    unfold Cubes.place
    rw [tens_inCoords_right]
    exact Cubes.Expands.trans ⟨_, (tens_right p Z).symm⟩ (expands_relabel _ _)
  exact ((Stably.of_expands (key Y (.inl hY) r hY)).trans
    (Stably.of_homotopic (tens_hom_right p H))).trans
    (Stably.of_expands (key Y' (.inr hY') r' hY')).symm

omit [NormedAlgebra ℂ D] in
theorem diag_conj_homotopic {H : Type} [Fintype H] [DecidableEq H] {p q : Cubes D H N}
    (V W : C(I × (N → I), Matrix H H D)) (hVW : ∀ z, V z * W z = 1) (hWV : ∀ z, W z * V z = 1)
    (h₀ : ∀ x, V (0, x) = 1)
    (h₁ : ∀ x, (q x).val = fromBlocks (V (1, x)) 0 0 (V (1, x)) * (p x).val *
      fromBlocks (W (1, x)) 0 0 (W (1, x))) : GenLoop.Homotopic p q := by
  refine conj_homotopic
    ⟨fun z => fromBlocks (V z) 0 0 (V z),
      V.continuous.matrix_fromBlocks continuous_const continuous_const V.continuous⟩
    ⟨fun z => fromBlocks (W z) 0 0 (W z),
      W.continuous.matrix_fromBlocks continuous_const continuous_const W.continuous⟩
    (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun x => ?_) h₁
  · change fromBlocks (V z) 0 0 (V z) * fromBlocks (W z) 0 0 (W z) = 1
    simp [fromBlocks_multiply, hVW, fromBlocks_one]
  · change fromBlocks (W z) 0 0 (W z) * fromBlocks (V z) 0 0 (V z) = 1
    simp [fromBlocks_multiply, hWV, fromBlocks_one]
  · change fromBlocks (V z) 0 0 (V z) * base H D = base H D * fromBlocks (V z) 0 0 (V z)
    simp [base, fromBlocks_multiply]
  · change fromBlocks (V (0, x)) 0 0 (V (0, x)) = 1
    rw [h₀, fromBlocks_one]

set_option synthInstance.maxSize 1024 in
theorem tens_assoc (p : Cubes D ι N) (Y : Cubes ℂ κ M) (Z : Cubes ℂ μ L) :
    Stably (tens (tens p Y) Z)
      (Bost.Period.changeAxes (Equiv.sumAssoc N M L).symm (tens p (tens Y Z))) := by
  have hl : Continuous fun x : (N ⊕ M) ⊕ L → I => (p (fun i => x (.inl (.inl i)))).val :=
    p.val.continuous.subtype_val.comp (continuous_pi fun i => continuous_apply _)
  have hm : Continuous fun x : (N ⊕ M) ⊕ L → I => (Y (fun i => x (.inl (.inr i)))).val :=
    Y.val.continuous.subtype_val.comp (continuous_pi fun i => continuous_apply _)
  have hr : Continuous fun x : (N ⊕ M) ⊕ L → I => (Z (fun i => x (.inr i))).val :=
    Z.val.continuous.subtype_val.comp (continuous_pi fun i => continuous_apply _)
  let P (x : (N ⊕ M) ⊕ L → I) := (p (fun i => x (.inl (.inl i)))).val
  let y (x : (N ⊕ M) ⊕ L → I) := (Y (fun i => x (.inl (.inr i)))).val
  let z (x : (N ⊕ M) ⊕ L → I) := (Z (fun i => x (.inr i))).val
  let w (x : (N ⊕ M) ⊕ L → I) := mix (y x) (z x) (base μ ℂ)
  let w₀ (x : (N ⊕ M) ⊕ L → I) := mix (base κ ℂ) (z x) (base μ ℂ)
  have hPP (x) : P x * P x = P x := (p _).property
  have hyy (x) : y x * y x = y x := (Y _).property
  have hzz (x) : z x * z x = z x := (Z _).property
  have hww (x) : w x * w x = w x := mix_idem (hyy x) (hzz x) (base_idem' μ ℂ)
  have hw₀ (x) : w₀ x * w₀ x = w₀ x := mix_idem (base_idem' κ ℂ) (hzz x) (base_idem' μ ℂ)
  have cw : Continuous w := continuous_mix hm hr continuous_const
  have cw₀ : Continuous w₀ := continuous_mix continuous_const hr continuous_const
  let core : Cubes D ((ι ⊕ ι) × ((κ ⊕ κ) × (μ ⊕ μ))) ((N ⊕ M) ⊕ L) :=
    diffCube ⟨fun x => mix (P x) (w x) (w₀ x), continuous_mix hl cw cw₀⟩
      ⟨fun x => mix (base ι D) (w x) (w₀ x), continuous_mix continuous_const cw cw₀⟩
      (fun x => mix_idem (hPP x) (hww x) (hw₀ x))
      (fun x => mix_idem (base_idem' ι D) (hww x) (hw₀ x))
      (by
        rintro x ⟨(i | i) | i, hi⟩
        · have h : P x = base ι D :=
            congrArg Subtype.val (p.property (fun i => x (.inl (.inl i))) ⟨i, hi⟩)
          change mix (P x) (w x) (w₀ x) = mix (base ι D) (w x) (w₀ x)
          rw [h]
        · have h : y x = base κ ℂ :=
            congrArg Subtype.val (Y.property (fun i => x (.inl (.inr i))) ⟨i, hi⟩)
          have hw : w x = w₀ x := by simp only [w, w₀, h]
          change mix (P x) (w x) (w₀ x) = mix (base ι D) (w x) (w₀ x)
          rw [hw, mix_self, mix_self]
        · have h : z x = base μ ℂ :=
            congrArg Subtype.val (Z.property (fun i => x (.inr i)) ⟨i, hi⟩)
          have hw : w x = w₀ x := by simp only [w, w₀, h, mix_self]
          change mix (P x) (w x) (w₀ x) = mix (base ι D) (w x) (w₀ x)
          rw [hw, mix_self, mix_self])
  have left : Stably (tens (tens p Y) Z) core := by
    let H := ((ι ⊕ ι) × (κ ⊕ κ) ⊕ (ι ⊕ ι) × (κ ⊕ κ)) × (μ ⊕ μ)
    let f : (ι ⊕ ι) × ((κ ⊕ κ) × (μ ⊕ μ)) ⊕ ((ι ⊕ ι) × (κ ⊕ κ)) × (μ ⊕ μ) ≃ H :=
      (Equiv.sumCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _)).trans
        (Equiv.sumProdDistrib _ _ _).symm
    let b (x : (N ⊕ M) ⊕ L → I) := mix (base ι D) (y x) (base κ ℂ)
    have cb : Continuous b := continuous_mix continuous_const hm continuous_const
    let s : C(I × ((N ⊕ M) ⊕ L → I), Matrix ((ι ⊕ ι) × (κ ⊕ κ)) ((ι ⊕ ι) × (κ ⊕ κ)) D) :=
      ⟨fun v => ((v.1 : ℝ) : ℂ) • (1 - b v.2),
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_const.sub (cb.comp continuous_snd))⟩
    let V : C(I × ((N ⊕ M) ⊕ L → I), Matrix H H D) :=
      ⟨fun v => skron (turn (s v)) (1 : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ),
        continuous_skron (continuous_turn.comp s.continuous) continuous_const⟩
    let W : C(I × ((N ⊕ M) ⊕ L → I), Matrix H H D) :=
      ⟨fun v => skron (turn (-s v)) (1 : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ),
        continuous_skron (continuous_turn.comp s.continuous.neg) continuous_const⟩
    refine (Stably.of_homotopic (diag_conj_homotopic (q := tens (tens p Y) Z)
      (p := Cubes.inCoords f (Cubes.right _ core)) V W (fun v => ?_) (fun v => ?_) (fun x => ?_)
      (fun x => ?_))).symm.trans (Stably.of_expands ⟨f, rfl⟩).symm
    · change skron (turn (s v)) 1 * skron (turn (-s v)) 1 = 1
      rw [skron_mul, (turn_inv _).1, Matrix.one_mul, skron_one]
    · change skron (turn (-s v)) 1 * skron (turn (s v)) 1 = 1
      rw [skron_mul, (turn_inv _).2, Matrix.one_mul, skron_one]
    · have h : s (0, x) = 0 := by
        change ((0 : ℝ) : ℂ) • (1 - b x) = 0
        rw [Complex.ofReal_zero, zero_smul]
      change skron (turn (s (0, x))) 1 = 1
      rw [h, turn_zero, skron_one]
    · have h : s (1, x) = 1 - b x := by
        change ((1 : ℝ) : ℂ) • (1 - b x) = 1 - b x
        rw [Complex.ofReal_one, one_smul]
      change (tens (tens p Y) Z x).val = fromBlocks (skron (turn (s (1, x))) 1) 0 0
        (skron (turn (s (1, x))) 1) * (Cubes.inCoords f (Cubes.right _ core) x).val *
        fromBlocks (skron (turn (-s (1, x))) 1) 0 0 (skron (turn (-s (1, x))) 1)
      rw [h]
      let a := mix (P x) (y x) (base κ ℂ)
      let T := turn (1 - b x)
      let Ti := turn (-(1 - b x))
      have hT : T * Ti = 1 := (turn_inv _).1
      have hTi : Ti * T = 1 := (turn_inv _).2
      have hb : b x * b x = b x := mix_idem (base_idem' ι D) (hyy x) (base_idem' κ ℂ)
      have hX : difference a (b x) = T * fromBlocks a 0 0 (1 - b x) * Ti := rfl
      have hE : base ((ι ⊕ ι) × (κ ⊕ κ)) D = T * fromBlocks (b x) 0 0 (1 - b x) * Ti :=
        (difference_self _ hb).symm
      have cT : skron T (1 : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ) * skron Ti (1 : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ) = 1 := by
        rw [skron_mul, hT, Matrix.one_mul, skron_one]
      have cTi : skron Ti (1 : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ) * skron T (1 : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ) = 1 := by
        rw [skron_mul, hTi, Matrix.one_mul, skron_one]
      have hb' : (1 - b x) * (1 - b x) = 1 - b x :=
        (show IsIdempotentElem (b x) from hb).one_sub
      have href := difference_self (mix (1 - b x) (z x) (base μ ℂ))
        (mix_idem hb' (hzz x) (base_idem' μ ℂ))
      have ha : mix a (z x) (base μ ℂ) = (mix (P x) (w x) (w₀ x)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
        ext ⟨⟨i, k⟩, l⟩ ⟨⟨i', k'⟩, l'⟩
        simp only [a, w, w₀, mix, skron, Matrix.add_apply, Matrix.sub_apply, Matrix.submatrix_apply,
          Equiv.prodAssoc_apply, Matrix.one_apply, Prod.ext_iff]
        by_cases hi : i = i' <;> by_cases hk : k = k' <;>
          simp only [hi, hk, and_true, and_false, ite_true, ite_false] <;>
          module
      have hbb : mix (b x) (z x) (base μ ℂ) = (mix (base ι D) (w x) (w₀ x)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
        ext ⟨⟨i, k⟩, l⟩ ⟨⟨i', k'⟩, l'⟩
        simp only [b, w, w₀, mix, skron, Matrix.add_apply, Matrix.sub_apply, Matrix.submatrix_apply,
          Equiv.prodAssoc_apply, Matrix.one_apply, Prod.ext_iff]
        by_cases hi : i = i' <;> by_cases hk : k = k' <;>
          simp only [hi, hk, and_true, and_false, ite_true, ite_false] <;>
          module
      change difference (mix (difference a (b x)) (z x) (base μ ℂ))
        (mix (base ((ι ⊕ ι) × (κ ⊕ κ)) D) (z x) (base μ ℂ)) = _
      rw [hX, hE, mix_conj_left hT, mix_conj_left hT, difference_conj cT cTi, mix_blocks_left,
        mix_blocks_left, difference_reindex, difference_blocks, href, ha, hbb, difference_reindex]
      refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
      apply Matrix.ext
      rintro (⟨i | i, l⟩ | ⟨i | i, l⟩) (⟨j | j, k⟩ | ⟨j | j, k⟩) <;> rfl
  have right : Stably (Bost.Period.changeAxes (Equiv.sumAssoc N M L).symm (tens p (tens Y Z)))
      core := by
    let K := (κ ⊕ κ) × (μ ⊕ μ)
    let f : (ι ⊕ ι) × K ⊕ (ι ⊕ ι) × K ≃ (ι ⊕ ι) × (K ⊕ K) := (Equiv.prodSumDistrib _ _ _).symm
    let s : C(I × ((N ⊕ M) ⊕ L → I), Matrix K K ℂ) :=
      ⟨fun v => ((v.1 : ℝ) : ℂ) • (1 - w₀ v.2),
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_const.sub (cw₀.comp continuous_snd))⟩
    let V : C(I × ((N ⊕ M) ⊕ L → I), Matrix ((ι ⊕ ι) × (K ⊕ K)) ((ι ⊕ ι) × (K ⊕ K)) D) :=
      ⟨fun v => skron (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) D) (turn (s v)),
        continuous_skron continuous_const (continuous_turn.comp s.continuous)⟩
    let W : C(I × ((N ⊕ M) ⊕ L → I), Matrix ((ι ⊕ ι) × (K ⊕ K)) ((ι ⊕ ι) × (K ⊕ K)) D) :=
      ⟨fun v => skron (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) D) (turn (-s v)),
        continuous_skron continuous_const (continuous_turn.comp s.continuous.neg)⟩
    refine (Stably.of_homotopic (diag_conj_homotopic
      (q := Bost.Period.changeAxes (Equiv.sumAssoc N M L).symm (tens p (tens Y Z)))
      (p := Cubes.inCoords f (Cubes.right _ core)) V W (fun v => ?_) (fun v => ?_) (fun x => ?_)
      (fun x => ?_))).symm.trans (Stably.of_expands ⟨f, rfl⟩).symm
    · change skron 1 (turn (s v)) * skron 1 (turn (-s v)) = 1
      rw [skron_mul, (turn_inv _).1, Matrix.one_mul, skron_one]
    · change skron 1 (turn (-s v)) * skron 1 (turn (s v)) = 1
      rw [skron_mul, (turn_inv _).2, Matrix.one_mul, skron_one]
    · have h : s (0, x) = 0 := by
        change ((0 : ℝ) : ℂ) • (1 - w₀ x) = 0
        rw [Complex.ofReal_zero, zero_smul]
      change skron 1 (turn (s (0, x))) = 1
      rw [h, turn_zero, skron_one]
    · have h : s (1, x) = 1 - w₀ x := by
        change ((1 : ℝ) : ℂ) • (1 - w₀ x) = 1 - w₀ x
        rw [Complex.ofReal_one, one_smul]
      change (Bost.Period.changeAxes (Equiv.sumAssoc N M L).symm (tens p (tens Y Z)) x).val =
        fromBlocks (skron 1 (turn (s (1, x)))) 0 0 (skron 1 (turn (s (1, x)))) *
          (Cubes.inCoords f (Cubes.right _ core) x).val *
          fromBlocks (skron 1 (turn (-s (1, x)))) 0 0 (skron 1 (turn (-s (1, x))))
      rw [h]
      let S := turn (1 - w₀ x)
      let Si := turn (-(1 - w₀ x))
      have hS : S * Si = 1 := (turn_inv _).1
      have hSi : Si * S = 1 := (turn_inv _).2
      have cS : skron (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) D) S * skron (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) D) Si = 1 := by
        rw [skron_mul, hS, Matrix.one_mul, skron_one]
      have cSi : skron (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) D) Si * skron (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) D) S = 1 := by
        rw [skron_mul, hSi, Matrix.one_mul, skron_one]
      have hY : difference (w x) (w₀ x) = S * fromBlocks (w x) 0 0 (1 - w₀ x) * Si := rfl
      have hE : base K ℂ = S * fromBlocks (w₀ x) 0 0 (1 - w₀ x) * Si :=
        (difference_self _ (hw₀ x)).symm
      have hr : (skron 1 (1 - w₀ x) : Matrix ((ι ⊕ ι) × K) _ D) * skron 1 (1 - w₀ x) =
          skron 1 (1 - w₀ x) := by
        rw [skron_mul, Matrix.one_mul,
          (show IsIdempotentElem (w₀ x) from hw₀ x).one_sub.eq]
      change difference (mix (P x) (difference (w x) (w₀ x)) (base K ℂ))
        (mix (base ι D) (difference (w x) (w₀ x)) (base K ℂ)) = _
      rw [hY, hE, mix_conj_right, mix_conj_right, difference_conj cS cSi, mix_blocks_right,
        mix_blocks_right, mix_self, mix_self, difference_reindex, difference_blocks,
        difference_self _ hr]
      refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
      apply Matrix.ext
      rintro (⟨a, k | k⟩ | ⟨a, k | k⟩) (⟨b, l | l⟩ | ⟨b, l | l⟩) <;> rfl
  exact left.trans right.symm

end Bost.RealComplex
