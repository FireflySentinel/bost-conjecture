import Bost.Approx
import Bost.Subsimplex
import Bost.WordCont

/-!
# From transfer data to controlled matrices

We evaluate in matrices over the scalars and extend the evaluated
coefficients by zero. Exchanging the two finite matrix indices with
the group variable is contractive in the direction used below.
-/

noncomputable section
open scoped Matrix.Norms.Operator ENNReal unitInterval
namespace Bost

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {H : Subgroup G}
  {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

namespace TransferData

def flatten (H : Subgroup G) : Matrix S S (Ell1 H (Matrix ι ι 𝕜)) →+* Mat 𝕜 G (S × ι) :=
  (Matrix.compRingEquiv S ι _).toRingHom.comp
    (((Ell1.matrixEquiv G 𝕜 ι).symm.toRingHom.comp (Ell1.ofSubgroup _ H)).mapMatrix)

theorem flatten_apply (Q : Matrix S S (Ell1 H (Matrix ι ι 𝕜))) (i j : S × ι) (g : G) :
    flatten H Q i j g = Ell1.ofSubgroup _ H (Q i.1 j.1) g i.2 j.2 := rfl

theorem norm_flatten (Q : Matrix S S (Ell1 H (Matrix ι ι 𝕜))) :
    ‖flatten H Q‖ ≤ ‖Q‖ := by
  refine Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_
  rw [Fintype.sum_prod_type]
  apply le_trans _ (Ell1.matrix_row_sum_le Q i.1)
  refine Finset.sum_le_sum fun j _ => ?_
  let V := Ell1.ofSubgroup _ H (Q i.1 j)
  let W := (Ell1.matrixEquiv G 𝕜 ι).symm V
  exact (Ell1.matrix_row_sum_le W i.2).trans
    ((Ell1.norm_matrixEquiv_symm_le V).trans_eq (Ell1.norm_mapDomain _ _ _))

theorem continuous_flatten :
    Continuous (flatten H : Matrix S S (Ell1 H (Matrix ι ι 𝕜)) →+* Mat 𝕜 G (S × ι)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun Q => by simpa using norm_flatten Q

theorem norm_one_matrix (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι 𝕜)‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · simp

variable {L : WordLen H} {a M ε : ℝ} {N K : ℕ} (T : TransferData L a M N K ε)
  {A : H → ℝ≥0∞} {p : Mat 𝕜 G ι}

def restrictMat (H : Subgroup G) (p : Mat 𝕜 G ι) (g : H) : Matrix ι ι 𝕜 :=
  Ell1.matrixEquiv G 𝕜 ι p g

def lift (s : I) (p : Mat 𝕜 G ι) : Mat 𝕜 G (T.S × ι) :=
  flatten H ((T.κ s).eval (restrictMat H p))

theorem lift_apply (s : I) (p : Mat 𝕜 G ι) (i j : T.S × ι) (g : H) :
    T.lift s p i j g = (T.κ s).eval (restrictMat H p) i.1 j.1 g i.2 j.2 := by
  rw [lift,flatten_apply]
  exact congrArg (fun V : Matrix ι ι 𝕜 => V i.2 j.2)
    (Ell1.mapDomain_apply H.subtype H.subtype_injective _ g)

theorem lift_out (s : I) (p : Mat 𝕜 G ι) (i j : T.S × ι) {g : G} (hg : g ∉ H) :
    T.lift s p i j g = 0 := by
  rw [lift,flatten_apply,Ell1.ofSubgroup,Ell1.mapDomain_apply_of_notMem _ _ _ (by simpa using hg)]
  rfl

theorem lift_cont (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    ContinuousOn (fun x : I × Mat 𝕜 G ι => T.lift x.1 x.2) {x | Good H A x.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let X := {x : I × Mat 𝕜 G ι // Good H A x.2}
  have hp : ∀ g : H, Continuous fun x : X => restrictMat H x.1.2 g :=
    fun g => (Ell1.continuous_eval g.val).comp
      (Ell1.continuous_matrixEquiv.comp (continuous_snd.comp continuous_subtype_val))
  exact continuous_flatten.comp (T.continuous_eval (norm_one_matrix 𝕜 ι)
    (continuous_fst.comp continuous_subtype_val) hp hA (fun x => x.property.dom))

theorem lift_eq (s : I) {r : Ell1 H (Matrix ι ι 𝕜)}
    (h : Ell1.ofSubgroup _ H r = Ell1.matrixEquiv G 𝕜 ι p) :
    T.lift s p = flatten H ((T.κ s).eval r) := by
  have he : restrictMat H p = r := by
    funext g
    unfold restrictMat
    rw [← h]
    exact Ell1.mapDomain_apply _ _ _ _
  rw [lift,he]

theorem lift_bounds (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (s : I) (hp : Good H A p) : ‖T.lift s p‖ ≤ T.Λ ∧
    ‖T.lift s p * T.lift s p - T.lift s p‖ ≤ (T.Λ ^ K)⁻¹ := by
  obtain ⟨r,hr,hi,hd⟩ := hp.ofSubgroup
  have hm : ∑' g, ‖r g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M :=
    (ENNReal.tsum_le_tsum fun g => mul_le_mul_left (hd g) _).trans hA
  rw [T.lift_eq s hr,← map_mul,← map_sub]
  exact ⟨(norm_flatten _).trans (T.norm_le s _ (norm_one_matrix 𝕜 ι) r hi hm),
    (norm_flatten _).trans (T.almost_idem s _ (norm_one_matrix 𝕜 ι) r hi hm)⟩

theorem lift_start (hp : Good H A p) : T.lift 0 p = slotMat T.pt T.ref p := by
  classical
  obtain ⟨r,hr,_,_⟩ := hp.ofSubgroup
  rw [T.lift_eq 0 hr]
  ext i j g
  rw [flatten_apply,T.eval_start,slotMat]
  split_ifs <;> simp only [hr,map_zero,map_one]
  all_goals first | rfl | exact congrArg (fun M : Mat 𝕜 G ι => M i.2 j.2 g) (map_one (Ell1.matrixEquiv G 𝕜 ι).symm)

theorem lift_prop (p : Mat 𝕜 G ι) (i j : T.S × ι) (g : G) (hne : T.lift 1 p i j g ≠ 0) :
    dist1 (EFin.embed H (T.z i.1)) (g • EFin.embed H (T.z j.1)) ≤ ε := by
  have hg : g ∈ H := by by_contra h; exact hne (T.lift_out 1 p i j h)
  let k : H := ⟨g,hg⟩
  have h : (T.κ 1).eval (restrictMat H p) i.1 j.1 k ≠ 0 := by
    intro he
    apply hne
    exact (T.lift_apply 1 p i j k).trans (congrArg (fun M => M i.2 j.2) he)
  obtain ⟨l,hl,he⟩ := WordKer.exists_word_of_eval_ne_zero h
  change dist1 _ ((k : G) • _) ≤ ε
  rw [← EFin.embed_smul, EFin.embed_dist,← he]
  exact T.prop l _ _ hl

theorem lift_ctrl (s : I) {l : ι → EFin G} (hp : Ctrl l p) :
    Ctrl (fun i => l i.2) (T.lift s p) := by
  intro i j g h
  have hg : g ∈ H := by by_contra hn; exact h (T.lift_out s p i j hn)
  let k : H := ⟨g,hg⟩
  let : MulAction H (EFin G) := MulAction.compHom _ H.subtype
  have hy : ∀ g : H, ∀ i j, restrictMat H p g i j ≠ 0 → l i = g • l j :=
    fun g i j => hp i j g
  exact WordKer.ctrl_eval hy (T.κ s) i.1 j.1 k i.2 j.2
    (fun hn => h ((T.lift_apply s p i j k).trans hn))

end TransferData

namespace WordKer

def leftBlock (𝕜 ι κ : Type) [RCLike 𝕜] [Fintype ι] [Fintype κ] :
    Matrix ι ι 𝕜 →ₙ+* Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 where
  toFun p := Matrix.fromBlocks p 0 0 0
  map_mul' x y := by simp [Matrix.fromBlocks_multiply]
  map_zero' := Matrix.fromBlocks_zero
  map_add' x y := by simp [Matrix.fromBlocks_add]

def rightBlock (𝕜 ι κ : Type) [RCLike 𝕜] [Fintype ι] [Fintype κ] :
    Matrix κ κ 𝕜 →ₙ+* Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 where
  toFun q := Matrix.fromBlocks 0 0 0 q
  map_mul' x y := by simp [Matrix.fromBlocks_multiply]
  map_zero' := Matrix.fromBlocks_zero
  map_add' x y := by simp [Matrix.fromBlocks_add]

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem leftBlock_apply (p : Matrix ι ι 𝕜) : leftBlock 𝕜 ι κ p = Matrix.fromBlocks p 0 0 0 := rfl
omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem rightBlock_apply (q : Matrix κ κ 𝕜) : rightBlock 𝕜 ι κ q = Matrix.fromBlocks 0 0 0 q := rfl

theorem leftBlock_bound (𝕜 ι κ : Type) [RCLike 𝕜] [Fintype ι] [Fintype κ] :
    ∃ C : ℝ, ∀ r, ‖leftBlock 𝕜 ι κ r‖ ≤ C * ‖r‖ := by
  refine ⟨1,fun r => ?_⟩
  rw [one_mul]
  apply Ell1.matrix_norm_le (norm_nonneg _)
  rintro (i|i)
  · simpa [Fintype.sum_sum_type] using Ell1.matrix_row_sum_le r i
  · simp [Fintype.sum_sum_type]

theorem rightBlock_bound (𝕜 ι κ : Type) [RCLike 𝕜] [Fintype ι] [Fintype κ] :
    ∃ C : ℝ, ∀ r, ‖rightBlock 𝕜 ι κ r‖ ≤ C * ‖r‖ := by
  refine ⟨1,fun r => ?_⟩
  rw [one_mul]
  apply Ell1.matrix_norm_le (norm_nonneg _)
  rintro (i|i)
  · simp [Fintype.sum_sum_type]
  · simpa [Fintype.sum_sum_type] using Ell1.matrix_row_sum_le r i

end WordKer

namespace TransferData
variable {L : WordLen H} {a M ε : ℝ} {N K : ℕ} (T : TransferData L a M N K ε)
  {A : H → ℝ≥0∞} {p : Mat 𝕜 G ι} {q : Mat 𝕜 G κ}

open WordKer in
theorem eval_blocks (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (s : I) (hp : Good H A p) (hq : Good H A q) (i j : T.S) (g : H) :
    (T.κ s).eval (restrictMat H (Matrix.fromBlocks p 0 0 q)) i j g =
    Matrix.fromBlocks ((T.κ s).eval (restrictMat H p) i j g) 0 0
      ((T.κ s).eval (restrictMat H q) i j g) := by
  have he : restrictMat H (Matrix.fromBlocks p 0 0 q) =
      fun h => leftBlock 𝕜 ι κ (restrictMat H p h) + rightBlock 𝕜 ι κ (restrictMat H q h) := by
    funext h
    simp [restrictMat,matrixEquiv_blocks,Matrix.fromBlocks_add]
  rw [he,eval_corner (p₁ := restrictMat H p) (p₂ := restrictMat H q) (leftBlock 𝕜 ι κ) (rightBlock 𝕜 ι κ)
    (by intros; simp [Matrix.fromBlocks_multiply]) (by intros; simp [Matrix.fromBlocks_multiply])
    (by simp [Matrix.fromBlocks_add]) (leftBlock_bound _ _ _) (rightBlock_bound _ _ _)
    (row_finite (T.finite s hA) hp.dom) (row_finite (T.finite s hA) hq.dom)]
  simp [Matrix.fromBlocks_add]

theorem lift_blocks (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (s : I) (hp : Good H A p) (hq : Good H A q) :
    T.lift s (Matrix.fromBlocks p 0 0 q) =
    (Matrix.fromBlocks (T.lift s p) 0 0 (T.lift s q)).submatrix
      (Equiv.prodSumDistrib T.S ι κ) (Equiv.prodSumDistrib T.S ι κ) := by
  ext ⟨i,u⟩ ⟨j,v⟩ g
  by_cases hg : g ∈ H
  · let h : H := ⟨g,hg⟩
    have he := T.eval_blocks hA s hp hq i j h
    change T.lift s _ _ _ (h : G) = _
    rw [T.lift_apply]
    simp only [he]
    rcases u with u|u <;> rcases v with v|v
    · exact (T.lift_apply s p (i,u) (j,v) h).symm
    · rfl
    · rfl
    · exact (T.lift_apply s q (i,u) (j,v) h).symm
  · rw [T.lift_out _ _ _ _ hg]
    rcases u with u|u <;> rcases v with v|v
    · exact (T.lift_out s p (i,u) (j,v) hg).symm
    · rfl
    · rfl
    · exact (T.lift_out s q (i,u) (j,v) hg).symm

/-- The matrix transfer associated with a word kernel on a subgroup. -/
def toMatTrans (𝕜 : Type) [RCLike 𝕜] (A : H → ℝ≥0∞)
    (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    MatTrans 𝕜 G N K ε where
  S := T.S
  pt := T.pt
  ref := T.ref
  pt_not_ref := T.pt_not_ref
  z i := EFin.embed H (T.z i)
  card_supp i := (EFin.embed_card H _).trans_le (T.card_supp i)
  Λ := T.Λ
  two_le := T.two_le
  good := Good H A
  lift := T.lift
  cont := T.lift_cont hA
  norm_le s _ hp := (T.lift_bounds hA s hp).1
  almost_idem s _ hp := (T.lift_bounds hA s hp).2
  start hp := T.lift_start hp
  prop _ := T.lift_prop _
  ctrl s _ _ _ := T.lift_ctrl s
  good_blocks h := h.blocks
  blocks s := T.lift_blocks hA s

end TransferData

theorem matrixTransfer_of_transfer (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) : MatrixTransfer 𝕜 G := by
  intro ι _ _ P hP hi D₀
  obtain ⟨D,hD,hr,H,L,a,M,ha,A,hA,hg⟩ := exists_good_approx hP hi D₀
  obtain ⟨N,hN⟩ := hT H L a M ha
  refine ⟨D,hD,hr,N,?_⟩
  intro K ε hε
  obtain ⟨T⟩ := hN K ε hε
  exact ⟨T.toMatTrans 𝕜 A hA,hg⟩

end Bost
