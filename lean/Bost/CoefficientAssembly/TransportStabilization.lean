module

public import Bost.CoefficientAssembly.TransportIdempotents
public import Bost.Proper.Homotopy

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology
open CategoryTheory CategoryTheory.Idempotents Bost.CoefficientAssembly Matrix

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {X : Type*} [MulAction G X] [TopologicalSpace X] {α : IsometricAction 𝕜 G A}

def transportUnit {n : ℕ} (y : Fin n → X) : TransportIdempotents α X :=
  transportIdempotentEquiv.symm ⟨n, ⟨(y, ⟨1, mul_one _⟩),
    (mem_crossedEndomorphisms _ _).2 (MatchesPositions.one y)⟩⟩

def transportComplement (p : TransportIdempotents α X) : TransportIdempotents α X :=
  let x := p.of.X.position
  let m := p.of.p.val
  transportIdempotentEquiv.symm ⟨p.of.X.size, ⟨(x, ⟨1 - m, by
    have he : m * m = m := congrArg Subtype.val p.of.idem
    rw [sub_mul, mul_sub, mul_sub, he, one_mul, mul_one, one_mul, sub_self, sub_zero]⟩),
    (mem_crossedEndomorphisms _ _).2 (by
      change MatchesPositions x x (1 - m)
      rw [sub_eq_add_neg]
      exact MatchesPositions.add (MatchesPositions.one x) (MatchesPositions.neg p.of.p.property))⟩⟩

def transportSum (p q : TransportIdempotents α X) : TransportIdempotents α X := by
  let e : Fin p.of.X.size ⊕ Fin q.of.X.size ≃ Fin (p.of.X.size + q.of.X.size) := finSumFinEquiv
  let z := Sum.elim p.of.X.position q.of.X.position
  let M := fromBlocks p.of.p.val 0 0 q.of.p.val
  refine transportIdempotentEquiv.symm ⟨_, ⟨(z ∘ e.symm, ⟨M.submatrix e.symm e.symm, ?_⟩), ?_⟩⟩
  · have hP : p.of.p.val * p.of.p.val = p.of.p.val := congrArg Subtype.val p.of.idem
    have hQ : q.of.p.val * q.of.p.val = q.of.p.val := congrArg Subtype.val q.of.idem
    rw [submatrix_mul_equiv]
    simp [M, Matrix.fromBlocks_multiply, hP, hQ]
  · apply (mem_crossedEndomorphisms _ _).2
    intro i j g h
    change M (e.symm i) (e.symm j) g ≠ 0 at h
    change z (e.symm i) = g • z (e.symm j)
    generalize e.symm i = k at h ⊢
    generalize e.symm j = l at h ⊢
    rcases k with (i | i) <;> rcases l with (j | j)
    · exact p.of.p.property i j g h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact q.of.p.property i j g h

def complementColumn {n : ℕ} (p : Matrix (Fin n) (Fin n) (CrossedProduct α)) :
    Matrix (Fin (n+n)) (Fin n) (CrossedProduct α) :=
  fun i j => Sum.elim (fun i => p i j) (fun i => (1-p) i j) (finSumFinEquiv.symm i)

def complementRow {n : ℕ} (p : Matrix (Fin n) (Fin n) (CrossedProduct α)) :
    Matrix (Fin n) (Fin (n+n)) (CrossedProduct α) :=
  fun i j => Sum.elim (fun j => p i j) (fun j => (1-p) i j) (finSumFinEquiv.symm j)

theorem complementRow_column {n : ℕ} (p : Matrix (Fin n) (Fin n) (CrossedProduct α)) (h : p * p = p) :
    complementRow p * complementColumn p = 1 := by
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  have hq : (1-p) * (1-p) = 1-p := by noncomm_ring [h]
  simp only [complementRow, complementColumn, e, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← Matrix.mul_apply, ← Matrix.mul_apply, h, hq]
  simp [Matrix.sub_apply]

theorem complementColumn_row {n : ℕ} (p : Matrix (Fin n) (Fin n) (CrossedProduct α)) (h : p * p = p) :
    complementColumn p * complementRow p =
      (fromBlocks p 0 0 (1-p)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  have hq : (1-p) * (1-p) = 1-p := by noncomm_ring [h]
  have hpq : p * (1-p) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  have hqp : (1-p) * p = 0 := by rw [sub_mul, one_mul, h, sub_self]
  apply Matrix.ext
  intro i j
  change (∑ k, Sum.elim (fun i => p i k) (fun i => (1-p) i k) (e.symm i) *
    Sum.elim (fun j => p k j) (fun j => (1-p) k j) (e.symm j)) =
      fromBlocks p 0 0 (1-p) (e.symm i) (e.symm j)
  rcases e.symm i with (i | i) <;> rcases e.symm j with (j | j)
  · exact congrFun (congrFun h i) j
  · exact congrFun (congrFun hpq i) j
  · exact congrFun (congrFun hqp i) j
  · exact congrFun (congrFun hq i) j

def transportComplementIso (p : TransportIdempotents α X) :
    transportSum p (transportComplement p) ⟶ transportUnit p.of.X.position := by
  let m := p.of.p.val
  let e : Fin p.of.X.size ⊕ Fin p.of.X.size ≃ Fin (p.of.X.size + p.of.X.size) := finSumFinEquiv
  let M := (fromBlocks m 0 0 (1-m)).submatrix e.symm e.symm
  have hm : m * m = m := congrArg Subtype.val p.of.idem
  have hq : MatchesPositions p.of.X.position p.of.X.position (1 - m) := by
    rw [sub_eq_add_neg]
    exact MatchesPositions.add (MatchesPositions.one _) (MatchesPositions.neg p.of.p.property)
  refine transportIsoEquiv.symm ⟨(complementRow m, complementColumn m), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j g h
    change (Sum.elim (fun j => m i j) (fun j => (1-m) i j) (e.symm j)) g ≠ 0 at h
    change p.of.X.position i = g • Sum.elim p.of.X.position p.of.X.position (e.symm j)
    generalize e.symm j = l at h ⊢
    rcases l with j | j
    · exact p.of.p.property i j g h
    · exact hq i j g h
  · intro i j g h
    change (Sum.elim (fun i => m i j) (fun i => (1-m) i j) (e.symm i)) g ≠ 0 at h
    change Sum.elim p.of.X.position p.of.X.position (e.symm i) = g • p.of.X.position j
    generalize e.symm i = l at h ⊢
    rcases l with i | i
    · exact p.of.p.property i j g h
    · exact hq i j g h
  · change (1 : Matrix (Fin p.of.X.size) (Fin p.of.X.size) (CrossedProduct α)) *
      (complementRow m * M) = complementRow m
    calc
      _ = complementRow m * (complementColumn m * complementRow m) := by
        exact (Matrix.one_mul _).trans (congrArg (complementRow m * ·) (complementColumn_row m hm).symm)
      _ = (complementRow m * complementColumn m) * complementRow m := (Matrix.mul_assoc _ _ _).symm
      _ = complementRow m := (congrArg (· * complementRow m) (complementRow_column m hm)).trans (Matrix.one_mul _)
  · change M * (complementColumn m *
      (1 : Matrix (Fin p.of.X.size) (Fin p.of.X.size) (CrossedProduct α))) = complementColumn m
    calc
      _ = (complementColumn m * complementRow m) * complementColumn m := by
        exact (congrArg (M * ·) (Matrix.mul_one _)).trans
          (congrArg (· * complementColumn m) (complementColumn_row m hm).symm)
      _ = complementColumn m * (complementRow m * complementColumn m) := Matrix.mul_assoc _ _ _
      _ = complementColumn m := (congrArg (complementColumn m * ·) (complementRow_column m hm)).trans
        (Matrix.mul_one _)
  · exact complementColumn_row m hm
  · exact complementRow_column m hm

def unitPositionPath (b : Proper.Simplex G) {n : ℕ} (y : Fin n → Proper.Simplex G) :
    ContinuousMap I (CrossedPositioned α (Proper.Simplex G) (Fin n)) :=
  ⟨fun t => ⟨(fun i => Proper.straight t b (y i), ⟨1, mul_one _⟩),
      (mem_crossedEndomorphisms _ _).2 (MatchesPositions.one _)⟩,
    ((continuous_pi fun i => (Proper.cont_straight b).comp
      (continuous_id.prodMk continuous_const)).prodMk continuous_const).subtype_mk _⟩

theorem unitPositionPath_zero (b : Proper.Simplex G) {n : ℕ} (y : Fin n → Proper.Simplex G) :
    unitPositionPath (α := α) b y 0 = (transportIdempotentEquiv (transportUnit (α := α) y)).2 :=
  Subtype.ext (Prod.ext (funext fun i => Proper.val_injective (EFin.mix_zero _ _)) rfl)

theorem unitPositionPath_one (b : Proper.Simplex G) {n : ℕ} (y : Fin n → Proper.Simplex G) :
    unitPositionPath (α := α) b y 1 = (transportIdempotentEquiv (transportUnit (α := α) (fun _ : Fin n => b))).2 :=
  Subtype.ext (Prod.ext (funext fun i => Proper.val_injective (EFin.mix_one _ _)) rfl)

end Bost.CrossedProduct
