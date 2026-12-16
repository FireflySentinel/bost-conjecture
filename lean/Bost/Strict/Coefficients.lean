import Bost.Strict.Extend
open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

omit [TopologicalSpace X] in
theorem spin_entry {y z : Idems 𝕜 G X ι} (v : Euclid (B 𝕜)) (i j : Slots (Next 𝕜 ι))
    (h : y.val.2 (rootIdx i) (rootIdx j) = z.val.2 (rootIdx i) (rootIdx j)) :
    tensor y v i j = tensor z v i j := by
  let Q := bottMat (base ι (Ell1 G 𝕜)) (coord 𝕜 v)
  have hQ : Diag Prod.fst Q := by
    intro x y he
    simp only [Q,bottMat,Matrix.sub_apply,base_off he,one_apply_ne he,sub_zero,smul_zero,add_zero]
  have hi := (Diag.one _).sub hQ
  have hp : ∀ x y' : Next 𝕜 ι, x.1 = rootIdx i → y'.1 = rootIdx j →
      bottMat y.val.2 (coord 𝕜 v) x y' = bottMat z.val.2 (coord 𝕜 v) x y' := by
    intro x y' hx hy
    simp only [bottMat,Matrix.sub_apply,hx,hy,h]
  unfold tensor
  rw [conjugate_formula _ _ (bottMat_idem base_mul _),conjugate_formula _ _ (bottMat_idem base_mul _)]
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg (· + (1-Q) i j) (hQ.sandwich hQ hp)
  · exact hQ.sandwich hi hp
  · exact hi.sandwich hQ hp
  · exact hi.sandwich hi hp


omit [TopologicalSpace X] in
theorem spin_inactive (p : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) (i j : Slots (Next 𝕜 ι))
    (h : p.val.2 (rootIdx i) (rootIdx j) = base ι _ (rootIdx i) (rootIdx j)) :
    tensor p v i j = base (Next 𝕜 ι) _ i j := by
  let q : Idems 𝕜 G X ι := ⟨(p.val.1,base ι _),base_mul,ctrl_base _⟩
  exact (spin_entry (z := q) v i j h).trans
    (congrArg (fun a => a i j) (conjugate_self (bottMat_idem base_mul (coord 𝕜 v))))

theorem spin_respects (v : Euclid (B 𝕜)) {p q : Idems 𝕜 G X ι} (h : Equal p q) :
    Equal (spin v p) (spin v q) := by
  refine ⟨Matrix.ext fun i j => spin_entry v i j (by rw [h.1]),?_⟩
  rintro i ⟨j,hj⟩
  refine h.2 (rootIdx i) ⟨rootIdx j,?_⟩
  rcases hj with e|e
  · exact Or.inl fun he => e (spin_inactive p v i j he)
  · exact Or.inr fun he => e (spin_inactive p v j i he)

omit [TopologicalSpace X] [BottData 𝕜] in
theorem used_block {p : Idems 𝕜 G X ι} {q : Idems 𝕜 G X κ} {i : Slots (ι ⊕ κ)}
    (h : Used (block p q).val.2 i) :
    Sum.elim (Used p.val.2) (Used q.val.2) (interleave ι κ i) := by
  obtain ⟨j,hj⟩ := h
  have he (i j : Slots (ι ⊕ κ)) :
      base (ι ⊕ κ) (Ell1 G 𝕜) i j =
      fromBlocks (base ι _) 0 0 (base κ _) (interleave ι κ i) (interleave ι κ j) :=
    congrArg (fun y => y i j) (base_sum (ι := ι) (κ := κ) (Ell1 G 𝕜)).symm
  rw [he,he] at hj
  change fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ i) (interleave ι κ j) ≠ _ ∨
    fromBlocks p.val.2 0 0 q.val.2 (interleave ι κ j) (interleave ι κ i) ≠ _ at hj
  cases hi : interleave ι κ i <;> cases hk : interleave ι κ j <;> rw [hi,hk] at hj
  · exact ⟨_,hj⟩
  · simp at hj
  · simp at hj
  · exact ⟨_,hj⟩


omit [TopologicalSpace X] [BottData 𝕜] in
theorem block_respects {p p' : Idems 𝕜 G X ι} {q q' : Idems 𝕜 G X κ}
    (h : Equal p p') (k : Equal q q') : Equal (block p q) (block p' q') := by
  constructor
  · exact congrArg₂ (fun a b => (fromBlocks a 0 0 b).submatrix (interleave ι κ) (interleave ι κ))
      h.1 k.1
  intro i hi
  have hu := used_block hi
  change Sum.elim p.val.1 q.val.1 (interleave ι κ i) =
    Sum.elim p'.val.1 q'.val.1 (interleave ι κ i)
  cases e : interleave ι κ i <;> rw [e] at hu
  · exact h.2 _ hu
  · exact k.2 _ hu

/-- The product of a reduced idempotent with the Bott class at the point `v`. -/
def spinR (v : Euclid (B 𝕜)) : Reduced 𝕜 G X ι → Reduced 𝕜 G X (Next 𝕜 ι) :=
  Quotient.map (spin v) fun _ _ => spin_respects v

/-- The block sum of a reduced idempotent with the reference idempotent of index set `κ`. -/
def extendRR (κ : Type) [Fintype κ] [DecidableEq κ] (x : X) :
    Reduced 𝕜 G X ι → Reduced 𝕜 G X (ι ⊕ κ) :=
  Quotient.map (fun p => block p (idle 𝕜 G κ x)) fun _ _ h =>
    block_respects h ⟨rfl,fun _ _ => rfl⟩

def extendLR (κ : Type) [Fintype κ] [DecidableEq κ] (x : X) :
    Reduced 𝕜 G X ι → Reduced 𝕜 G X (κ ⊕ ι) :=
  Quotient.map (fun p => block (idle 𝕜 G κ x) p) fun _ _ h =>
    block_respects ⟨rfl,fun _ _ => rfl⟩ h

def Rename.actR (r : Rename 𝕜 G ι κ) : Reduced 𝕜 G X κ → Reduced 𝕜 G X ι :=
  Quotient.map r.apply fun _ _ => r.respects

end Bost.Strict
