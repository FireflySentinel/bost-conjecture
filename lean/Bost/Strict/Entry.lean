module

public import Bost.Strict.Cover

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
abbrev Slots (ι : Type) := ι ⊕ ι
abbrev Y (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  Idems 𝕜 G (EFin G) ι

def Diag {ι κ : Type} (π : ι → κ) (A : Mat 𝕜 G ι) :=
  ∀ i j, π i ≠ π j → A i j = 0

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem Diag.sub {π : ι → κ} {A D : Mat 𝕜 G ι} (ha : Diag π A) (hd : Diag π D) :
    Diag π (A-D) := fun i j h => by rw [Matrix.sub_apply,ha i j h,hd i j h,sub_zero]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem Diag.one (π : ι → κ) : Diag π (1 : Mat 𝕜 G ι) :=
  fun _ _ h => Matrix.one_apply_ne (fun e => h (congrArg π e))

omit [Fintype κ] [DecidableEq ι] in
theorem Diag.sandwich {π : ι → κ} {A D : Mat 𝕜 G ι} (ha : Diag π A) (hd : Diag π D)
    {p q : Mat 𝕜 G ι} {i j : ι} (h : ∀ x y, π x = π i → π y = π j → p x y = q x y) :
    (A*p*D) i j = (A*q*D) i j := by
  rw [mul_apply,mul_apply]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : π y = π j
  · congr 1
    rw [mul_apply,mul_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : π x = π i
    · rw [h _ _ hx hy]
    · rw [ha i x (Ne.symm hx),zero_mul,zero_mul]
  · rw [hd y j hy,mul_zero,mul_zero]

omit [Fintype ι] in
theorem base_off {i j : Slots ι} (h : i ≠ j) : base ι (Ell1 G 𝕜) i j = 0 := by
  rcases i with i|i <;> rcases j with j|j
  · exact Matrix.one_apply_ne (fun he => h (congrArg Sum.inl he))
  all_goals rfl

variable [BottData 𝕜]

theorem tensor_entry {y z : Y 𝕜 G ι} (v : Euclid (B 𝕜)) (i j : Slots (Next 𝕜 ι))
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

theorem tensor_inactive (y : Y 𝕜 G ι) (v : Euclid (B 𝕜)) (i j : Slots (Next 𝕜 ι))
    (h : y.val.2 (rootIdx i) (rootIdx j) = base ι _ (rootIdx i) (rootIdx j)) :
    tensor y v i j = base (Next 𝕜 ι) _ i j := by
  refine (tensor_entry (z := origin _ _ _ _) v i j h).trans ?_
  exact congrArg (fun a => a.val.2 i j) (structure_origin (G := G) (X := EFin G) (ι := ι) v)

end Bost.Strict
