module

public import Bost.Graded.Localization.Finalize
public import Bost.CrossedProduct.Diagonal

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator unitInterval
namespace Bost.GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G R₀ ι κ : Type*} [Group G]
    [NormedRing R₀] [NormedAlgebra 𝕜 R₀] [CompleteSpace R₀] [NormOneClass R₀]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (D : Subalgebra 𝕜 (Ell1 G R₀))

omit [BottData 𝕜] [NormOneClass R₀] in
theorem skron_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix) (e : Matrix κ κ 𝕜) :
    skron p e ∈ D.matrix :=
  fun i j => D.toSubmodule.smul_mem _ (hp i.1 j.1)

omit [BottData 𝕜] [NormOneClass R₀] in
theorem dmul_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix) (χ : ι → ℝ) :
    dmul (𝕜 := 𝕜) χ p ∈ D.matrix :=
  fun i j => D.toSubmodule.smul_mem _ (hp i j)

omit [NormOneClass R₀] in
omit [BottData 𝕜] in
theorem clB_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix)
    {c : ℕ} (y y' : Matrix (Fin c) (Fin c) 𝕜) :
    clB p y y' ∈ D.matrix := by
  have h (l : List (Matrix (Fin 2 × Fin c) (Fin 2 × Fin c) 𝕜 ×
      Matrix (Fin 2 × Fin c) (Fin 2 × Fin c) 𝕜)) : prodF p l ∈ D.matrix := by
    induction l with
    | nil => exact D.matrix.one_mem
    | cons s l ih =>
      rw [prodF_cons]
      exact D.matrix.mul_mem
        (D.matrix.add_mem (skron_mem D D.matrix.one_mem s.1) (skron_mem D hp s.2)) ih
  exact h (clList y y')

theorem exactStep_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix)
    (m n : ℕ) (L : ℝ) (z : ι → EFin G) (r : BR 𝕜) :
    exactStep m n L z p r ∈ D.matrix :=
  clB_mem D (dmul_mem D hp _) _ _

theorem approxStep_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix)
    (m n : ℕ) (L : ℝ) (z : ι → EFin G) (r : BR 𝕜) :
    approxStep m n L z p r ∈ D.matrix := by
  let S : Subalgebra 𝕜 (Matrix (ι × BI 𝕜) (ι × BI 𝕜) (Ell1 G R₀)) := D.matrix
  let P := exactStep m n L z p r
  have hP : P ∈ S := exactStep_mem D hp m n L z r
  have hr : refMat ι G 𝕜 R₀ (BottData.c 𝕜) ∈ S := skron_mem D D.matrix.one_mem _
  change P - dmul (𝕜 := 𝕜) _ (P - refMat ι G 𝕜 R₀ (BottData.c 𝕜)) ∈ S
  exact S.sub_mem hP (dmul_mem D (S.sub_mem hP hr) _)

theorem exactIter_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix)
    (m : ℕ) (L : ℝ) (z : ι → EFin G) (n : ℕ) (r : Fin n → BR 𝕜) :
    exactIter m L z p n r ∈ D.matrix := by
  induction n with
  | zero => exact hp
  | succ n ih => exact exactStep_mem D (ih _) _ _ _ _ _

theorem approxIter_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix)
    (m : ℕ) (z : ι → EFin G) (n : ℕ) (r : Fin n → BR 𝕜) :
    approxIter m z p n r ∈ D.matrix := by
  induction n with
  | zero => exact hp
  | succ n ih => exact approxStep_mem D (ih _) _ _ _ _ _

omit [BottData 𝕜] [NormOneClass R₀] in
theorem isClosed_matrix (hD : IsClosed (D : Set (Ell1 G R₀))) :
    IsClosed ((D.matrix (n := ι)).carrier) := by
  change IsClosed {p : Matrix ι ι (Ell1 G R₀) | ∀ i j, p i j ∈ D}
  rw [show {p : Matrix ι ι (Ell1 G R₀) | ∀ i j, p i j ∈ D} =
      ⋂ (i : ι) (j : ι), (fun p : Matrix ι ι (Ell1 G R₀) => p i j) ⁻¹' (D : Set _) by
    ext p
    simp]
  exact isClosed_iInter fun i => isClosed_iInter fun j => hD.preimage (continuous_id.matrix_elem i j)

omit [BottData 𝕜] [NormOneClass R₀] in
theorem idemFix_mem (hD : IsClosed (D : Set (Ell1 G R₀))) {p : Matrix ι ι (Ell1 G R₀)}
    (hp : p ∈ D.matrix) : idemFix p ∈ D.matrix := by
  let S : Subalgebra 𝕜 (Matrix ι ι (Ell1 G R₀)) := D.matrix
  have hy : p - p * p ∈ S := S.sub_mem hp (S.mul_mem hp hp)
  have ht : hT (p - p * p) ∈ S := by
    unfold hT
    let f (n : ℕ) := tc n • (p - p * p) ^ n
    change (∑' n, f n) ∈ S
    by_cases hs : Summable f
    · refine (isClosed_matrix D hD).mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s =>
        S.sum_mem fun n _ => S.nsmul_mem (S.pow_mem hy n) (tc n))
    · exact (tsum_eq_zero_of_not_summable hs).symm ▸ S.zero_mem
  exact S.add_mem hp (S.mul_mem (S.sub_mem (S.add_mem hp hp) S.one_mem) ht)

theorem projection_mem (hD : IsClosed (D : Set (Ell1 G R₀)))
    {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix)
    (m : ℕ) (z : ι → EFin G) (r : Fin (m + 1) → BR 𝕜) :
    projection m z p r ∈ D.matrix :=
  idemFix_mem D hD (approxIter_mem D hp m z _ r)

theorem moveWindows_mem {p : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix)
    (m : ℕ) (z : ι → EFin G) (s : I) (r : Fin (m + 1) → BR 𝕜) :
    moveWindows m z p s r ∈ D.matrix :=
  exactIter_mem D hp _ _ _ _ _

theorem correctionPath_mem (hD : IsClosed (D : Set (Ell1 G R₀)))
    {p q : Matrix ι ι (Ell1 G R₀)} (hp : p ∈ D.matrix) (hq : q ∈ D.matrix)
    (m : ℕ) (z : ι → EFin G) (s : I) (r : Fin (m + 1) → BR 𝕜) :
    correctionPath m z q p s r ∈ D.matrix := by
  let S : Subalgebra 𝕜 (Matrix (Index 𝕜 ι (m + 1)) (Index 𝕜 ι (m + 1)) (Ell1 G R₀)) := D.matrix
  have hq' : exactIter m (Loc.shift m) z q (m + 1) r ∈ S :=
    exactIter_mem D hq m (Loc.shift m) z _ r
  have hp' : approxIter m z p (m + 1) r ∈ S := approxIter_mem D hp m z _ r
  have hs : ((s : ℝ) : 𝕜) • (approxIter m z p (m + 1) r -
      exactIter m (Loc.shift m) z q (m + 1) r) ∈ S :=
    S.toSubmodule.smul_mem _ (S.sub_mem hp' hq')
  exact idemFix_mem D hD (S.add_mem hq' hs)

end Bost.GradedLoc
