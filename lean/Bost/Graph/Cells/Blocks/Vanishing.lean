module

public import Bost.Graph.Cells.Blocks.Orbit
public import Bost.Graph.Cells.Family
public import Bost.Analytic.NonUnitalKFinitePi

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped Classical Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure

namespace Bost.Graph.Cells.Blocks

section Setoid

variable (G : Type*) [Group G] {X : Type*} [MulAction G X] {ι : Type*} {n : ℕ}
  (z : ι → EFin X) (T : Finset (Fin n))

def orbitSetoid : Setoid ι where
  r i i' := (matchSetOn (G := G) z T i i').Nonempty
  iseqv := ⟨fun i => ⟨1, one_mem_matchSetOn z T i⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, inv_mem_matchSetOn hg⟩,
    fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g * h, fun k hk => by rw [hg k hk, hh k hk, translate_mul]⟩⟩

abbrev Orb : Type _ := Quotient (orbitSetoid G z T)

abbrev Fib (o : Orb G z T) : Type _ := {i : ι // Quotient.mk (orbitSetoid G z T) i = o}

def sigmaEquiv : (Σ o : Orb G z T, Fib G z T o) ≃ ι :=
  Equiv.sigmaFiberEquiv (Quotient.mk (orbitSetoid G z T))

end Setoid

section Split

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (z : ι → EFin X) (T : Finset (Fin n))

open LocallyCompact LocallyCompact.HaarCrossedProduct

local notation "L" => HaarCrossedProduct α μ

abbrev Block (o : Orb G z T) : NonUnitalSubalgebra ℂ (Matrix (Fib G z T o) (Fib G z T o) L) :=
  allowedAlgebra α μ (fun a : Fib G z T o => z a.1) T

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem eq_zero_of_not_related {M : Matrix ι ι L} (hM : M ∈ allowedAlgebra α μ z T) {i i' : ι}
    (h : ¬ (matchSetOn (G := G) z T i i').Nonempty) : M i i' = 0 := by
  have h0 := hM i i'
  rw [Set.not_nonempty_iff_eq_empty.mp h] at h0
  apply HaarCrossedProduct.ext
  filter_upwards [h0, HaarCrossedProduct.coe_zero (α := α) (μ := μ)] with g hg h0g
  exact (hg (Set.notMem_empty g)).trans h0g.symm

def assemble (P : ∀ o, Block α μ z T o) : Matrix ι ι L :=
  (Matrix.blockDiagonal' fun o => ((P o : Block α μ z T o) :
    Matrix (Fib G z T o) (Fib G z T o) L)).submatrix (sigmaEquiv G z T).symm (sigmaEquiv G z T).symm

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem supported_blockDiagonal' (P : ∀ o, Block α μ z T o) (p q : Σ o, Fib G z T o) :
    Supported (matchSetOn z T p.2.1 q.2.1) (Matrix.blockDiagonal' (fun o =>
      ((P o : Block α μ z T o) : Matrix (Fib G z T o) (Fib G z T o) L)) p q) := by
  obtain ⟨o, a⟩ := p
  obtain ⟨o', b⟩ := q
  by_cases h : o = o'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq]
    exact (P o).2 a b
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact supported_zero _

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem assemble_mem (P : ∀ o, Block α μ z T o) :
    assemble α μ z T P ∈ allowedAlgebra α μ z T := fun i i' =>
  supported_blockDiagonal' α μ z T P ((sigmaEquiv G z T).symm i) ((sigmaEquiv G z T).symm i')

def restrictFun (M : allowedAlgebra α μ z T) (o : Orb G z T) : Block α μ z T o :=
  ⟨(M : Matrix ι ι L).submatrix Subtype.val Subtype.val, fun a b => M.2 a.1 b.1⟩

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem assemble_restrictFun (M : allowedAlgebra α μ z T) :
    assemble α μ z T (restrictFun α μ z T M) = M := by
  have key : ∀ p q : Σ o, Fib G z T o, Matrix.blockDiagonal' (fun o =>
      ((restrictFun α μ z T M o : Block α μ z T o) :
        Matrix (Fib G z T o) (Fib G z T o) L)) p q = (M : Matrix ι ι L) p.2.1 q.2.1 := by
    rintro ⟨o, a⟩ ⟨o', b⟩
    by_cases h : o = o'
    · subst h
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      refine (eq_zero_of_not_related α μ z T M.2 fun hne => h ?_).symm
      rw [← a.2, ← b.2]
      exact Quotient.sound hne
  exact Matrix.ext fun i i' => key _ _

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem restrictFun_assemble (P : ∀ o, Block α μ z T o) :
    restrictFun α μ z T ⟨assemble α μ z T P, assemble_mem α μ z T P⟩ = P := by
  funext o
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  have ha : (sigmaEquiv G z T).symm a.1 = ⟨o, a⟩ := (Equiv.symm_apply_eq _).mpr rfl
  have hb : (sigmaEquiv G z T).symm b.1 = ⟨o, b⟩ := (Equiv.symm_apply_eq _).mpr rfl
  change Matrix.blockDiagonal' (fun o => ((P o : Block α μ z T o) :
    Matrix (Fib G z T o) (Fib G z T o) L))
    ((sigmaEquiv G z T).symm a.1) ((sigmaEquiv G z T).symm b.1) =
      ((P o : Block α μ z T o) : Matrix (Fib G z T o) (Fib G z T o) L) a b
  rw [ha, hb, Matrix.blockDiagonal'_apply_eq]

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem assemble_mul (P Q : ∀ o, Block α μ z T o) :
    assemble α μ z T (P * Q) = assemble α μ z T P * assemble α μ z T Q := by
  change (Matrix.blockDiagonal' fun o => ((P o : Block α μ z T o) :
    Matrix (Fib G z T o) (Fib G z T o) L) * ((Q o : Block α μ z T o) :
    Matrix (Fib G z T o) (Fib G z T o) L)).submatrix _ _ = _
  rw [Matrix.blockDiagonal'_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ (sigmaEquiv G z T).symm _).symm

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem assemble_add (P Q : ∀ o, Block α μ z T o) :
    assemble α μ z T (P + Q) = assemble α μ z T P + assemble α μ z T Q := by
  change (Matrix.blockDiagonal' ((fun o => ((P o : Block α μ z T o) :
    Matrix (Fib G z T o) (Fib G z T o) L)) + (fun o => ((Q o : Block α μ z T o) :
    Matrix (Fib G z T o) (Fib G z T o) L)))).submatrix _ _ = _
  rw [Matrix.blockDiagonal'_add]
  rfl

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem assemble_smul (c : ℂ) (P : ∀ o, Block α μ z T o) :
    assemble α μ z T (c • P) = c • assemble α μ z T P := by
  change (Matrix.blockDiagonal' (c • (fun o => ((P o : Block α μ z T o) :
    Matrix (Fib G z T o) (Fib G z T o) L)))).submatrix _ _ = _
  rw [Matrix.blockDiagonal'_smul]
  rfl

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem assemble_zero : assemble α μ z T (0 : ∀ o, Block α μ z T o) = 0 := by
  have h := assemble_add α μ z T 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

def assembleHom : (∀ o, Block α μ z T o) →ₙₐ[ℂ] allowedAlgebra α μ z T where
  toFun P := ⟨assemble α μ z T P, assemble_mem α μ z T P⟩
  map_smul' c P := Subtype.ext (assemble_smul α μ z T c P)
  map_zero' := Subtype.ext (assemble_zero α μ z T)
  map_add' P Q := Subtype.ext (assemble_add α μ z T P Q)
  map_mul' P Q := Subtype.ext (assemble_mul α μ z T P Q)

def restrictHom : allowedAlgebra α μ z T →ₙₐ[ℂ] (∀ o, Block α μ z T o) where
  toFun := restrictFun α μ z T
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' M N := by
    have h : M * N = ⟨assemble α μ z T (restrictFun α μ z T M * restrictFun α μ z T N),
        assemble_mem α μ z T _⟩ := by
      apply Subtype.ext
      change (M : Matrix ι ι L) * (N : Matrix ι ι L) =
        assemble α μ z T (restrictFun α μ z T M * restrictFun α μ z T N)
      rw [assemble_mul, assemble_restrictFun, assemble_restrictFun]
    rw [h, restrictFun_assemble]

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem continuous_restrictHom : Continuous (restrictHom α μ z T) :=
  continuous_pi fun o => (continuous_subtype_val.matrix_submatrix Subtype.val Subtype.val).subtype_mk
    fun M => (restrictFun α μ z T M o).2

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem continuous_assembleHom : Continuous (assembleHom α μ z T) :=
  ((Continuous.matrix_blockDiagonal' (continuous_pi fun o =>
    continuous_subtype_val.comp (continuous_apply o))).matrix_submatrix _ _).subtype_mk
    (assemble_mem α μ z T)

theorem subsingleton_of_blocks (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) (j : ℤ)
    (h : ∀ o, Subsingleton (Analytic.NonUnitalK ℂ («I» := Block α μ z T o) j)) :
    Subsingleton (Analytic.NonUnitalK ℂ («I» := allowedAlgebra α μ z T) j) := by
  have hc : ∀ o, CompleteSpace (Block α μ z T o) := fun o =>
    (isClosed_allowedAlgebra α μ hX (fun a : Fib G z T o => z a.1) T).completeSpace_coe
  have hb := @Analytic.nonUnitalKPiCoordinates_bijective ℂ
    (by infer_instance) (by infer_instance) (by infer_instance)
    j (Orb G z T) (by infer_instance) (fun o => Block α μ z T o)
    (by infer_instance) (by infer_instance) hc (by infer_instance) (by infer_instance)
  have hPi : Subsingleton (∀ o, Analytic.NonUnitalK ℂ («I» := Block α μ z T o) j) :=
    ⟨fun x y => funext fun o => @Subsingleton.elim _ (h o) (x o) (y o)⟩
  have hi := hb.1
  have hInv := @Function.Injective.subsingleton
    (Analytic.NonUnitalK ℂ («I» := ∀ o, Block α μ z T o) j)
    (∀ o, Analytic.NonUnitalK ℂ («I» := Block α μ z T o) j)
  let hMap := ⇑(Analytic.nonUnitalKPiCoordinates (𝕜 := ℂ) j (fun o => Block α μ z T o))
  have hP : Subsingleton (Analytic.NonUnitalK ℂ («I» := ∀ o, Block α μ z T o) j) := by
    exact @hInv hMap hi hPi
  have hR := @subsingleton_of_retract (allowedAlgebra α μ z T) (∀ o, Block α μ z T o)
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    (restrictHom α μ z T) (assembleHom α μ z T)
    (continuous_restrictHom α μ z T) (continuous_assembleHom α μ z T)
    (fun M => Subtype.ext (assemble_restrictFun α μ z T M)) j
  exact @hR hP

end Split

end Bost.Graph.Cells.Blocks
