module

public import Bost.Analytic.Comparison
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public section

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Analytic

section Cells

variable {Cell : ℕ → Type*} {OrbitK : ∀ n, Cell n → Type*}
    [∀ n i, AddCommGroup (OrbitK n i)]
    {Stage : ℕ → Type*} [∀ n, AddCommGroup (Stage n)]
    (transition : ∀ a b : ℕ, a ≤ b → Stage a →+ Stage b)
    (relative : ∀ n, Stage (n + 1) →+ ⨁ i : Cell n, OrbitK n i)
    (hExact : ∀ n, Function.Exact (transition n (n + 1) (Nat.le_succ n)) (relative n))
    (hEmpty : Subsingleton (Stage 0))
    (hOrbit : ∀ n i, Subsingleton (OrbitK n i))

include hExact hEmpty hOrbit in
theorem efinSkeleton_subsingleton (n : ℕ) : Subsingleton (Stage n) := by
  induction n with
  | zero => exact hEmpty
  | succ n hn =>
    let (i : Cell n) : Subsingleton (OrbitK n i) := hOrbit n i
    have hzero (x : Stage (n + 1)) : x = 0 := by
      obtain ⟨y, rfl⟩ := (hExact n x).mp (Subsingleton.elim (relative n x) 0)
      rw [show y = 0 from @Subsingleton.elim _ hn _ _, map_zero]
    exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

include hExact hEmpty hOrbit in
theorem efinCellular_subsingleton :
    Subsingleton (AddCommGroup.DirectLimit Stage transition) := by
  have hz (x : AddCommGroup.DirectLimit Stage transition) : x = 0 := by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih n x =>
      have h := efinSkeleton_subsingleton transition relative hExact hEmpty hOrbit n
      rw [show x = 0 from @Subsingleton.elim _ h _ _, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Cells

section Assembly

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (F : C ⥤ AddCommGrpCat) [F.IsHomological] [F.ShiftSequence ℤ]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [F.IsHomological] in
omit [Preadditive C] in
theorem isZero_of_orbital_surjectivity {B : C} {n : ℤ} {H : Type*}
    (assembly : H → (F.shift n).obj B) (hs : Function.Surjective assembly)
    (hz : Subsingleton H) : IsZero ((F.shift n).obj B) := by
  let := hz
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr hs.subsingleton

variable (triangle : Triangle C) (hTriangle : triangle ∈ distTriang C)
    {OrbitSource : ℤ → Type*}
    (orbitalAssembly : ∀ n, OrbitSource n → (F.shift n).obj triangle.obj₃)
    (hSurjective : ∀ n, Function.Surjective (orbitalAssembly n))
    (hZero : ∀ n, Subsingleton (OrbitSource n))

include hTriangle hSurjective hZero in
theorem localization_isIso_of_orbital_vanishing (n : ℤ) :
    IsIso ((F.shift n).map triangle.mor₁) :=
  isIso_shiftMap_of_vanishing F triangle hTriangle
    (fun m => isZero_of_orbital_surjectivity F (orbitalAssembly m) (hSurjective m) (hZero m)) n

include hTriangle hSurjective hZero in
theorem analyticAssembly_isIso_of_orbital_vanishing (n : ℤ)
    {T R : C ⥤ AddCommGrpCat} (mu : T ⟶ F.shift n) (muReduced : T ⟶ R)
    (i : F.shift n ⟶ R) (compat : mu ≫ i = muReduced)
    [IsIso (T.map triangle.mor₁)] [IsIso (i.app triangle.obj₁)]
    [IsIso (muReduced.app triangle.obj₁)] :
    IsIso (mu.app triangle.obj₂) := by
  let := localization_isIso_of_orbital_vanishing F triangle hTriangle
    orbitalAssembly hSurjective hZero n
  exact assembly_isIso mu muReduced i compat triangle.mor₁

end Assembly

end Bost.Analytic
