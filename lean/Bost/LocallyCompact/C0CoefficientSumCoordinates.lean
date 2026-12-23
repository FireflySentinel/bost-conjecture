module

public import Bost.LocallyCompact.C0CoefficientSumAction

@[expose] public section

noncomputable section
open scoped Classical ENNReal

namespace Bost.LocallyCompact

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type*} {A : ι → Type*}
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]

local notation "C" => c0CoefficientSum (𝕜 := 𝕜) (A := A)

def c0CoefficientEval (i : ι) : C →ₙₐ[𝕜] A i where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem continuous_c0CoefficientEval (i : ι) : Continuous (c0CoefficientEval (𝕜 := 𝕜) (A := A) i) :=
  (lp.evalCLM 𝕜 A ∞ i).continuous.comp continuous_subtype_val

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem norm_c0CoefficientEval_le (i : ι) (x : C) : ‖c0CoefficientEval i x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x.val i

def c0CoefficientInsert (i : ι) : A i →ₙₐ[𝕜] C where
  toFun := c0CoefficientSingle i
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (lp.ext (funext fun j => by
    change lp.single ∞ i (x + y) j = lp.single ∞ i x j + lp.single ∞ i y j
    by_cases h : j = i
    · subst j
      simp
    · simp only [lp.single_apply_ne _ _ _ h, add_zero]))
  map_mul' x y := Subtype.ext (lp.ext (funext fun j => by
    change lp.single ∞ i (x * y) j = lp.single ∞ i x j * lp.single ∞ i y j
    by_cases h : j = i
    · subst j
      simp
    · simp only [lp.single_apply_ne _ _ _ h, zero_mul]))
  map_smul' a x := Subtype.ext (lp.ext (funext fun j => by
    change lp.single ∞ i (a • x) j = a • lp.single ∞ i x j
    by_cases h : j = i
    · subst j
      simp
    · simp only [lp.single_apply_ne _ _ _ h, smul_zero]))

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem continuous_c0CoefficientInsert (i : ι) : Continuous (c0CoefficientInsert (𝕜 := 𝕜) (A := A) i) :=
  continuous_c0CoefficientSingle i

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem norm_c0CoefficientInsert (i : ι) (x : A i) : ‖c0CoefficientInsert (𝕜 := 𝕜) i x‖ = ‖x‖ :=
  lp.norm_single (by simp) i x

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
@[simp] theorem c0CoefficientEval_insert (i : ι) (x : A i) :
    c0CoefficientEval i (c0CoefficientInsert (𝕜 := 𝕜) i x) = x := lp.single_apply_self ∞ _ _

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientEval_insert_of_ne {i j : ι} (h : j ≠ i) (x : A i) :
    c0CoefficientEval j (c0CoefficientInsert (𝕜 := 𝕜) i x) = 0 := lp.single_apply_ne ∞ _ _ h

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientTruncate_eq_sum (s : Finset ι) (x : C) :
    c0CoefficientTruncate s x = ∑ i ∈ s, c0CoefficientInsert i (c0CoefficientEval i x) := by
  have hx : c0CoefficientTruncate s x ∈ c0CoefficientStage (𝕜 := 𝕜) s := by
    rw [← range_c0CoefficientTruncate]
    exact (c0CoefficientTruncate s).mem_range_self x
  calc
    c0CoefficientTruncate s x = ∑ i ∈ s, c0CoefficientSingle (𝕜 := 𝕜) i ((c0CoefficientTruncate s x).val i) :=
      c0CoefficientStage_eq_sum _ hx
    _ = _ := Finset.sum_congr rfl fun i hi =>
      congrArg (c0CoefficientSingle (𝕜 := 𝕜) i) (ite_eq_left hi)

variable {G : Type*} [Group G] (α : ∀ i, IsometricAction 𝕜 G (A i))

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientEval_equivariant (i : ι) (g : G) (x : C) :
    c0CoefficientEval i (c0CoefficientAction α g x) = α i g (c0CoefficientEval i x) := rfl

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem c0CoefficientInsert_equivariant (i : ι) (g : G) (x : A i) :
    c0CoefficientInsert i (α i g x) = c0CoefficientAction α g (c0CoefficientInsert i x) :=
  (c0CoefficientAction_apply_single α g i x).symm

end Bost.LocallyCompact
