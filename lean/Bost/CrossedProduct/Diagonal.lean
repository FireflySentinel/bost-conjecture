module

public import Bost.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost.CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]

section Grades

variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

def grade (g : G) : Submodule 𝕜 (CrossedProduct α) where
  carrier := {a | ∀ h, h ≠ g → a h = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb h hh := by simp [ha h hh, hb h hh]
  smul_mem' c _ ha h hh := by simp [ha h hh]

theorem mem_grade_iff {g : G} {a : CrossedProduct α} :
    a ∈ grade g ↔ ∀ h, h ≠ g → a h = 0 := Iff.rfl

@[simp] theorem single_mem_grade (g : G) (a : A) :
    single (α := α) g a ∈ grade g := fun _ hh => single_apply_of_ne hh a

theorem single_eq_of_mem_grade {g : G} {a : CrossedProduct α} (ha : a ∈ grade g) :
    single g (a g) = a := by
  ext h
  by_cases hh : h = g
  · subst h
    exact single_apply_self g _
  · rw [single_apply_of_ne hh, mem_grade_iff.mp ha h hh]

theorem mem_grade_iff_exists_single {g : G} {a : CrossedProduct α} :
    a ∈ grade g ↔ ∃ b : A, single g b = a := by
  constructor
  · exact fun ha => ⟨a g, single_eq_of_mem_grade ha⟩
  · rintro ⟨b, rfl⟩
    exact single_mem_grade g b

theorem isClosed_grade (g : G) : IsClosed (grade (α := α) g : Set (CrossedProduct α)) := by
  have h : (grade (α := α) g : Set (CrossedProduct α)) =
      ⋂ (k : G) (_ : k ≠ g), {a : CrossedProduct α | a k = 0} := by
    ext a
    simp [mem_grade_iff]
  rw [h]
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval k) continuous_const

theorem mul_mem_grade {g h : G} {a b : CrossedProduct α}
    (ha : a ∈ grade g) (hb : b ∈ grade h) : a * b ∈ grade (g * h) := by
  rw [← single_eq_of_mem_grade ha, ← single_eq_of_mem_grade hb, single_mul_single]
  exact single_mem_grade _ _

end Grades

section One

variable [NormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

theorem one_mem_grade : (1 : CrossedProduct α) ∈ grade 1 := by
  rw [one_def]
  exact single_mem_grade _ _

end One

section Diagonal

variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}

def diagonalAdd : CrossedProduct α →+ Ell1 G (CrossedProduct α) where
  toFun a := Ell1.mk (fun g => single g (a g)) (by simpa only [norm_single] using a.summable_norm)
  map_zero' := by
    apply Ell1.ext
    intro g
    change single (α := α) g 0 = 0
    simp
  map_add' a b := by
    apply Ell1.ext
    intro g
    change single g (a g + b g) = single g (a g) + single g (b g)
    exact single_add g (a g) (b g)

theorem diagonalAdd_apply (a : CrossedProduct α) (g : G) :
    diagonalAdd a g = single g (a g) := rfl

def diagonalRingHom : CrossedProduct α →+* Ell1 G (CrossedProduct α) :=
  { diagonalAdd with
    map_one' := by
      classical
      apply Ell1.ext
      intro g
      change single g ((1 : CrossedProduct α) g) = (1 : Ell1 G (CrossedProduct α)) g
      rw [one_apply, Ell1.one_apply]
      split_ifs with hg
      · subst g
        rfl
      · simp
    map_mul' a b := by
      apply Ell1.ext
      intro k
      change singleₗ k ((a * b) k) = (diagonalAdd a * diagonalAdd b) k
      rw [Ell1.mul_apply, mul_apply]
      rw [(summable_mul_conv a b k).map_tsum (singleₗ (α := α) k)
        (singleₗ (α := α) k).continuous]
      refine tsum_congr fun g => ?_
      simp [diagonalAdd_apply] }

def diagonal : CrossedProduct α →ₐ[𝕜] Ell1 G (CrossedProduct α) :=
  { diagonalRingHom with
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      apply Ell1.ext
      intro g
      change single g ((c • (1 : CrossedProduct α)) g) =
        c • (1 : Ell1 G (CrossedProduct α)) g
      rw [smul_apply, single_smul]
      congr 1
      exact congrArg (fun a : Ell1 G (CrossedProduct α) => a g) (map_one diagonalRingHom) }

@[simp] theorem diagonal_apply (a : CrossedProduct α) (g : G) :
    diagonal a g = single g (a g) := rfl

@[simp] theorem norm_diagonal (a : CrossedProduct α) : ‖diagonal a‖ = ‖a‖ := by
  rw [Ell1.norm_eq_tsum, norm_eq_tsum a]
  simp

theorem isometry_diagonal : Isometry (diagonal (α := α)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_diagonal

theorem continuous_diagonal : Continuous (diagonal (α := α)) :=
  isometry_diagonal.continuous

theorem diagonal_injective : Function.Injective (diagonal (α := α)) :=
  isometry_diagonal.injective

theorem mem_range_diagonal_iff {a : Ell1 G (CrossedProduct α)} :
    a ∈ Set.range (diagonal (α := α)) ↔ ∀ g, a g ∈ grade g := by
  constructor
  · rintro ⟨b, rfl⟩ g
    simp
  · intro ha
    have hb : Summable fun g => ‖a g g‖ :=
      a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun g => norm_apply_le (a g) g
    refine ⟨mk (fun g => a g g) hb, ?_⟩
    apply Ell1.ext
    intro g
    exact single_eq_of_mem_grade (ha g)

theorem isClosed_range_diagonal : IsClosed (Set.range (diagonal (α := α))) := by
  have h : Set.range (diagonal (α := α)) =
      ⋂ g : G, (fun a : Ell1 G (CrossedProduct α) => a g) ⁻¹'
        (grade (α := α) g : Set (CrossedProduct α)) := by
    ext a
    rw [Set.mem_iInter]
    exact mem_range_diagonal_iff
  rw [h]
  exact isClosed_iInter fun g => (isClosed_grade g).preimage (Ell1.continuous_eval g)

end Diagonal

end Bost.CrossedProduct
