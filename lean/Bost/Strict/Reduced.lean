import Bost.Strict.Shift
open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc


/-- The index `i` meets an entry at which `p` differs from the reference idempotent. -/
def Used (p : Mat 𝕜 G (Slots ι)) (i : Slots ι) :=
  ∃ j, p i j ≠ base ι _ i j ∨ p j i ≠ base ι _ j i

theorem used_live (y : Y 𝕜 G ι) (i : Slots ι) : Used y.val.2 i ↔ live y i := Iff.rfl

omit [Fintype ι] in
theorem used_open (i : Slots ι) :
    IsOpen {p : Mat 𝕜 G (Slots ι) | Used p i} := by
  simp only [Used,Set.ofPred_exists,Set.ofPred_or]
  exact isOpen_iUnion fun j => (isOpen_ne_fun (continuous_id.matrix_elem _ _) continuous_const).union
    (isOpen_ne_fun (continuous_id.matrix_elem _ _) continuous_const)

/-- Equal matrices whose labels agree at the used indices. -/
def Equal (y z : Idems 𝕜 G X ι) :=
  y.val.2 = z.val.2 ∧ ∀ i, Used y.val.2 i → y.val.1 i = z.val.1 i

instance usedSetoid (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (X : Type*) [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Setoid (Idems 𝕜 G X ι) where
  r := Equal
  iseqv := by
    constructor
    · exact fun _ => ⟨rfl,fun _ _ => rfl⟩
    · exact fun h => ⟨h.1.symm,fun i hi => (h.2 i (by rw [h.1]; exact hi)).symm⟩
    · exact fun h k => ⟨h.1.trans k.1,fun i hi => (h.2 i hi).trans
        (k.2 i (by rw [← h.1]; exact hi))⟩

/-- The space of idempotents over the transport groupoid of `X`, in which the labels at unused
indices are forgotten. The reference idempotent gives one point, the base point. -/
abbrev Reduced (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (X : Type*) [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Quotient (usedSetoid 𝕜 G X ι)

def reduce (y : Idems 𝕜 G X ι) : Reduced 𝕜 G X ι := Quotient.mk _ y

omit [TopologicalSpace X] in
theorem reduce_eq {y z : Idems 𝕜 G X ι} : reduce y = reduce z ↔ Equal y z := Quotient.eq

theorem cont_reduce : Continuous (reduce (𝕜 := 𝕜) (G := G) (X := X) (ι := ι)) :=
  continuous_quotient_mk'

/-- The underlying matrix. -/
def matrix : Reduced 𝕜 G X ι → Mat 𝕜 G (Slots ι) :=
  Quotient.lift (fun y => y.val.2) fun _ _ h => h.1

theorem cont_matrix : Continuous (matrix (𝕜 := 𝕜) (G := G) (X := X) (ι := ι)) :=
  continuous_quot_lift _ continuous_subtype_val.snd

end Bost.Strict
