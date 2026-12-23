module

public import Bost.Spec.Flagged

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

def carry (t : I) (x : Flagged 𝕜 G ι) : Flagged 𝕜 G ι :=
  ⟨(smooth 𝕜 G ι).carry t x.val,(smooth 𝕜 G ι).slide_diag _ _ x.property⟩

theorem cont_carry : Continuous fun z : I × Flagged 𝕜 G ι => carry z.1 z.2 :=
  ((smooth 𝕜 G ι).continuous_carry.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem carry_zero (x : Flagged 𝕜 G ι) : carry 0 x = x :=
  Subtype.ext (Subtype.ext (Prod.ext ((smooth 𝕜 G ι).move_zero _) rfl))

theorem forget_flag : DL.forget (baseFlag (𝕜 := 𝕜) (G := G) (ι := ι)).val =
    dup (origin 𝕜 G (EFin G) ι) := smooth_fixed 1

theorem carry_base (t : I) : carry t (baseFlag (𝕜 := 𝕜) (G := G) (ι := ι)) = baseFlag := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (smooth 𝕜 G ι).move t (DL.forget baseFlag.val) = DL.forget baseFlag.val
  rw [forget_flag,smooth_fixed]

theorem carry_forget (x : Flagged 𝕜 G ι) :
    DL.forget (carry 1 x).val = DL.forget (raise (projection x)).val :=
  congrArg ((smooth 𝕜 G ι).move 1) (dup_first x.property).symm

end Bost.Spec
