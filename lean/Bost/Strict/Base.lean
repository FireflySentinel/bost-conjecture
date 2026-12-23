module

public import Bost.Strict.Deform

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open scoped Matrix.Norms.Operator

def unitS : SingleSpace 𝕜 G ι :=
  ⟨origin _ _ _ _,fun i _ hi => (origin_not_live i hi).elim⟩

def unitC : Coend 𝕜 G (EFin G) ι := pack unitS

theorem adjust_base {m : Model 𝕜 G ι} (h : m.val = base ι _) (s : I) :
    m.adjust s = base ι _ := by
  apply Matrix.ext
  intro i j
  by_contra he
  have hu := m.adjust_used s (i := i) ⟨j,Or.inl he⟩
  rw [h] at hu
  exact used_base _ hu

theorem read_unit : (read (unitC (𝕜 := 𝕜) (G := G) (ι := ι))).val = base ι _ :=
  (rep_equal unitS).1

theorem restore_unit : restore (unitC (𝕜 := 𝕜) (G := G) (ι := ι)) = unitS := by
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => color_const ?_)
    (adjust_base read_unit 1)))
  have h : ¬ Used (read (unitC (𝕜 := 𝕜) (G := G) (ι := ι))).val i := by
    rw [read_unit]; exact used_base i
  simp [Model.shade,Model.weight_zero h]
  norm_num

theorem deform_unit (s : I) : deform s (unitC (𝕜 := 𝕜) (G := G) (ι := ι)) = unitC := by
  apply eval_injective
  rw [deform,eval_pack]
  exact base_eq (adjust_base read_unit s) (by rw [unitC,eval_pack]; rfl)

theorem tune_unit (s : I) : tune s (unitS (𝕜 := 𝕜) (G := G) (ι := ι)) = unitS :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (adjust_base rfl s)))

theorem tune_zero (p : SingleSpace 𝕜 G ι) : tune 0 p = p :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (toModel p.val).adjust_zero))

theorem deform_zero (x : Coend 𝕜 G (EFin G) ι) : deform 0 x = x := by
  rw [deform,tune_zero,pack_rep]

theorem deform_one (x : Coend 𝕜 G (EFin G) ι) : deform 1 x = pack (restore x) := by
  apply eval_injective
  rw [deform,eval_pack,eval_pack]
  exact reduce_eq.mpr ⟨rfl,fun i hi => (color_used hi).symm⟩

theorem cont_tune : Continuous fun z : I × SingleSpace 𝕜 G ι => tune z.1 z.2 := by
  have hc : Continuous fun p : SingleSpace 𝕜 G ι => toModel p.val :=
    (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _
  exact (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).fst.prodMk
    (Model.cont_adjust.comp (continuous_fst.prodMk (hc.comp continuous_snd)))).subtype_mk _).subtype_mk _

theorem tune_equal (p : SingleSpace 𝕜 G ι) : Equal (tune 1 p).val (restore (pack p)).val := by
  have h : toModel p.val = read (pack p) := Subtype.ext (rep_equal p).1.symm
  refine ⟨congrArg (fun m : Model 𝕜 G ι => m.adjust 1) h,fun i hi => ?_⟩
  change Used ((toModel p.val).adjust 1) i at hi
  rw [h] at hi
  exact ((rep_equal p).2 i ((read _).adjust_used 1 hi)).symm.trans (color_used hi).symm

end Bost.Strict
