module

public import Bost.Strict.Base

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

omit [Group G] in
theorem same (s : I) (x : EFin G) : EFin.mix s x x = x := by
  ext g; rw [EFin.mix_apply]; ring

def blend (s : I) {p q : SingleSpace 𝕜 G ι} (h : Equal p.val q.val) : SingleSpace 𝕜 G ι :=
  let l := fun i => EFin.mix s (p.val.val.1 i) (q.val.val.1 i)
  have eq : ∀ i, Used p.val.val.2 i → p.val.val.1 i = l i := fun i hi => by
    unfold l; rw [← h.2 i hi,same]
  ⟨⟨(l,p.val.val.2),p.val.property.1,ctrl_change p.val.property.2 eq⟩, fun i j hi hj => by
    change ∃ g : G, l i = g • l j
    rw [← eq i hi,← eq j hj]
    exact p.property i j hi hj⟩

def merge (s : I) (p : SingleSpace 𝕜 G ι) := blend s (tune_equal p)
theorem merge_zero (p : SingleSpace 𝕜 G ι) : merge 0 p = tune 1 p :=
  Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => EFin.mix_zero _ _) rfl))

theorem merge_one (p : SingleSpace 𝕜 G ι) : merge 1 p = restore (pack p) :=
  Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => EFin.mix_one _ _) (tune_equal p).1))

theorem merge_unit (s : I) : merge s (unitS (𝕜 := 𝕜) (G := G) (ι := ι)) = unitS := by
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (adjust_base rfl 1)))
  change EFin.mix s Center.pt ((restore (unitC (𝕜 := 𝕜) (G := G) (ι := ι))).val.val.1 i) = _
  rw [restore_unit]
  exact same _ _

theorem cont_merge : Continuous fun z : I × SingleSpace 𝕜 G ι => merge z.1 z.2 := by
  have hp := continuous_subtype_val.comp (continuous_subtype_val.comp
    ((cont_tune (𝕜 := 𝕜) (G := G) (ι := ι)).comp (continuous_const (y := (1 : I)) |>.prodMk
      (continuous_snd (X := I)))))
  have hq := continuous_subtype_val.comp (continuous_subtype_val.comp
    ((cont_restore (𝕜 := 𝕜) (G := G) (ι := ι)).comp (cont_pack.comp (continuous_snd (X := I)))))
  exact (((continuous_pi fun i : Slots ι => EFin.continuous_mix (G := G) continuous_fst
    ((continuous_apply i).comp hp.fst) ((continuous_apply i).comp hq.fst)).prodMk hp.snd).subtype_mk _).subtype_mk _

end Bost.Strict
