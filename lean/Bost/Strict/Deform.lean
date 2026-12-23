module

public import Bost.Strict.Descend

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

def tune (s : I) (p : SingleSpace 𝕜 G ι) : SingleSpace 𝕜 G ι :=
  ⟨⟨(p.val.val.1,(toModel p.val).adjust s),(toModel p.val).adjust_idem s,
    (toModel p.val).adjust_ctrl p.val.property.2 s⟩,fun i j hi hj =>
      p.property i j ((toModel p.val).adjust_used s hi) ((toModel p.val).adjust_used s hj)⟩

def deform (s : I) (x : Coend 𝕜 G (EFin G) ι) := pack (tune s (rep x))

variable {T : Orbit G}
def retune (w : Weight T (EFin G)) (s : I) (p : Idems 𝕜 G T.T ι) : Idems 𝕜 G T.T ι :=
  let m := toModel (push w.val w.property p)
  ⟨(p.val.1,m.adjust s),m.adjust_idem s,m.adjust_ctrl p.property.2 s⟩

theorem retune_equal (w : Weight T (EFin G)) (s : I) (p q : Idems 𝕜 G T.T ι) (h : Equal p q) :
    Equal (retune w s p) (retune w s q) :=
  ⟨congrArg (fun m : Model 𝕜 G ι => m.adjust s) (Subtype.ext h.1),
    fun i hi => h.2 i ((toModel (push w.val w.property p)).adjust_used s hi)⟩

theorem deform_from (w : Weight T (EFin G)) (s : I) (v : Weight T (EFin G))
    (p : Idems 𝕜 G T.T ι) : deform s (fromOrbit v p) = fromOrbit v (retune w s p) := by
  apply eval_injective
  rw [deform,eval_pack]
  have h := rep_from v p
  exact reduce_eq.mpr ⟨congrArg (fun m : Model 𝕜 G ι => m.adjust s) (Subtype.ext h.1),
    fun i hi => h.2 i ((read (fromOrbit v p)).adjust_used s hi)⟩

theorem cont_deform : Continuous fun z : I × Coend 𝕜 G (EFin G) ι => deform z.1 z.2 := by
  apply descend
  rintro T ⟨w⟩
  refine ⟨retune w,?_,retune_equal w,deform_from w⟩
  have hc : Continuous fun p : Idems 𝕜 G T.T ι => toModel (push w.val w.property p) :=
    continuous_subtype_val.snd.subtype_mk _
  exact ((continuous_subtype_val.comp continuous_snd).fst.prodMk
    (Model.cont_adjust.comp (continuous_fst.prodMk (hc.comp continuous_snd)))).subtype_mk _

end Bost.Strict
