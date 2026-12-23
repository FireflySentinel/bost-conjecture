module

public import Bost.Spec.Suspend

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open Cyc
variable [Center X] [BottData 𝕜]

theorem suspend_cls (p : Loops 𝕜 G X ι N) :
    (fromLoop (suspend p)).f.cls =
      KC.comap (split 𝕜 N) (split 𝕜 N).isProperMap (KC.bott (fromLoop p).f.cls) := by
  have e : (suspFam p).cls = KC.comap (split 𝕜 N) (split 𝕜 N).isProperMap
      (KC.bott (fromLoop p).f.cls) := by
    exact (Fam.cls_comap (split 𝕜 N) (split 𝕜 N).isProperMap (normPair (fromLoop p).f.bott)).trans
      (congrArg (KC.comap (split 𝕜 N) (split 𝕜 N).isProperMap)
        ((normPair_cls (fromLoop p).f.bott).trans (Fam.cls_bott _)))
  rw [← e]
  symm
  refine Fam.cls_eq_of_lab ?_ (funext fun v => suspFam_q p v)
    (fun i z => Center.hom (z.2 * rate (newPart z.1)) ((suspFam p).lab i z.1))
    (fun i => Center.cont.comp ((continuous_snd.mul (cont_rate.comp (cont_new.comp continuous_fst))).prodMk
      (((suspFam p).cont_lab i).comp continuous_fst))) ?_ ?_ ?_ ?_
  · funext v
    rw [suspFam_p]
    exact congrArg (fun a => a.val.2) (suspend_encode p v).symm
  · intro i v
    simp only [zero_mul,Center.start]
  · intro i v
    simp only [one_mul,suspFam_lab]
    exact congrArg (fun a => a.val.1 i) (suspend_encode p v).symm
  · intro z
    simp only [suspFam_p,suspFam_lab]
    exact tensor_ctrl (p (encode (oldPart z.1))) (newPart z.1) z.2
  · intro z
    rw [suspFam_q]
    exact ctrl_base _

end Bost.Spec
