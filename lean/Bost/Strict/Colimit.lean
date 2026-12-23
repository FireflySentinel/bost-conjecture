module

public import Bost.Strict.Cone

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

open scoped Classical

def Rename.single (r : Rename 𝕜 G ι κ) (p : SingleSpace 𝕜 G κ) : SingleSpace 𝕜 G ι :=
  ⟨r.apply p.val,iso_single r.e (fun _ _ => rfl) r.base_eq (fun _ => rfl) p.property⟩

def Rename.singleLoop (r : Rename 𝕜 G ι κ) (p : SLoop 𝕜 G κ N) : SLoop 𝕜 G ι N :=
  post (u := unitS) (v := unitS) r.single ((r.cont_apply.comp continuous_subtype_val).subtype_mk _)
    (Subtype.ext (Subtype.ext (Prod.ext rfl (Matrix.ext fun i j => (r.base_eq i j).symm)))) p

omit [Fintype N] [BottData 𝕜] in
theorem Rename.compressed (r : Rename 𝕜 G ι κ) (p : SLoop 𝕜 G κ N) :
    r.loop (compress p) = compress (r.singleLoop p) :=
  GenLoop.ext _ _ fun x => r.act_pack (p x)

theorem inC_compress (a : ℕ) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    inC a (cmark (compress p)) = level a p := rfl

def orbitCone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    OrbitCone 𝕜 G j (GroupAt 𝕜 G j) where
  value := fun a => inC a
  mul := by
    intro a ι _ _ p q
    obtain ⟨p,rfl⟩ := packPi.surjective p
    obtain ⟨q,rfl⟩ := packPi.surjective q
    rw [← pack_mul]
    exact inS_mul _ _ _
  right := by
    intro a ι κ _ _ _ _ p
    have h : cmark (rightC κ p) = cmark (rightC κ (compress (liftC p))) :=
      Quotient.sound (post_congr (extendR κ) extendR_cont extendR_unit (compress_lift p))
    let z : Loops 𝕜 G (EFin G) κ (axis 𝕜 j (a+1)) := GenLoop.const
    rw [h,right_compress _ z (fun _ => rfl),inC_loop a p]
    exact level_padR _ _ _ _
  left := by
    intro a ι κ _ _ _ _ p
    have h : cmark (leftC κ p) = cmark (leftC κ (compress (liftC p))) :=
      Quotient.sound (post_congr (extendL κ) extendL_cont extendL_unit (compress_lift p))
    let z : Loops 𝕜 G (EFin G) κ (axis 𝕜 j (a+1)) := GenLoop.const
    rw [h,left_compress _ z (fun _ => rfl),inC_loop a p]
    exact level_padL _ _ _ _
  rename := by
    intro a ι κ _ _ _ _ r p
    have h : cmark (r.loop p) = cmark (r.loop (compress (liftC p))) :=
      Quotient.sound (post_congr r.act r.cont_act r.act_unit (compress_lift p))
    rw [h,r.compressed,inC_loop a p,inC_compress]
    exact level_iso _ _ _ ⟨r.e,fun _ _ _ => rfl,r.base_eq,fun _ _ => rfl⟩
  susp := fun a {_} [_] [_] p => inC_susp a p

theorem orbit_colimit {A : Type*} [AddCommGroup A] (c : OrbitCone 𝕜 G j A) :
    ∃! f : GroupAt 𝕜 G j →+ A, ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : CPi 𝕜 G ι (axis 𝕜 j (a+1))), f ((orbitCone 𝕜 G j).value a p) = c.value a p :=
  ⟨c.lift,fun a _ _ _ p => c.lift_inC a p,fun _ h => inC_ext
    (fun a _ _ _ p => (h a p).trans (c.lift_inC a p).symm)⟩

end Bost.Strict
