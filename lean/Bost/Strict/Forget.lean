module

public import Bost.Strict.Reflect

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

def embed (a : ℕ) (x : PiN 𝕜 G (EFin G) ι (axis 𝕜 j (a+1))) : StablePi 𝕜 G (EFin G) j :=
  incl (a+1) (includePi x)

def atNode (v : Node 𝕜 G j) := embed v.a (forgetS (packPi.symm v.value))

theorem gen_value (p : SPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    FreeAbelianGroup.lift atNode (gen a p) = embed a (forgetS p) := by
  simp only [gen,FreeAbelianGroup.lift_apply_of,atNode,Equiv.symm_apply_apply]

theorem embed_join (a : ℕ) (p : Loops 𝕜 G (EFin G) ι (axis 𝕜 j (a+1)))
    (q : Loops 𝕜 G (EFin G) κ (axis 𝕜 j (a+1))) :
    embed a (mark (join p q)) = embed a (mark p) + embed a (mark q) :=
  (congrArg (incl (j := j) (a+1)) (Stage.cls_sum (isSum_join p q))).trans (map_add _ _ _)

theorem embed_null (a : ℕ) (p : Loops 𝕜 G (EFin G) ι (axis 𝕜 j (a+1)))
    (h : ∀ x, (p x).val.2 = base ι _) : embed a (mark p) = 0 :=
  (congrArg (incl (j := j) (a+1)) (Stage.zero_rel (Stage.Relation.degen p h))).trans (map_zero _)

theorem embed_susp (a : ℕ) (p : Loops 𝕜 G (EFin G) ι (axis 𝕜 j (a+1))) :
    embed (j := j) (a+1) (mark (suspend p)) = embed a (mark p) :=
  (canonical j).susp a p

def erase : GroupAt 𝕜 G j →+ StablePi 𝕜 G (EFin G) j :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift atNode) (by
    rw [AddSubgroup.closure_le]
    intro x h
    change FreeAbelianGroup.lift atNode x = 0
    cases h with
    | mul a p q =>
      rw [map_sub,map_sub,gen_value,gen_value,gen_value,sub_sub,sub_eq_zero,forget_mul]
      exact ((canonical j).atLevel a).mul _ _
    | right a p q h =>
      rw [map_sub,gen_value,gen_value,sub_eq_zero]
      exact (embed_join a (dropS p) q).trans (by rw [embed_null a q h,add_zero]; rfl)
    | left a p q h =>
      rw [map_sub,gen_value,gen_value,sub_eq_zero]
      exact (embed_join a q (dropS p)).trans (by rw [embed_null a q h,zero_add]; rfl)
    | iso a p q h =>
      rw [map_sub,gen_value,gen_value,sub_eq_zero]
      exact congrArg (incl (j := j) (a+1)) (Stage.cls_iso h)
    | susp a p =>
      rw [map_sub,gen_value,gen_value,sub_eq_zero]
      exact embed_susp a (dropS p))

theorem erase_level (a : ℕ) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    erase (level a p) = embed a (mark (dropS p)) :=
  (QuotientAddGroup.lift_mk _ _ _).trans (gen_value (smark p))

end Bost.Strict
