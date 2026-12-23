module

public import Bost.Strict.Represent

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

theorem directed (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    DirectedSystem (Level 𝕜 G (EFin G) j) (fun i k h => transition 𝕜 G (EFin G) j i k h) where
  map_self := by
    intro i x
    unfold transition
    rw [Nat.leRec_self]
    rfl
  map_map := by
    intro k b i h e x
    induction k,e using Nat.le_induction with
    | base =>
      unfold transition
      rw [Nat.leRec_self]
      rfl
    | succ k e ih =>
      unfold transition at *
      rw [Nat.leRec_succ _ _ e,Nat.leRec_succ _ _ (h.trans e),AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply,ih]

theorem erase_injective :
    Function.Injective (erase (𝕜 := 𝕜) (G := G) (j := j)) := by
  let := directed 𝕜 G j
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨a,ι,f,d,p,rfl⟩ := represented x
  rw [erase_level] at h
  change AddCommGroup.DirectLimit.of (Level 𝕜 G (EFin G) j) (transition 𝕜 G (EFin G) j)
    (a+1) (Stage.ofLoop (dropS p)).cls = 0 at h
  obtain ⟨b,hb,he⟩ := AddCommGroup.DirectLimit.of.zero_exact (a+1) _ h
  cases b with
  | zero => omega
  | succ b =>
    obtain ⟨κ,g,e,q,hq,hq'⟩ := raiseLoop (Nat.le_of_succ_le_succ hb) p
    exact hq.symm.trans (stage_zero q (hq'.trans he))

def equivalence : GroupAt 𝕜 G j ≃+ StablePi 𝕜 G (EFin G) j :=
  AddEquiv.ofBijective erase ⟨erase_injective,erase_surjective⟩

end Bost.Strict
