module

public import Bost.Strict.Cell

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

variable {D : Type*} [TopologicalSpace D] [MulAction G D]
variable (f : X → D) (hf : ∀ (g : G) x, f (g • x) = g • f x)

def Weight.send {T : Orbit G} (v : Weight T X) : Weight T D :=
  ⟨f ∘ v.val,fun g t => (congrArg f (v.property g t)).trans (hf g _)⟩

def sendRaw (a : Raw 𝕜 G X ι) : Raw 𝕜 G D ι :=
  ⟨a.1,Weight.send f hf a.2.1,a.2.2⟩

def induce : Coend 𝕜 G X ι → Coend 𝕜 G D ι :=
  Quot.map (sendRaw f hf) (by
    intro a b h
    cases h with
    | bal a v p => exact Rel.bal a (Weight.send f hf v) p
    | pt a b h k => exact Rel.pt _ _ h k)

omit [BottData 𝕜] in
theorem induce_cont (hc : Continuous f) : Continuous (induce (𝕜 := 𝕜) (ι := ι) f hf) := by
  apply continuous_quot_lift
  refine continuous_quot_mk.comp (continuous_sigma ?_)
  intro T
  have he : Continuous (Weight.send f hf (T := T)) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun t => hc.comp ((continuous_apply t).comp continuous_subtype_val)
  exact continuous_sigmaMk.comp ((he.comp continuous_fst).prodMk continuous_snd)

omit [TopologicalSpace X] [BottData 𝕜] [TopologicalSpace D] in
theorem induce_cell {T : Orbit G} (v : Weight T X) (p : Reduced 𝕜 G T.T ι) :
    induce f hf (cell v p) = cell (Weight.send f hf v) p := rfl

omit [BottData 𝕜] [TopologicalSpace X] [TopologicalSpace D] in
theorem induce_eval (x : Coend 𝕜 G X ι) : eval (induce f hf x) = map f hf (eval x) := by
  obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj x
  rfl

omit [TopologicalSpace X] [BottData 𝕜] in
theorem induce_id (x : Coend 𝕜 G X ι) : induce id (fun _ _ => rfl) x = x := by
  induction x using Quot.inductionOn with | _ a => rfl

omit [TopologicalSpace X] [BottData 𝕜] [TopologicalSpace D] in
theorem induce_comp {E : Type*} [MulAction G E] (k : D → E)
    (hk : ∀ (g : G) d, k (g • d) = g • k d) (x : Coend 𝕜 G X ι) :
    induce k hk (induce f hf x) =
      induce (k ∘ f) (fun g t => (congrArg k (hf g t)).trans (hk g _)) x := by
  induction x using Quot.inductionOn with | _ a => rfl

end Bost.Strict
