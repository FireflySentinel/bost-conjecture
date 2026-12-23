module

public import Bost.Strict.Read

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

theorem label_open (i : Slots ι) {U : Set (EFin G)} (h : IsOpen U) :
    IsOpen {x : Coend 𝕜 G (EFin G) ι | Used (read x).val i ∧ label i x ∈ U} := by
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  intro T
  have ho : IsOpen (⋃ t : T.T, {z : Weight T (EFin G) × Reduced 𝕜 G T.T ι |
      z.1.val t ∈ U ∧ Used (matrix z.2) i ∧ tag i z.2 = t}) :=
    isOpen_iUnion fun t => (h.preimage ((continuous_apply t).comp
      (continuous_subtype_val.comp continuous_fst))).inter ((tag_open i t).preimage continuous_snd)
  convert ho using 1
  ext ⟨v,p⟩
  induction p using Quotient.inductionOn with | _ p =>
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_iUnion,read_mk]
    change (Used p.val.2 i ∧ label i (fromOrbit v p) ∈ U) ↔
      ∃ t, v.val t ∈ U ∧ Used p.val.2 i ∧ tag i (reduce p) = t
    by_cases e : Used p.val.2 i
    · have he : label i (fromOrbit v p) = v.val (p.val.1 i) :=
        (rep_from v p).2 i (by rw [(rep_from v p).1]; exact e)
      simp [he,tag_reduce _ _ e,e]
    · simp [e]

theorem label_cont {i : Slots ι} {x : Coend 𝕜 G (EFin G) ι} (h : Used (read x).val i) :
    ContinuousAt (label i) x := by
  apply continuousAt_def.mpr
  intro U hu
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hu
  exact Filter.mem_of_superset ((label_open (𝕜 := 𝕜) i ho).mem_nhds ⟨h,hx⟩)
    fun y hy => hV hy.2

end Bost.Strict
