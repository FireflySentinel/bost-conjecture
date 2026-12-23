module

public import Bost.Strict.Shrink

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

def rep (x : Coend 𝕜 G (EFin G) ι) : SingleSpace 𝕜 G ι := (pack_surj x).choose

theorem pack_rep (x : Coend 𝕜 G (EFin G) ι) : pack (rep x) = x :=
  (pack_surj x).choose_spec

theorem rep_equal (y : SingleSpace 𝕜 G ι) : Equal (rep (pack y)).val y.val :=
  reduce_eq.mp ((eval_pack _).symm.trans ((congrArg eval (pack_rep _)).trans (eval_pack y)))

theorem rep_from {T : Orbit G} (v : Weight T (EFin G)) (p : Idems 𝕜 G T.T ι) :
    Equal (rep (fromOrbit v p)).val (push v.val v.property p) :=
  reduce_eq.mp ((eval_pack _).symm.trans (congrArg eval (pack_rep _)))

def read (x : Coend 𝕜 G (EFin G) ι) := toModel (rep x).val
def label (i : Slots ι) (x : Coend 𝕜 G (EFin G) ι) := (rep x).val.val.1 i

theorem read_mk (a : Raw 𝕜 G (EFin G) ι) :
    (read (Quot.mk _ a)).val = matrix a.2.2 := by
  rcases a with ⟨T,v,p⟩
  induction p using Quotient.inductionOn with | _ p => exact (rep_from v p).1

theorem cont_read : Continuous (read (𝕜 := 𝕜) (G := G) (ι := ι)) := by
  suffices Continuous (fun x : Coend 𝕜 G (EFin G) ι => (read x).val) from
    this.subtype_mk (fun x => (read x).property)
  rw [isQuotientMap_quot_mk.continuous_iff]
  simp only [Function.comp_def,read_mk]
  exact continuous_sigma_iff.mpr fun T => cont_matrix.comp continuous_snd

def tag {T : Orbit G} (i : Slots ι) (p : Reduced 𝕜 G T.T ι) := p.out.val.1 i

theorem tag_reduce {T : Orbit G} (i : Slots ι) (p : Idems 𝕜 G T.T ι) (h : Used p.val.2 i) :
    tag i (reduce p) = p.val.1 i :=
  ((reduce_eq.mp (Quotient.out_eq (reduce p)).symm).2 i h).symm

theorem tag_open {T : Orbit G} (i : Slots ι) (t : T.T) :
    IsOpen {p : Reduced 𝕜 G T.T ι | Used (matrix p) i ∧ tag i p = t} := by
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  let f := fun p : Idems 𝕜 G T.T ι => p.val.1 i
  have hc : Continuous f := (continuous_apply _).comp continuous_subtype_val.fst
  have h : IsOpen {p : Idems 𝕜 G T.T ι | Used p.val.2 i ∧ p.val.1 i = t} :=
    ((used_open i).preimage continuous_subtype_val.snd).inter
      ((isOpen_discrete ({t} : Set T.T)).preimage hc)
  convert h using 1
  ext p
  change (Used p.val.2 i ∧ tag i (reduce p) = t) ↔ _
  exact and_congr_right fun hp => by rw [tag_reduce _ _ hp]

end Bost.Strict
