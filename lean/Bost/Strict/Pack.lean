module

public import Bost.Strict.Pieces

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open Classical
namespace Index
variable (a : Index G ι)

def labels (y : piece (𝕜 := 𝕜) a) : DL.Weight (EFin G) (a.1.part (a.1.orb a.2)) :=
  ⟨fun i => y.val.val.val.1 i.val,fun {t} ht =>
    y.property.1.1 (show (t.1.1,t.2.1,t.2.2.1) ∈ a.1.arrows from ht)⟩

def weight (y : piece (𝕜 := 𝕜) a) : Weight a.obj (EFin G) :=
  (a.1.part _).weightEquiv (a.labels y)

theorem cont_weight : Continuous (a.weight (𝕜 := 𝕜)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro t
  obtain ⟨i,g,rfl⟩ := (a.1.part (a.1.orb a.2)).generated t
  change Continuous fun y : piece (𝕜 := 𝕜) a =>
    (a.1.part _).extend (a.labels y) (g • (a.1.part _).marks i)
  simp only [DL.Diagram.equivariant,DL.Diagram.extend_marks]
  exact EFin.continuous_smul' ((continuous_apply i.val).comp
    continuous_subtype_val.subtype_val.subtype_val.fst) _

theorem cont_coeff : Continuous (a.coeff (𝕜 := 𝕜)) :=
  (continuous_const.prodMk continuous_subtype_val.subtype_val.subtype_val.snd).subtype_mk _

theorem pack_eq (y : piece (𝕜 := 𝕜) a) :
    pack y.val = fromOrbit (a.weight y) (a.coeff y) := by
  apply eval_injective
  rw [eval_pack]
  refine reduce_eq.mpr ⟨rfl,?_⟩
  intro i hi
  change _ = (a.1.part _).extend (a.labels y) (a.mark i)
  have he := y.property.2 i hi
  simp only [mark,dite_eq_left he,DL.Diagram.extend_marks]
  rfl

theorem cont_piece : ContinuousOn (pack (𝕜 := 𝕜)) (piece a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun y : piece (𝕜 := 𝕜) a => fromOrbit (a.weight y) (a.coeff y) :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp (a.cont_weight.prodMk
      (cont_reduce.comp a.cont_coeff)))
  exact hc.congr (fun y => (a.pack_eq y).symm)

end Index

theorem cont_pack : Continuous (pack (𝕜 := 𝕜) (G := G) (ι := ι)) := by
  cases isEmpty_or_nonempty ι with
  | inr h => exact piece_locallyFinite.continuous piece_cover piece_closed Index.cont_piece
  | inl h =>
    have e : ∀ x y : SingleSpace 𝕜 G ι, pack x = pack y := by
      intro x y
      apply eval_injective
      rw [eval_pack,eval_pack]
      exact reduce_eq.mpr ⟨Matrix.ext fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (continuousAt_const (y := pack x)).congr (Filter.Eventually.of_forall (e x))

end Bost.Strict
