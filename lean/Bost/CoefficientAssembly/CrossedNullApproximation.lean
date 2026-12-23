module

public import Bost.CoefficientAssembly.CrossedCompactReduction
public import Bost.CoefficientAssembly.PositionedCube
public import Bost.CoefficientAssembly.RelativeSubgroup

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Bost.Spec Bost.TopK GenLoop

namespace Bost.CoefficientAssembly

open CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G] [NormedRing A]
  [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]

def cylinderBoundary (N : Type) : Set (I × (N → I)) :=
  {w | (w.1 = 0 ∨ w.1 = 1) ∨ w.2 ∈ Cube.boundary N}

theorem closed_cubeBoundary : IsClosed (Cube.boundary N) := by
  have he : Cube.boundary N = ⋃ i : N, (fun u : N → I => u i) ⁻¹' ({0, 1} : Set I) := by
    ext u
    simp [Cube.boundary]
  rw [he]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

instance : CompactSpace (cylinderBoundary N) := by
  have he : cylinderBoundary N = (Prod.fst ⁻¹' ({0, 1} : Set I)) ∪ Prod.snd ⁻¹' Cube.boundary N := by
    ext w
    simp [cylinderBoundary]
  rw [he]
  exact isCompact_iff_compactSpace.mp (((isClosed_singleton.union isClosed_singleton).preimage continuous_fst
    |>.union (closed_cubeBoundary.preimage continuous_snd)).isCompact)

theorem includeMatrix_injective (H : Subgroup G) :
    Function.Injective (includeMatrix (ι := ι) α H) := by
  intro p q hpq
  apply Matrix.ext
  intro i j
  exact (isometry_mapDomain (α := α) H.subtype H.subtype_injective).injective
    (congrArg (fun m : Matrix ι ι (CrossedProduct α) => m i j) hpq)

variable (b : Proper.Simplex G)
  (f : C(N → I, CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)))
  (hf : ∀ u ∈ Cube.boundary N, (f u).val = ((fun _ => b), reference _ ι))

def unpositionedCube : Cubes (CrossedProduct α) ι N :=
  ⟨⟨fun u => (f u).val.2, (continuous_snd.comp continuous_subtype_val).comp f.continuous⟩,
    fun u hu => congrArg Prod.snd (hf u hu)⟩

variable {b f hf}
variable (H : (unpositionedCube b f hf).val.HomotopyRel (GenLoop.const : Cubes (CrossedProduct α) ι N).val
  (Cube.boundary N))

private def boundaryLabels (b : Proper.Simplex G)
    (f : C(N → I, CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)))
    (w : cylinderBoundary N) (i : ι ⊕ ι) : Proper.Simplex G :=
  Proper.straight w.val.1 b ((f w.val.2).val.1 i)

omit [Fintype N] in
private theorem continuous_boundaryLabels : Continuous (boundaryLabels b f) :=
  continuous_pi fun i => (Proper.cont_straight b).comp
    ((continuous_fst.comp continuous_subtype_val).prodMk ((continuous_apply i).comp
      (continuous_fst.comp (continuous_subtype_val.comp
        (f.continuous.comp (continuous_snd.comp continuous_subtype_val))))))

omit [Fintype N] in
private theorem boundaryLabels_zero (u : N → I) (i : ι ⊕ ι) :
    boundaryLabels b f ⟨(0, u), Or.inl (Or.inl rfl)⟩ i = (f u).val.1 i :=
  Proper.val_injective (EFin.mix_zero _ _)

omit [Fintype N] in
private theorem nullFamily_controlled (w : cylinderBoundary N) :
    (H w.val).val ∈ crossedEndomorphisms α (boundaryLabels b f w) := by
  rcases w with ⟨⟨t, u⟩, ht⟩
  change (t = 0 ∨ t = 1) ∨ u ∈ Cube.boundary N at ht
  rcases ht with (h₀ | h₁) | hU
  · subst t
    change (H (0, u)).val ∈ crossedEndomorphisms α _
    have he : H (0, u) = (f u).val.2 := H.apply_zero u
    have hL : boundaryLabels b f ⟨(0, u), Or.inl (Or.inl rfl)⟩ = (f u).val.1 := funext (boundaryLabels_zero u)
    rw [he, hL]
    exact (f u).property
  · subst t
    change (H (1, u)).val ∈ crossedEndomorphisms α _
    rw [H.apply_one]
    change Ctrl _ ((reference (CrossedProduct α) ι).val.map (continuousDiagonal α))
    have he : (reference (CrossedProduct α) ι).val.map (continuousDiagonal α) =
        (reference (Ell1 G (CrossedProduct α)) ι).val := onBase (continuousDiagonal α)
    exact he.symm ▸ reference_controlled _
  · change (H (t, u)).val ∈ crossedEndomorphisms α _
    have he : H (t, u) = (f u).val.2 := H.prop' t u hU
    rw [he]
    change (f u).val.2.val ∈ crossedEndomorphisms α _
    rw [show (f u).val.2 = reference _ ι from congrArg Prod.snd (hf u hU)]
    change Ctrl _ ((reference (CrossedProduct α) ι).val.map (continuousDiagonal α))
    have he : (reference (CrossedProduct α) ι).val.map (continuousDiagonal α) =
        (reference (Ell1 G (CrossedProduct α)) ι).val := onBase (continuousDiagonal α)
    exact he.symm ▸ reference_controlled _

theorem exists_nullApproximation :
    ∃ (d : ExponentialApproximation α (fun w => (H w).val) (cylinderBoundary N))
      (F : C(N → I, CrossedPositioned (α.restrict d.subgroup.subtype) (Proper.Simplex d.subgroup) (ι ⊕ ι))),
      (∀ u, (F u).val.2.val = d.family (0, u) ∧ extendPositioned α d.subgroup (F u) = f u) ∧
      (∀ u, d.family (1, u) = (reference _ ι).val) ∧
      (∀ t u, u ∈ Cube.boundary N → d.family (t, u) = (reference _ ι).val) := by
  let p (w : I × (N → I)) : Matrix (ι ⊕ ι) (ι ⊕ ι) (CrossedProduct α) := (H w).val
  have hp : Continuous p := H.continuous.subtype_val
  have hi (w) : p w * p w = p w := (H w).property
  have hctrl (w : cylinderBoundary N) : p w.val ∈ crossedEndomorphisms α (boundaryLabels b f w) :=
    nullFamily_controlled H w
  obtain ⟨d, Q, hQ⟩ := exists_positionedApproximation (p := p) hp hi
    (boundaryLabels b f) continuous_boundaryLabels (fun w => (mem_crossedEndomorphisms _ _).1 (hctrl w))
  let start : C(N → I, cylinderBoundary N) :=
    ⟨fun u => ⟨(0, u), Or.inl (Or.inl rfl)⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let F : C(N → I, CrossedPositioned (α.restrict d.subgroup.subtype)
      (Proper.Simplex d.subgroup) (ι ⊕ ι)) := Q.comp start
  refine ⟨d, F, ?_, ?_, ?_⟩
  · intro u
    let z : cylinderBoundary N := ⟨(0, u), Or.inl (Or.inl rfl)⟩
    have hz := hQ z
    refine ⟨hz.1, ?_⟩
    apply Subtype.ext
    refine Prod.ext (funext fun i => (hz.2.1 i).trans (boundaryLabels_zero u i)) (Subtype.ext ?_)
    exact hz.2.2.trans (congrArg Subtype.val (H.apply_zero u))
  · intro u
    have h1 : (1, u) ∈ cylinderBoundary N := Or.inl (Or.inr rfl)
    have he := (d.finish (1, u)).symm.trans (d.fixed (1, u) h1 1)
    apply includeMatrix_injective d.subgroup
    exact he.trans ((congrArg Subtype.val (H.apply_one u)).trans
      (onBase (ι := ι) (continuousSubgroupInclusion α d.subgroup)).symm)
  · intro t u hu
    have hu' : (t, u) ∈ cylinderBoundary N := Or.inr hu
    have he := (d.finish (t, u)).symm.trans (d.fixed (t, u) hu' 1)
    apply includeMatrix_injective d.subgroup
    have hb : H (t, u) = (f u).val.2 := H.prop' t u hu
    exact he.trans ((congrArg Subtype.val hb).trans
      ((congrArg Subtype.val (congrArg Prod.snd (hf u hu))).trans
        (onBase (ι := ι) (continuousSubgroupInclusion α d.subgroup)).symm))

end Bost.CoefficientAssembly
