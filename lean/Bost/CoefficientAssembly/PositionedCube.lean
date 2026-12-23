module

public import Bost.CoefficientAssembly.CrossedPointed

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator Topology Topology.Homotopy
open Bost.Spec GenLoop Bost.TopK

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] {G A X : Type*} [Group G] [MulAction G X]
  [TopologicalSpace X] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {ι N : Type} [Fintype ι] [DecidableEq ι]

def positionedCube (x : X) (f : C(N → I, CrossedPositioned α X (ι ⊕ ι)))
    (hf : ∀ u ∈ Cube.boundary N, (f u).val.2 = TopK.reference _ ι) :
    Ω^ N (CrossedProjections α X ι) (crossedBasepoint x) :=
  ⟨⟨fun u => Quotient.mk _ (f u), continuous_quotient_mk'.comp f.continuous⟩,
    fun u hu => crossedMk_eq_basepoint x _ (hf u hu)⟩

theorem positionedCube_homotopic_of_matrix_eq (b : Proper.Simplex G)
    (f g : C(N → I, CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)))
    (hf : ∀ x ∈ Cube.boundary N, (f x).val.2 = reference _ ι)
    (hg : ∀ x ∈ Cube.boundary N, (g x).val.2 = reference _ ι)
    (h : ∀ x, (f x).val.2 = (g x).val.2) :
    GenLoop.Homotopic (positionedCube b f hf) (positionedCube b g hg) := by
  let a (x : N → I) := (f x).val.1
  let c (x : N → I) := (g x).val.1
  have ha : Continuous a := continuous_fst.comp (continuous_subtype_val.comp f.continuous)
  have hc : Continuous c := continuous_fst.comp (continuous_subtype_val.comp g.continuous)
  obtain ⟨F, hF⟩ := compact_position_list ha
  obtain ⟨K, hK⟩ := compact_position_list hc
  let z (w : I × (N → I)) (i : ι ⊕ ι) : Proper.Simplex G := ⟨EFin.mix w.1 (a w.2 i).val (c w.2 i).val⟩
  have hz : Continuous z := continuous_pi fun i => continuous_mix_on_face
    ((continuous_apply i).comp ha) ((continuous_apply i).comp hc) (F ∪ K)
    (fun x b hb => Finset.mem_union_left _ (hF x i hb)) (fun x b hb => Finset.mem_union_right _ (hK x i hb))
  let H (w : I × (N → I)) : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) :=
    ⟨(z w, (f w.2).val.2), by
      apply (mem_crossedEndomorphisms _ _).2
      intro i j k hk
      have ha' : a w.2 i = k • a w.2 j := (mem_crossedEndomorphisms _ _).1 (f w.2).property i j k hk
      have hc' : c w.2 i = k • c w.2 j := (mem_crossedEndomorphisms _ _).1 (g w.2).property i j k
        (show (g w.2).val.2.val i j k ≠ 0 by rwa [← h w.2])
      apply Proper.val_injective
      change EFin.mix w.1 (a w.2 i).val (c w.2 i).val = k • EFin.mix w.1 (a w.2 j).val (c w.2 j).val
      rw [ha', hc', Proper.val_smul, Proper.val_smul, EFin.smul_mix]⟩
  have hH : Continuous H := (hz.prodMk ((continuous_snd.comp continuous_subtype_val).comp
    (f.continuous.comp continuous_snd))).subtype_mk _
  refine post_hom (fun w => Quotient.mk _ (H w)) (continuous_quotient_mk'.comp hH) ?_ ?_ ?_
  · intro x
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (funext fun i =>
      Proper.val_injective (EFin.mix_zero _ _)) rfl))
  · intro x
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (funext fun i =>
      Proper.val_injective (EFin.mix_one _ _)) (h x)))
  · intro t x hx
    exact crossedMk_eq_basepoint b _ (hf x hx)

end Bost.CoefficientAssembly
