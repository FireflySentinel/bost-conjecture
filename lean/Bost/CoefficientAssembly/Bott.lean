module

public import Bost.CoefficientAssembly.Pointed
public import Bost.Telescope.Smash
public import Bost.TopK.Structure
public import Bost.IdemFix

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy

namespace Bost.CoefficientAssembly
open Matrix Spec TopK
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra 𝕜 R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [TopologicalSpace X] [MulAction G X]

omit [CompleteSpace R] [TopologicalSpace X] in
theorem duplicate_controlled {ι : Type*} {z : ι → X} {a b c d : Matrix ι ι (Ell1 G R)}
    (ha : Ctrl z a) (hb : Ctrl z b) (hc : Ctrl z c) (hd : Ctrl z d) :
    Ctrl (Sum.elim z z) (Matrix.fromBlocks a b c d) := by
  rintro (i | i) (j | j) g hg
  · exact ha i j g hg
  · exact hb i j g hg
  · exact hc i j g hg
  · exact hd i j g hg

omit [TopologicalSpace X] in
theorem turn_controlled
    {z : ι → X} {a : Matrix ι ι (Ell1 G R)} (ha : Ctrl z a) :
    Ctrl (Sum.elim z z) (Spec.turn a) := by
  unfold Spec.turn Spec.upper Spec.lower
  exact ((duplicate_controlled (Ctrl.one _) ha.neg (Ctrl.zero _) (Ctrl.one _)).mul
    (duplicate_controlled (Ctrl.one _) (Ctrl.zero _) ha (Ctrl.one _))).mul
    (duplicate_controlled (Ctrl.one _) ha.neg (Ctrl.zero _) (Ctrl.one _))

omit [TopologicalSpace X] in
theorem difference_controlled
    {z : ι → X} {a b : Matrix ι ι (Ell1 G R)} (ha : Ctrl z a) (hb : Ctrl z b) :
    Ctrl (Sum.elim z z) (TopK.difference a b) := by
  have hc : Ctrl z (1 - b) := (Ctrl.one _).sub hb
  exact ((turn_controlled hc).mul (ha.fromBlocks hc)).mul (turn_controlled hc.neg)

omit [TopologicalSpace X] in
theorem product_controlled {z : ι ⊕ ι → X} (v : Euclid (B 𝕜)) (p : Proj (Ell1 G R) ι)
    (hp : Ctrl z p.val) :
    Ctrl (fun i : Next 𝕜 ι => z i.1) (TopK.product v p) :=
  (hp.skron _).add (((Ctrl.one _).sub hp).skron _)

omit [TopologicalSpace X] in
theorem bott_controlled {z : ι ⊕ ι → X} (v : Euclid (B 𝕜)) (p : Proj (Ell1 G R) ι)
    (hp : Ctrl z p.val) :
    Ctrl (Sum.elim (fun i : Next 𝕜 ι => z i.1) (fun i => z i.1))
      (TopK.bott v p).val :=
  difference_controlled (product_controlled v p hp)
    (product_controlled v (reference _ _) (reference_controlled _))

def bottPositioned (v : Euclid (B 𝕜)) (p : Positioned (G := G) X R (ι ⊕ ι)) :
    Positioned (G := G) X R ((Next 𝕜 ι ⊕ Next 𝕜 ι) ⊕ (Next 𝕜 ι ⊕ Next 𝕜 ι)) := by
  let inheritPosition (i : Next 𝕜 ι) := p.val.1 i.1
  let z := Sum.elim inheritPosition inheritPosition
  let e := interleave (Next 𝕜 ι) (Next 𝕜 ι)
  refine ⟨((Sum.elim z z) ∘ e, TopK.structureMap v (forget p)), ?_⟩
  exact ((bott_controlled v (forget p) p.property).fromBlocks (reference_controlled z)).reindex e.symm

theorem continuous_bottPositioned :
    Continuous fun w : Euclid (B 𝕜) × Positioned (G := G) X R (ι ⊕ ι) =>
      bottPositioned w.1 w.2 := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ (TopK.continuous_structure.comp
    (continuous_fst.prodMk (continuous_forget.comp continuous_snd)))
  apply continuous_pi
  intro i
  let index : ι ⊕ ι := (Sum.elim (fun i => i) (fun i => i) (Sum.elim (fun i => i) (fun i => i)
    (interleave (Next 𝕜 ι) (Next 𝕜 ι) i)) : Next 𝕜 ι).1
  refine ((continuous_apply index).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).congr fun w => ?_
  change w.2.val.1 index = (bottPositioned w.1 w.2).val.1 i
  dsimp only [index, bottPositioned, Function.comp_apply]
  rcases interleave (Next 𝕜 ι) (Next 𝕜 ι) i with (k | k) <;>
    rcases k with (k | k) <;> rfl

def bott (v : Euclid (B 𝕜)) (p : Projections G X R ι) :
    Projections G X R (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  Quotient.liftOn p (fun r => Quotient.mk _ (bottPositioned v r)) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    exact Quotient.sound (Or.inr
      ⟨by change TopK.structureMap v (forget p) = _; rw [hp, TopK.structure_base],
       by change TopK.structureMap v (forget q) = _; rw [hq, TopK.structure_base]⟩)

theorem continuous_bott :
    Continuous fun w : Euclid (B 𝕜) × Projections G X R ι => bott w.1 w.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact continuous_quotient_mk'.comp continuous_bottPositioned

theorem bott_base (x : X) (v : Euclid (B 𝕜)) :
    bott v (basepoint x : Projections G X R ι) = basepoint x :=
  mk_eq_basepoint x _ (TopK.structure_base v)

theorem bott_outer (x : X) {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (p : Projections G X R ι) :
    bott v p = basepoint x := by
  induction p using Quotient.inductionOn with
  | _ p => exact mk_eq_basepoint x _ (TopK.structure_outer hv _)

@[simp] theorem unposition_bott (v : Euclid (B 𝕜)) (p : Projections G X R ι) :
    unposition (bott v p) = TopK.structureMap v (unposition p) := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

end Bost.CoefficientAssembly
