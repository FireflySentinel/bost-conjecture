import Bost.Spec.Descend

/-!
# Assembly on the homotopy groups of the additive orbit model

In degree j the positive-dimensional groups use coordinate sets
`axis 𝕜 j (a+1)`. The geometric realization in each matrix size uses
the endpoint weights and transport groupoid coefficients of a flag
of marked orbit diagrams. The maps in the colimit are adjoining
a base summand and suspension by the real or complex Bott element.
-/

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable [BottData 𝕜] {j : ℤ}

def collapseBar (p : BarLoop 𝕜 G ι N) : Loops 𝕜 G Pt ι N := collapse (readLoop p)

omit [Fintype N] [BottData 𝕜] in
theorem collapseBar_apply (p : BarLoop 𝕜 G ι N) (x : I^N) :
    (collapseBar p x).val.2 = (Chain.simplicialHomeo (p x).val).val.1.val.2.val.1 := rfl

def orbitAssembly (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) :
    Homology 𝕜 G j →+ StablePi 𝕜 G Pt j :=
  (assembly 𝕜 G j).comp Homology.equivalence.toAddMonoidHom

theorem orbitAssembly_loop (a : ℕ) (p : BarLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    orbitAssembly 𝕜 G j (Homology.inj a (barMark p)) =
      incl (a+1) (Stage.ofLoop (collapseBar p)).cls := by
  rw [orbitAssembly,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Homology.equiv_loop,assembly_loop]
  rfl

theorem orbitAssembly_ext {A : Type*} [AddCommGroup A] {f g : Homology 𝕜 G j →+ A}
    (h : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : BarLoop 𝕜 G ι (axis 𝕜 j (a+1))),
      f (Homology.inj a (barMark p)) = g (Homology.inj a (barMark p))) : f = g := by
  apply Homology.hom_ext
  intro a ι _ _ x
  induction x using Quotient.inductionOn with
  | _ p => exact h a p

theorem axis_card (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) (a : ℕ) :
    Fintype.card (axis 𝕜 j a) = (j + (bdim 𝕜 : ℤ) * |j|).toNat + bdim 𝕜 * a := by
  induction a with
  | zero =>
    change Fintype.card (Fin _) = _
    simp
  | succ a ih =>
    change Fintype.card (axis 𝕜 j a ⊕ B 𝕜) = _
    rw [Fintype.card_sum,ih,Nat.mul_succ,← add_assoc]
    simp [B,bdim]

theorem orbitAssembly_bijective_of_transfer (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (G : Type*) [Group G] (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) (j : ℤ) :
    Function.Bijective (orbitAssembly 𝕜 G j) :=
  (assembly_bijective_of_transfer 𝕜 G hT j).comp Homology.equivalence.bijective

theorem bost_of_transfer (G : Type*) [Group G]
    (hT : ∀ (H : Subgroup G) (L : WordLen H), TransferStatement L) (j : ℤ) :
    Function.Bijective (orbitAssembly ℂ G j) ∧ Function.Bijective (orbitAssembly ℝ G j) :=
  ⟨orbitAssembly_bijective_of_transfer ℂ G hT j,orbitAssembly_bijective_of_transfer ℝ G hT j⟩

end Bost.Spec
