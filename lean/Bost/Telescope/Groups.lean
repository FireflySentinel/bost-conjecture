import Bost.Telescope.Compatible

/-! # A sequence of ordinary homotopy groups -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]

instance nontrivialAxis (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (j : ℤ) (a : ℕ) : Nontrivial (axis 𝕜 j (a+1)) := by
  change Nontrivial (axis 𝕜 j a ⊕ (Fin (BottData.d 𝕜) ⊕ Unit))
  exact ⟨⟨.inr (.inl 0),.inr (.inr ()),by simp⟩⟩

/-- The homotopy group of the balanced product at level `a`. -/
abbrev GroupAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :=
  Additive (HomotopyGroup (axis 𝕜 j (a+1)) (Coend 𝕜 G X (Width 𝕜 a)) (unitAt 𝕜 G X (Width 𝕜 a)))

def element (a : ℕ) (p : CubeAt 𝕜 G X j a) : GroupAt 𝕜 G X j a :=
  Additive.ofMul (cls p)

theorem element_surj (a : ℕ) (x : GroupAt 𝕜 G X j a) : ∃ p, x = element a p := by
  obtain ⟨p,h⟩ := Quotient.exists_rep x.toMul
  exact ⟨p,congrArg Additive.ofMul h.symm⟩

theorem element_hom (a : ℕ) {p q : CubeAt 𝕜 G X j a} (h : GenLoop.Homotopic p q) :
    element a p = element a q := congrArg Additive.ofMul (Quotient.sound h)

variable [NeZero (BottData.d 𝕜)]

theorem element_add (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : CubeAt 𝕜 G X j a) :
    element a (transAt i p q) = element a p + element a q := by
  rw [add_comm (element a p) (element a q)]
  exact congrArg Additive.ofMul (show cls (transAt i p q) = cls q * cls p from
    (HomotopyGroup.mul_spec (i:=i)).symm)

def liftAt (a : ℕ) (v : CubeAt 𝕜 G X j a → A)
    (hv : ∀ {p q}, GenLoop.Homotopic p q → v p = v q)
    (ha : ∀ (i : axis 𝕜 j (a+1)) p q, v (transAt i p q) = v p + v q) :
    GroupAt 𝕜 G X j a →+ A :=
  AddMonoidHom.mk' (fun x => Quotient.lift v (fun _ _ h => hv h) x.toMul) (by
    intro x y
    obtain ⟨p,rfl⟩ := element_surj a x
    obtain ⟨q,rfl⟩ := element_surj a y
    let i := Classical.arbitrary (axis 𝕜 j (a+1))
    rw [← element_add a i p q]
    exact ha i p q)

omit [NeZero (BottData.d 𝕜)] in
theorem advance_hom (a : ℕ) {p q : CubeAt 𝕜 G X j a} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (advance p) (advance q) :=
  right_hom (susp_hom h)

omit [NeZero (BottData.d 𝕜)] in
theorem advance_trans (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : CubeAt 𝕜 G X j a) :
    advance (transAt i p q) =
      transAt (N:=axis 𝕜 j (a+2)) (.inl i) (advance p) (advance q) := by
  unfold advance
  rw [suspend_concat]
  exact right_trans (N:=axis 𝕜 j (a+2)) (.inl i) (susp p) (susp q)

/-- The homomorphism of homotopy groups given by the structure map. -/
def step (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) (a : ℕ) :
    GroupAt 𝕜 G X j a →+ GroupAt 𝕜 G X j (a+1) :=
  liftAt a (fun p => element (a+1) (advance p)) (fun h => element_hom _ (advance_hom a h))
    (fun i p q => by rw [advance_trans]; exact element_add (a+1) _ _ _)

theorem step_element (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    step 𝕜 G X j a (element a p) = element (a+1) (advance p) := rfl

end Bost.Telescope
