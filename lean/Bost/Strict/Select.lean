module

public import Bost.Strict.Silent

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

abbrev Model (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type)
    [Fintype ι] [DecidableEq ι] :=
  {p : Mat 𝕜 G (Slots ι) // p*p=p ∧
    {a : DL.Arrow G (Slots ι) | (p - base ι (Ell1 G 𝕜)) a.1 a.2.2 a.2.1 ≠ 0}.Finite}

def toModel (y : Y 𝕜 G ι) : Model 𝕜 G ι :=
  ⟨y.val.2,y.property.1,(DL.diagram_finite y.val.1).subset fun _ h =>
    (y.property.2.sub (ctrl_base _)) _ _ _ h⟩

namespace Model

def vanish (a : DL.Arrow G (Slots ι)) : Set (Mat 𝕜 G (Slots ι)) :=
  {p | p a.1 a.2.2 a.2.1 = 0}

def size (p : Model 𝕜 G ι) (a : DL.Arrow G (Slots ι)) :=
  ‖(p.val - base ι (Ell1 G 𝕜)) a.1 a.2.2 a.2.1‖

def near (p : Model 𝕜 G ι) : Set (Mat 𝕜 G (Slots ι)) :=
  {b | DL.Small p.val (b + base ι (Ell1 G 𝕜))}

theorem near_convex (p : Model 𝕜 G ι) : Convex ℝ (near p) := by
  intro x hx y hy r s hr hs he
  change DL.Small p.val (r • x + s • y + base ι (Ell1 G 𝕜))
  have eq : r • x + s • y + base ι (Ell1 G 𝕜) =
      r • (x + base ι (Ell1 G 𝕜)) + s • (y + base ι (Ell1 G 𝕜)) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]
  rw [eq]
  exact DL.small_convex p.val (show DL.Small p.val (x + base ι (Ell1 G 𝕜)) from hx)
    (show DL.Small p.val (y + base ι (Ell1 G 𝕜)) from hy) hr hs he

theorem cont_size (a : DL.Arrow G (Slots ι)) :
    Continuous fun p : Model 𝕜 G ι => p.size a :=
  ((Ell1.continuous_eval _).comp ((continuous_subtype_val.sub continuous_const).matrix_elem _ _)).norm

structure Selection (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type)
    [Fintype ι] [DecidableEq ι] where
  b : C(Model 𝕜 G ι,Mat 𝕜 G (Slots ι))
  δ : C(Model 𝕜 G ι,ℝ)
  pos : ∀ p, 0 < δ p
  close : ∀ p, b p ∈ near p
  bound : ∀ p a, b p ∉ vanish a → δ p ≤ p.size a

theorem selection : Nonempty (Selection 𝕜 G ι) := by
  have hc : Continuous fun p : Model 𝕜 G ι => p.val := continuous_subtype_val
  obtain ⟨d,b,hb⟩ := DL.select_with_clearance (vanish (𝕜 := 𝕜)) size
    (near (𝕜 := 𝕜) (G := G) (ι := ι)) (by
      intro a x hx y hy r s _ _ _
      simp only [vanish,Set.mem_ofPred_eq] at *
      simp [hx,hy]) near_convex cont_size (by
        intro p
        refine ⟨p.val - base ι (Ell1 G 𝕜),?_,p.property.2,fun a h => norm_pos_iff.mpr h⟩
        filter_upwards [DL.near_self hc p] with y hy
        change DL.Small y.val (p.val - base ι (Ell1 G 𝕜) + base ι (Ell1 G 𝕜))
        rwa [sub_add_cancel])
  exact ⟨⟨b,d,fun p => (hb p).1,fun p => (hb p).2.2.1,fun p => (hb p).2.2.2⟩⟩

end Model
end Bost.Strict
