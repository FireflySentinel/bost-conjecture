import Bost.Coeff.Colimit
import Bost.Strict
import Bost.Proper.Homotopy

/-! # The basepoint of the balanced orbit quotient -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

instance : Nonempty (EFin G) := ⟨Center.pt⟩
/-- The vertex 1 of the simplex on G. -/
instance : Nonempty (Proper.Simplex G) :=
  ⟨⟨fun g => if g = 1 then 1 else 0,fun g => by
      change (0 : ℝ) ≤ if g = 1 then 1 else 0
      split <;> norm_num,
    (Set.finite_singleton 1).subset fun g hg => by
      by_contra h
      exact hg (ite_eq_right h),
    (finsum_eq_single _ 1 fun _ h => ite_eq_right h).trans (ite_eq_left rfl)⟩⟩

/-- The free orbit `G`. -/
def regular (G : Type*) [Group G] : Orbit G where
  T := G
  trans x y := ⟨x*y⁻¹,by change x = x*y⁻¹*y; rw [inv_mul_cancel_right]⟩

/-- An equivariant map from the free orbit to `X`. -/
def zeroWeight (G : Type*) [Group G] (X : Type*) [MulAction G X] [Nonempty X] :
    Weight (regular G) X :=
  ⟨fun t => (show G from t) • (Classical.arbitrary X),fun g t => mul_smul g (show G from t) _⟩

/-- The base point of the balanced product. -/
def unitAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [MulAction G X] [Nonempty X] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Coend 𝕜 G X ι :=
  cell (zeroWeight G X) (Coeff.baseR 𝕜 G (show (regular G).T from (1:G)) ι)

omit [TopologicalSpace X] in
theorem cell_unit {O : Orbit G} (v : Weight O X) {p : Reduced 𝕜 G O.T ι}
    (hp : matrix p = base ι _) : cell v p = unitAt _ _ _ _ :=
  Quot.sound (Rel.pt ⟨O,v,p⟩ _ hp rfl)

omit [BottData 𝕜] [TopologicalSpace X] [Nonempty X] in
theorem cell_eq (x : Coend 𝕜 G X ι) : ∃ (O : Orbit G) (v : Weight O X) (p : Reduced 𝕜 G O.T ι),
    x = cell v p := by
  induction x using Quot.inductionOn with | _ a => exact ⟨_,a.2.1,a.2.2,rfl⟩

theorem unit_norm : unitAt 𝕜 G (EFin G) ι = unitC := by
  obtain ⟨O,v,p,e⟩ := cell_eq (unitC (𝕜:=𝕜) (G:=G) (ι:=ι))
  have h : matrix p = base ι _ := by
    rw [← cell_point v p,← e,point_unit]
    rfl
  exact (e.trans (cell_unit v h)).symm

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem unit_arrow (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    induce f hf (unitAt 𝕜 G X ι) = unitAt 𝕜 G Y ι :=
  cell_unit (Weight.send f hf (zeroWeight G X))
    (p:=Coeff.baseR 𝕜 G (show (regular G).T from (1:G)) ι) rfl

theorem unit_pt : pointEquiv (unitAt 𝕜 G Pt ι) = origin _ _ _ _ := rfl

end Bost.OrHom
