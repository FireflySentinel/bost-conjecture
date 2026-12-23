module

public import Bost.Statement.Transfer
public import Bost.Analytic.WeightedAction

@[expose] public section

noncomputable section
open Topology

namespace Bost.Graph

variable {G X : Type*} [Group G] [MulAction G X] {Γ : SimpleGraph X}

theorem graph_dist_smul_le (hΓ : Γ.Connected)
    (hadj : ∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) (g : G) (x y : X) :
    Γ.dist (g • x) (g • y) ≤ Γ.dist x y := by
  obtain ⟨w, hw⟩ := hΓ.exists_walk_length_eq_dist x y
  let φ : Γ →g Γ := ⟨fun x => g • x, fun h => (hadj g _ _).2 h⟩
  calc Γ.dist (g • x) (g • y) ≤ (w.map φ).length := SimpleGraph.dist_le _
    _ = Γ.dist x y := by rw [SimpleGraph.Walk.length_map, hw]

theorem graph_dist_smul (hΓ : Γ.Connected)
    (hadj : ∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) (g : G) (x y : X) :
    Γ.dist (g • x) (g • y) = Γ.dist x y :=
  le_antisymm (graph_dist_smul_le hΓ hadj g x y)
    (by simpa using graph_dist_smul_le hΓ hadj g⁻¹ (g • x) (g • y))

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem eventually_smul_eq (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) (o : X)
    (g₀ : G) : ∀ᶠ g in 𝓝 g₀, g • o = g₀ • o := by
  have hU : IsOpen ((fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer G o : Set G)) :=
    (hX o).preimage (continuous_const.mul continuous_id)
  filter_upwards [hU.mem_nhds (by simp)] with g hg
  have h : (g₀⁻¹ * g) • o = o := hg
  rwa [mul_smul, inv_smul_eq_iff] at h

def graphLengthFn (Γ : SimpleGraph X) (o : X)
    (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) (hΓ : Γ.Connected)
    (hadj : ∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) :
    Analytic.ContinuousLength G where
  toFun g := Statement.graphLength Γ o g
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun g₀ => ?_
    have h : (fun _ : G => Statement.graphLength Γ o g₀) =ᶠ[𝓝 g₀]
        fun g => Statement.graphLength Γ o g :=
      (eventually_smul_eq hX o g₀).mono fun g hg => by simp only [Statement.graphLength, hg]
    exact continuousAt_const.congr h
  nonneg _ := Nat.cast_nonneg _
  one := by simp [Statement.graphLength]
  inv g := by
    simp only [Statement.graphLength]
    rw [← graph_dist_smul hΓ hadj g o (g⁻¹ • o), smul_inv_smul, SimpleGraph.dist_comm]
  mul_le g h := by
    simp only [Statement.graphLength]
    have h1 := hΓ.dist_triangle (u := o) (v := g • o) (w := (g * h) • o)
    rw [mul_smul, graph_dist_smul hΓ hadj g o (h • o)] at h1
    rw [mul_smul]
    exact_mod_cast h1

end Bost.Graph
