module

public import Bost.Lafforgue.Poincare.TransposeDual
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def hatDualGraph {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (D : Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p))) :
    Submodule ℂ ((ℂ × C.wLp (-s) q) × (ℂ × C.wLp (-s) q)) where
  carrier := {y | ∀ x ∈ D, C.hatPair y.2 x.1 = C.hatPair y.1 x.2}
  add_mem' := by
    intro y z hy hz x hx
    change C.hatPair (y.2 + z.2) x.1 = C.hatPair (y.1 + z.1) x.2
    rw [C.hatPair_add_left, C.hatPair_add_left, hy x hx, hz x hx]
  zero_mem' := by
    intro x hx
    change C.hatPair (0 : ℂ × C.wLp (-s) q) x.1 = C.hatPair (0 : ℂ × C.wLp (-s) q) x.2
    rw [C.hatPair_zero_left, C.hatPair_zero_left]
  smul_mem' := by
    intro a y hy x hx
    change C.hatPair (a • y.2) x.1 = C.hatPair (a • y.1) x.2
    rw [C.hatPair_smul_left, C.hatPair_smul_left, hy x hx]

theorem transpose_graph_bound_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (P : Y → X →L[ℂ] ℂ)
    (hsub : ∀ y z x, P (y - z) x = P y x - P z x)
    (hn : ∀ y x, ‖P y x‖ ≤ 2 * ‖y‖ * ‖x‖)
    (hrep : ∀ ℓ : X →L[ℂ] ℂ, ∃ y, ∀ x, ℓ x = P y x)
    (hnd : ∀ y M, (∀ x, ‖P y x‖ ≤ M * ‖x‖) → ‖y‖ ≤ M)
    (D : Submodule ℂ (X × X)) (B : X →L[ℂ] X) (Bt : Y →L[ℂ] Y)
    (hBt : ∀ y x, P (Bt y) x = P y (B x)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ x ∈ D, ∃ w ∈ D, w.1 = B x.1 ∧ ‖w.2 + B x.2‖ ≤ δ * ‖x.1‖)
    (y : Y × Y) (hy : ∀ x ∈ D, P y.2 x.1 = P y.1 x.2) :
    ∃ w : Y × Y, (∀ x ∈ D, P w.2 x.1 = P w.1 x.2) ∧ w.1 = Bt y.1 ∧
      ‖w.2 + Bt y.2‖ ≤ 2 * δ * ‖y.1‖ := by
  let L : D →ₗ[ℂ] ℂ :=
    ((P y.2).toLinearMap.comp (B.toLinearMap.comp ((LinearMap.fst ℂ X X).comp D.subtype))) +
    ((P y.1).toLinearMap.comp (B.toLinearMap.comp ((LinearMap.snd ℂ X X).comp D.subtype)))
  have hL (x : D) : L x = P y.2 (B x.1.1) + P y.1 (B x.1.2) := rfl
  let M : ℝ := 2 * δ * ‖y.1‖
  have hM : 0 ≤ M := by positivity
  let m : NNReal := Real.toNNReal M
  let S : Seminorm ℂ (X × X) := m • (normSeminorm ℂ X).comp (LinearMap.fst ℂ X X)
  have hS' (x : X × X) : S x = M * ‖x.1‖ := by
    change (m : ℝ) * ‖x.1‖ = M * ‖x.1‖
    rw [show (m : ℝ) = M from Real.coe_toNNReal _ hM]
  have hS : Continuous S := by
    change Continuous fun x => S x
    simp only [hS']
    exact continuous_const.mul continuous_fst.norm
  have hb : ∀ x : D, ‖L x‖ ≤ S x := by
    intro x
    obtain ⟨w, hw, hw1, hw2⟩ := hB x.1 x.2
    have hyw := hy w hw
    rw [hw1] at hyw
    rw [hL, hyw, ← map_add, hS']
    refine (hn y.1 _).trans ?_
    calc 2 * ‖y.1‖ * ‖w.2 + B x.1.2‖ ≤ 2 * ‖y.1‖ * (δ * ‖x.1.1‖) :=
      mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = M * ‖x.1.1‖ := by dsimp [M]; ring
  obtain ⟨g,hg, hgb⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm D L hS hb
  let ℓ : X →L[ℂ] ℂ := g.comp (ContinuousLinearMap.inl ℂ X X)
  have hℓ (x : D) : ℓ x.1.1 = L x := by
    have he : g (0, x.1.2) = 0 := by
      have h := hgb (0, x.1.2)
      rw [hS'] at h
      change ‖g (0, x.1.2)‖ ≤ M * ‖(0 : X)‖ at h
      rw [norm_zero, mul_zero] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have he' : ((x.1.1, 0) : X × X) + (0, x.1.2) = x.1 := by ext <;> simp
    have he'' := congrArg g he'
    rw [map_add, he, add_zero, hg x] at he''
    exact he''
  obtain ⟨v,hv⟩ := hrep ℓ
  have hvn : ‖v‖ ≤ M := by
    refine hnd v M fun x => ?_
    rw [← hv]
    exact (hgb (x,0)).trans_eq (hS' (x,0))
  refine ⟨(Bt y.1, v - Bt y.2), ?_, rfl, ?_⟩
  · intro x hx
    change P (v - Bt y.2) x.1 = P (Bt y.1) x.2
    rw [hsub,hBt,hBt, ← hv]
    have he := (hℓ ⟨x,hx⟩).trans (hL ⟨x,hx⟩)
    change ℓ x.1 = P y.2 (B x.1) + P y.1 (B x.2) at he
    rw [he]
    abel
  · change ‖v - Bt y.2 + Bt y.2‖ ≤ _
    rw [sub_add_cancel]
    exact hvn

theorem transpose_graph_bound {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (D : Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p)))
    (B : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ x ∈ D, ∃ w ∈ D, w.1 = B x.1 ∧ ‖w.2 + B x.2‖ ≤ δ * ‖x.1‖)
    (y : (ℂ × C.wLp (-s) q) × (ℂ × C.wLp (-s) q)) (hy : y ∈ C.hatDualGraph (q := q) D) :
    ∃ w ∈ C.hatDualGraph (q := q) D,
      w.1 = C.hatTranspose hp1 hp B y.1 ∧
      ‖w.2 + C.hatTranspose hp1 hp B y.2‖ ≤ 2 * δ * ‖y.1‖ := by
  exact transpose_graph_bound_aux (C.hatPairCLM (s := s) (p := p) (q := q))
    (C.hatPair_sub_left) (C.norm_hatPair_le) (C.exists_hatDualRep hp1 hp)
    (C.hatPair_norm_of_bound hp1 hp) D B (C.hatTranspose hp1 hp B)
    (C.hatTranspose_pair hp1 hp B) δ hδ hB y hy

end Chart

end Bost.Lafforgue
