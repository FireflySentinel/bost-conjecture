module

public import Bost.Amenable.Asymptotic.Extension
public import Definitions.Statement.Algebra

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (B₁ B₂ : GAlgebra.{u} ℂ G)
  {M₁ M₂ : Type*} [CStarAlgebra M₁] [CStarAlgebra M₂]
  (ι₁ : B₁.carrier →⋆ₙₐ[ℂ] M₁) (ι₂ : B₂.carrier →⋆ₙₐ[ℂ] M₂)
  (ρ : B₁.carrier →⋆ₙₐ[ℂ] B₂.carrier) (op : M₁ →⋆ₐ[ℂ] M₂)
  (hcomm : ∀ k, ι₂ (ρ k) = op (ι₁ k))

include hcomm

theorem exists_restrictedUnit (hop : Continuous op) (hρn : ∀ k, ‖ρ k‖ ≤ ‖k‖)
    (hρg : ∀ g k, ρ (B₁.action g k) = B₂.action g (ρ k))
    {S₁ : Set M₁} {S₂ : Set M₂} (hS : ∀ x ∈ S₂, ∃ y ∈ S₁, op y = x)
    (w : QuasicentralUnit B₁.action ι₁ S₁)
    (happ : ∀ k : B₂.carrier, Tendsto (fun t => ρ (w.unit t) * k - k) atTop (𝓝 0)) :
    ∃ w₀ : QuasicentralUnit B₂.action ι₂ S₂, ∀ t, w₀.unit t = ρ (w.unit t) := by
  have hρc : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun k =>
    (hρn k).trans_eq (one_mul _).symm
  refine ⟨{ unit := fun t => ρ (w.unit t)
            continuous_unit := hρc.comp w.continuous_unit
            positive := fun t => ?_
            norm_le_one := fun t => (hρn _).trans (w.norm_le_one t)
            approximate := happ
            central := fun x hx => ?_
            invariant := fun K hK => ?_ }, fun _ => rfl⟩
  · obtain ⟨b, hb⟩ := w.positive t
    exact ⟨ρ b, by rw [hb, map_mul, map_star]⟩
  · obtain ⟨y, hy, rfl⟩ := hS x hx
    have h := (hop.tendsto 0).comp (w.central y hy)
    rw [map_zero] at h
    refine h.congr fun t => ?_
    change op (ι₁ (w.unit t) * y - y * ι₁ (w.unit t)) = _
    rw [map_sub, map_mul, map_mul, ← hcomm]
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w.invariant K hK) ε hε] with t ht g hg
    have h := ht g hg
    rw [dist_zero_left] at h ⊢
    rw [← hρg, ← map_sub]
    exact (hρn _).trans_lt h

omit [TopologicalSpace G] in
include hcomm in
theorem tendsto_restrictedCentral (hop : Continuous op) {x : Set.Ici (1 : ℝ) → B₁.carrier}
    {w : Set.Ici (1 : ℝ) → B₁.carrier} (hw : ∀ t, IsSelfAdjoint (w t)) {p : M₁}
    (f : C₀(openCube 1, ℂ))
    (h : Tendsto (fun t => ι₁ (x t) - cfc (extendZero cubeCoordinate f) (ι₁ (w t)) * p)
      atTop (𝓝 0)) :
    Tendsto (fun t => ι₂ (ρ (x t)) - cfc (extendZero cubeCoordinate f) (ι₂ (ρ (w t))) * op p)
      atTop (𝓝 0) := by
  have h' := (hop.tendsto 0).comp h
  rw [map_zero] at h'
  refine h'.congr fun t => ?_
  have hs : IsSelfAdjoint (ι₁ (w t)) := (hw t).map ι₁
  have : IsStarNormal (ι₁ (w t)) := hs.isStarNormal
  have hs' : IsStarNormal (op (ι₁ (w t))) := (hs.map op).isStarNormal
  have hcfc := StarAlgHom.map_cfc (S := ℂ) op (extendZero cubeCoordinate f) (ι₁ (w t))
    (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f).continuousOn
    hop inferInstance hs'
  change op (ι₁ (x t) - cfc (extendZero cubeCoordinate f) (ι₁ (w t)) * p) = _
  rw [map_sub, map_mul, hcfc, ← hcomm, ← hcomm]

end Bost.Asymptotic
