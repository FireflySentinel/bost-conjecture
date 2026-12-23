module

public import Bost.Amenable.HigsonKasparovCrossedLift

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

theorem exists_unitCut {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {K : Set Y} (hK : IsCompact K) :
    ∃ f : C_c(Y, ℝ), (∀ x, 0 ≤ f x) ∧ ∀ x ∈ K, f x = 1 := by
  obtain ⟨g, h1, hc, _, h01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK
    isOpen_univ (subset_univ K)
  exact ⟨⟨g, hc⟩, fun x => (h01 x).1, fun x hx => h1 hx⟩

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V
local notation "α" => P.obj.alg.action
local notation "αC" => E.normContinuousEndomorphismAction
local notation "val" => E.normContinuousEndomorphism

omit [IsTopologicalGroup G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant] in
theorem core_independent (c : Cutoff μ P) {k k' : C_c(P.space, ℝ)} {y : A}
    (hk : Supported k y) (hk' : Supported k' y) (g : G) : core c k y g = core c k' y g := by
  have h (l m : C_c(P.space, ℝ)) (hm : Supported m y) :
      core c l y g = central P (weightCut c l g * translateCut P g m) * α g⁻¹ y := by
    have h1 : α g⁻¹ y = central P (translateCut P g m) * α g⁻¹ y := by
      conv_lhs => rw [← hm]
      rw [map_mul, action_central, inv_inv]
    rw [core, ← central_mul, mul_assoc, ← h1]
  rw [h k k' hk', h k' k hk]
  have h2 : weightCut c k g * translateCut P g k' = weightCut c k' g * translateCut P g k := by
    ext x
    change c.weight x * k (g • x) * k' (g • x) = c.weight x * k' (g • x) * k (g • x)
    ring
  rw [h2]

variable (c : Cutoff μ P) (τ : ExtensionLift P E)

omit [μ.IsMulLeftInvariant] in
theorem averaged_independent {f f' k k' : C_c(P.space, ℝ)} (hf : ∀ x, 0 ≤ f x)
    (hf' : ∀ x, 0 ≤ f' x) (hfk : ∀ x, f x * k x = k x) (hfk' : ∀ x, f' x * k' x = k' x) {y : A}
    (hk : Supported k y) (hk' : Supported k' y) : averaged c f τ y = averaged c f' τ y := by
  rw [averaged_eq_core c τ f k hf hfk hk, averaged_eq_core c τ f' k' hf' hfk' hk']
  congr 1
  funext g
  rw [core_independent c hk hk']

theorem translate_averaged_supported {f k : C_c(P.space, ℝ)} (hf : ∀ x, 0 ≤ f x)
    (hfk : ∀ x, f x * k x = k x) {y : A} (g : G) (hk : Supported k y)
    (hk' : Supported (translateCut P g⁻¹ k) y) :
    αC g⁻¹ (averaged c f τ y) = averaged c f τ (α g⁻¹ y) := by
  obtain ⟨F, hF, hF1⟩ := exists_unitCut (translateCut P g⁻¹ k).hasCompactSupport
  have hFk : ∀ x, F x * translateCut P g⁻¹ k x = translateCut P g⁻¹ k x := by
    intro x
    by_cases hx : x ∈ tsupport (translateCut P g⁻¹ k)
    · rw [hF1 x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hs : Supported k (α g⁻¹ y) := by
    have h := congrArg (α g⁻¹) hk'
    rw [map_mul, action_central, inv_inv] at h
    have he : translateCut P g (translateCut P g⁻¹ k) = k := by
      ext x
      change k (g⁻¹ • g • x) = k x
      rw [inv_smul_smul]
    rwa [he] at h
  have hFg : ∀ x, translateCut P g F x * k x = k x := by
    intro x
    have h := hFk (g • x)
    change F (g • x) * k (g⁻¹ • g • x) = k (g⁻¹ • g • x) at h
    rw [inv_smul_smul] at h
    exact h
  have hFg0 : ∀ x, 0 ≤ translateCut P g F x := fun x => hF _
  have h1 : averaged c f τ y = averaged c F τ y :=
    averaged_independent c τ hf hF hfk hFk hk hk'
  have h2 : αC g⁻¹ (averaged c F τ y) = averaged c (translateCut P g F) τ (α g⁻¹ y) := by
    have h := translate_averaged c τ F g⁻¹ y
    rwa [inv_inv] at h
  have h3 : averaged c (translateCut P g F) τ (α g⁻¹ y) = averaged c f τ (α g⁻¹ y) :=
    averaged_independent c τ hFg0 hf hFg hfk hs hs
  exact (congrArg (αC g⁻¹) h1).trans (h2.trans h3)

end Bost.Amenable.HigsonKasparov.ProperExtension
