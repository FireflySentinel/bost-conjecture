module

public import Bost.Amenable.HigsonKasparovAverageSupported
public import Bost.Amenable.HigsonKasparovDamping

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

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

structure Root (P : ProperSupportedObject.{u,v} G) where
  element : P.obj.alg.carrier
  selfAdjoint : star element = element
  norm_le : ‖element‖ ≤ 1
  cut : C_c(P.space, ℝ)
  supported : Supported cut element

variable (c : Cutoff μ P) (τ : ExtensionLift P E)

omit [μ.IsMulLeftInvariant] in
theorem averaged_square (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (f : C_c(P.space, ℝ))
    (d : A) (y : V) :
    IsHSq (E.hilbert.inner y ((val (averaged c f τ (star d * d))).val y)) := by
  obtain ⟨b, hb⟩ := averaged_positive c τ hD f 1 (fun _ => d) (fun _ => y)
  exact ⟨b, by simpa only [Fin.sum_univ_one] using hb⟩

def compactTwoSided : TwoSidedIdeal C :=
  TwoSidedIdeal.mk' (compactPart E : Set C) (compactPart E).zero_mem
    (fun h h' => (compactPart E).add_mem h h') (fun h => (compactPart E).neg_mem h)
    (fun {x _} h => compactPart_mul_left E x h) (fun {_ y} h => compactPart_mul_right E y h)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem mem_compactTwoSided (T : C) : T ∈ compactTwoSided (E := E) ↔ T ∈ compactPart E :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ T

def compactStarIdeal : OAI.Pureness.ClosedStarIdeal C where
  ideal := compactTwoSided
  star_mem := fun {a} h => (mem_compactTwoSided _).mpr
    (compactPart_star E ((mem_compactTwoSided a).mp h))
  isClosed := by
    have h : (compactTwoSided (E := E) : Set C) = compactPart E :=
      Set.ext fun a => mem_compactTwoSided a
    rw [h]
    exact isClosed_compactPart E

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem mem_compactStarIdeal (T : C) : T ∈ (compactStarIdeal (E := E)).ideal ↔ T ∈ compactPart E :=
  mem_compactTwoSided T

end Bost.Amenable.HigsonKasparov.ProperExtension
