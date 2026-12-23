module

public import Bost.Amenable.Asymptotic.Equivalence
public import Bost.Amenable.Asymptotic.CentralLift
public import Bost.Amenable.Asymptotic.MollifiedRepresentative
public import Bost.Amenable.Asymptotic.QuotientRange

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction MeasureTheory MeasureTheory.Measure

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {G C M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [NonUnitalCStarAlgebra C] [CStarAlgebra M]
  (γ : IsometricAction ℂ G C) [γ.StronglyContinuous] (γM : IsometricAction ℂ G M)
  [γM.PreservesStar] (ι : C →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι)
  (hγ : ∀ g c, γM g (ι c) = ι (γ g c))

local notation "T" => Set.Ici (1 : ℝ)

include hι hγ in
theorem exists_continuous_representative (hideal : ∀ (m : M) (c : C), ∃ c' : C, ι c' = m * ι c)
    (Fa : T →ᵇ C)
    (horbit : ∀ ε > (0 : ℝ), ∀ᶠ g in 𝓝 (1 : G), ∀ᶠ t in atTop, ‖γ g (Fa t) - Fa t‖ ≤ ε) :
    ∃ Z : contFns γM, (∀ t, Z.val t ∈ range ι) ∧
      Tendsto (fun t => Z.val t - ι (Fa t)) atTop (𝓝 0) := by
  have hιn (c : C) : ‖ι c‖ = ‖c‖ := NonUnitalStarAlgHom.norm_map ι hι c
  have hιi : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hιn
  have hrange : IsClosed (range ι) := hιi.isClosedEmbedding.isClosed_range
  let τ := trivialUnitAction M
  have hc (Y : T →ᵇ M) : Y ∈ contFns τ :=
    show Continuous fun g : PUnit.{1} => translateFun τ g Y from continuous_of_discreteTopology
  let K := vanishing τ
  let I' := vanishing γM
  let y : contFns τ := ⟨Fa.comp ι hιi.lipschitzWith, hc _⟩
  let inc : contFns γM →⋆ₐ[ℂ] contFns τ :=
    { toFun := fun Z => ⟨Z.val, hc _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  have hinc (Z : contFns γM) : inc Z ∈ K.ideal ↔ Z ∈ I'.ideal := by
    rw [mem_vanishing, mem_vanishing]
    exact Iff.rfl
  have hS : IsClosed (I'.quotientStarHom '' (idealFns γM ι : Set (contFns γM))) :=
    isClosed_idealImage γM ι hideal hrange
  obtain ⟨Z, hZ, he⟩ := exists_mem_of_quotient_approximation I' K inc hinc _ hS
    (K.quotientStarHom y) fun ε hε => by
      obtain ⟨W, hWι, hW⟩ := exists_mollified_representative γ γM ι hι hγ Fa horbit (half_pos hε)
      refine ⟨W, hWι, ?_⟩
      rw [← map_sub]
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hW
      let t₁ : T → T := fun t => max t t₀
      let V : contFns τ := ⟨(y - inc W).val.compContinuous
        ⟨t₁, continuous_id.max continuous_const⟩, hc _⟩
      have hV : K.quotientStarHom V = K.quotientStarHom (y - inc W) := by
        rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero, mem_vanishing]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop t₀] with t ht
        change 0 = (y - inc W).val (max t t₀) - (y - inc W).val t
        rw [max_eq_left ht, sub_self]
      rw [← hV]
      refine ((K.quotientMap_norm_le V).trans
        ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun t => ?_)).trans_lt
        (half_lt_self hε)
      change ‖ι (Fa (max t t₀)) - W.val (max t t₀)‖ ≤ ε / 2
      rw [norm_sub_rev]
      exact ht₀ _ (le_max_right _ _)
  refine ⟨Z, hZ, ?_⟩
  rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero, mem_vanishing] at he
  exact he

end Bost.Asymptotic
