module

public import Bost.RealComplex.NonUnitalMap
public import Bost.Analytic.RelativeIdealK
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop WithLp

namespace Bost.RealComplex

variable (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V] [IsScalarTower ℂ V V]
    [SMulCommClass ℂ V V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ V V]
    [SMulCommClass ℝ V V]

variable [CompleteSpace V] (j : ℤ)

attribute [local irreducible] kEquiv Bost.TopK.map

theorem nonUnitalMap_injective : Function.Injective (nonUnitalMap V j) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
  have h₀ : map (inc V) j x.val = 0 := by
    have h := congrArg Subtype.val hx
    rw [nonUnitalMap_val, ZeroMemClass.coe_zero] at h
    exact (kEquiv j).injective (h.trans (map_zero (kEquiv j)).symm)
  obtain ⟨b, u, hu, hux⟩ := relativeK_normalized_family (j := j) (scalarQuotient ℝ («I» := V))
    (scalarSection ℝ («I» := V)) (scalarQuotient_section ℝ) x.val (AddMonoidHom.mem_ker.mp x.property)
  rw [← hux, map_classOf, ← classAt_family b (onFamily (inc V) u)] at h₀
  obtain ⟨n, hn⟩ := null_of_real (D := BanachUnitization ℂ V) (onCubes (inc V) u) h₀
  have he : Cubes.right (Fin n) (onCubes (inc V) u) =
      onCubes (inc V) (Cubes.right (Fin n) u) :=
    GenLoop.ext _ _ fun y => by
      change blockSum (onProj (inc V) (u y)) (reference _ (Fin n)) =
        onProj (inc V) (blockSum (u y) (reference _ (Fin n)))
      rw [onBlockSum, onProj_ref]
  rw [he] at hn
  have hr : IsNormalized (scalarQuotient ℝ («I» := V)) (Cubes.right (Fin n) u) := fun y => by
    change onProj _ (blockSum (u y) (reference _ (Fin n))) = _
    rw [onBlockSum, hu y, onProj_ref, blockSum_ref]
  have h₁ := liftNormalized_null (scalarQuotient ℝ («I» := V)) (augC V) (inc V) incQ
    (aug_square V) (incHom_isometry V).isEmbedding (aug_lift V) (secC V) (aug_section V)
    (Cubes.right (Fin n) u) hr hn
  have h₂ : Bost.KTheory.StablyNull u := Bost.KTheory.stablyNull_of_expands
    ((Cubes.Expands.right_block u).trans (Cubes.Expands.right_block _)) h₁
  rw [← hux, ← classAt_family b u]
  exact Bost.KTheory.classAt_zero_of_stablyNull (𝕜 := ℝ) u h₂

end Bost.RealComplex
