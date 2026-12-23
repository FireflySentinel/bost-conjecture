module

public import Bost.CoefficientAssembly.CrossedCompactReduction
public import Bost.CoefficientAssembly.IteratedPairs
public import Bost.Graded.Localization.TransferCube

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

open TopK CrossedProduct GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G A : Type} [Group G] [NormedRing A] [CompleteSpace A] [NormOneClass A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A]

theorem crossedAssembly_surjective (α : IsometricAction 𝕜 G A) (j : ℤ) :
    Function.Surjective (crossedAssembly α j) := by
  intro y
  obtain ⟨a, p, rfl⟩ := TopK.exists_family y
  obtain ⟨d⟩ := exists_cubeApproximation p
  let H := d.subgroup
  let β := α.restrict H.subtype
  let N := axis 𝕜 j (a + 1)
  let x₀ : N → I := fun _ => 0
  have hx₀ : x₀ ∈ Cube.boundary N := ⟨Sum.inr (Sum.inr ()), Or.inl rfl⟩
  let v := approximationCube d
  have hbase : d.family x₀ = (reference _ (Telescope.Width 𝕜 a)).val :=
    congrArg Subtype.val (v.property x₀ hx₀)
  have hboundary : ∀ x ∈ Cube.boundary N, d.family x = d.family x₀ := fun x hx =>
    (congrArg Subtype.val (v.property x hx)).trans hbase.symm
  obtain ⟨B, m, K, ε, T, hfamily, hloc, _, _⟩ := An.crossedLocalizedFamily d.length
    d.exponent_pos β d.continuous_family d.idempotent_family d.exponentialMoment
  let atOne : (N → I) → I × (N → I) := fun x => (1, x)
  have hOne : Continuous atOne := continuous_const.prodMk continuous_id
  let V : C(N → I, Idempotent (CrossedProduct β) (T.S ×
      (Telescope.Width 𝕜 a ⊕ Telescope.Width 𝕜 a))) :=
    ⟨(fun w : I × (N → I) => CrossedFamilyTransfer.fixed β hfamily w.1 w.2) ∘ atOne,
      (CrossedFamilyTransfer.continuous_fixed β hfamily).comp hOne⟩
  let q := fun x => (V x).val
  let raw := fun x => (T.crossedEval β.restrictScalarsReal 1
    ((d.family x).map (realRingEquiv β))).map (realRingEquiv β).symm
  have hloc' : CrossedLocalization β m (fun i => T.z i.1) q raw := hloc
  have hqb : ∀ x ∈ Cube.boundary N, q x = q x₀ := fun x hx =>
    congrArg Subtype.val (CrossedFamilyTransfer.fixed_congr β hfamily 1 (hboundary x hx))
  have hrawb : ∀ x ∈ Cube.boundary N, raw x = raw x₀ := by
    intro x hx
    dsimp only [raw]
    rw [hboundary x hx]
  have hmem := localizedPair_mem_range (j := j) (a := a) hloc' (fun i => T.card_supp i.1)
    x₀ V.continuous.subtype_val (fun x => (V x).property) hqb hrawb
  let f : C(N → I, N → I) := ContinuousMap.id _
  have hclass := CrossedFamilyTransfer.classAt_fixedCube_one (j := j) β hfamily a f x₀
    hboundary v (fun _ => rfl) hbase
  let Q₀ : C(N → I, Idempotent (CrossedProduct β) (T.S ×
      (Telescope.Width 𝕜 a ⊕ Telescope.Width 𝕜 a))) :=
    ContinuousMap.const _ (V x₀)
  have hQ : ∀ x ∈ Cube.boundary N, V x = Q₀ x := fun x hx => Subtype.ext (hqb x hx)
  have hEq : TopK.pairDifferenceCube V Q₀ hQ =
      CrossedFamilyTransfer.fixedCube β hfamily f x₀ hboundary 1 :=
    GenLoop.ext _ _ fun _ => rfl
  change classAt (j := j) a (TopK.pairDifferenceCube V Q₀ hQ) ∈ _ at hmem
  rw [hEq, hclass] at hmem
  have hG := map_mem_range_crossedAssembly (α := α) H j hmem
  rw [classAt_family, map_classOf] at hG
  have hpg : TopK.classOf p =
      TopK.classOf (TopK.onFamily (continuousSubgroupInclusion α H) v) :=
    TopK.classOf_hom (approximationCube_homotopic d)
  obtain ⟨r, hr⟩ := hG
  exact ⟨r, hr.trans hpg.symm⟩

omit [NormOneClass A] in
theorem crossedAssembly_surjective_cstar [StarRing A] [CStarRing A]
    (α : IsometricAction 𝕜 G A) (j : ℤ) : Function.Surjective (crossedAssembly α j) := by
  rcases subsingleton_or_nontrivial A with h | h
  · letI : Subsingleton (CrossedProduct α) :=
      ⟨fun x y => CrossedProduct.ext fun _ => @Subsingleton.elim A h _ _⟩
    intro x
    obtain ⟨a, p, rfl⟩ := TopK.exists_family x
    have hp : p = GenLoop.const := GenLoop.ext _ _ fun _ => Subsingleton.elim _ _
    refine ⟨0, ?_⟩
    rw [map_zero, hp]
    exact ((AddCommGroup.DirectLimit.of _ _ a).map_zero).symm
  · letI : Nontrivial A := h
    exact crossedAssembly_surjective α j

end Bost.CoefficientAssembly
