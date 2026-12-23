module

public import Bost.LocallyCompact.HaarCompactOperator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact


private def indicatorL1CLM {𝕜 X V : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {ν : Measure X} {S : Set X}
    (hS : MeasurableSet S) (hμ : ν S ≠ ∞) : V →L[𝕜] Lp V 1 ν := by
  let f : V →ₗ[𝕜] Lp V 1 ν :=
   { toFun := indicatorConstLp 1 hS hμ
     map_add' := fun x y => (indicatorConstLp_add (p := 1) (hs := hS) (hμs := hμ) (c := x) (c' := y)).symm
     map_smul' := fun r x => by
       apply Lp.ext
       filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := hS) (hμs := hμ) (c := r • x),
         indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := hS) (hμs := hμ) (c := x),
         Lp.coeFn_smul r (indicatorConstLp 1 hS hμ x)] with g h₁ h₂ h₃
       change indicatorConstLp 1 hS hμ (r • x) g = (r • indicatorConstLp 1 hS hμ x) g
       rw [h₁, h₃, Pi.smul_apply, h₂]
       by_cases hg : g ∈ S <;> simp [hg] }
  refine f.mkContinuous (ν S).toReal ?_
  intro x
  change ‖indicatorConstLp 1 hS hμ x‖ ≤ (ν S).toReal * ‖x‖
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, one_div_one, Real.rpow_one]
  exact (mul_comm _ _).le

private theorem map_topologicalSpan_mem {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (S : Set V) (K : Submodule 𝕜 W) (hK : IsClosed (K : Set W))
    (F : (Submodule.span 𝕜 S).topologicalClosure →L[𝕜] W)
    (hF : ∀ x (hx : x ∈ S), F ⟨x, Submodule.le_topologicalClosure _ (Submodule.subset_span hx)⟩ ∈ K)
    (x : (Submodule.span 𝕜 S).topologicalClosure) : F x ∈ K := by
  let D := Submodule.span 𝕜 S
  let J := K.comap F.toLinearMap
  have hJ : IsClosed (J : Set D.topologicalClosure) := hK.preimage F.continuous
  have hsub : ((↑) : D.topologicalClosure → V) ⁻¹' (D : Set V) ⊆ J := by
    intro u hu
    have h (v : V) (hv : v ∈ D) : F ⟨v, Submodule.le_topologicalClosure D hv⟩ ∈ K := by
      induction hv using Submodule.span_induction with
      | mem v hv => exact hF v hv
      | zero =>
        change F 0 ∈ K
        rw [map_zero]
        exact K.zero_mem
      | add v w hv hw ihv ihw =>
        change F (⟨v, Submodule.le_topologicalClosure D hv⟩ + ⟨w, Submodule.le_topologicalClosure D hw⟩) ∈ K
        rw [map_add]
        exact K.add_mem ihv ihw
      | smul a v hv ihv =>
        change F (a • ⟨v, Submodule.le_topologicalClosure D hv⟩) ∈ K
        rw [map_smul]
        exact K.smul_mem a ihv
    exact h u.val hu
  have hx : x ∈ closure (((↑) : D.topologicalClosure → V) ⁻¹' (D : Set V)) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have he : ((↑) : D.topologicalClosure → V) ''
        (((↑) : D.topologicalClosure → V) ⁻¹' (D : Set V)) = D := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hv
        exact ⟨⟨v, Submodule.le_topologicalClosure D hv⟩, hv, rfl⟩
    rw [he]
    exact x.property
  exact closure_minimal hsub hJ hx

theorem map_L1_topologicalSpan_mem {𝕜 X V W : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {ν : Measure X} (R : Set V) (K : Submodule 𝕜 W) (hK : IsClosed (K : Set W))
    (C : Lp (Submodule.span 𝕜 R).topologicalClosure 1 ν →L[𝕜] W)
    (hRank : ∀ (v : V) (hv : v ∈ R) (S : Set X) (hS : MeasurableSet S) (hν : ν S ≠ ∞),
      C (indicatorConstLp 1 hS hν ⟨v, Submodule.le_topologicalClosure _ (Submodule.subset_span hv)⟩) ∈ K)
    (f : Lp (Submodule.span 𝕜 R).topologicalClosure 1 ν) : C f ∈ K := by
  refine Lp.induction ENNReal.one_ne_top (fun f => C f ∈ K) ?_ ?_ (hK.preimage C.continuous) f
  · intro v S hS hν
    have hi := map_topologicalSpan_mem R K hK (C.comp (indicatorL1CLM hS hν.ne))
      (fun u hu => hRank u hu S hS hν.ne) v
    exact hi
  · intro x y hx hy _ hx' hy'
    rw [map_add]
    exact K.add_mem hx' hy'

theorem map_L1_denseSpan_mem {𝕜 X V W : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {ν : Measure X} (R : Set V) (hR : Dense (Submodule.span 𝕜 R : Set V))
    (T : Submodule 𝕜 W) (hT : IsClosed (T : Set W)) (F : Lp V 1 ν →L[𝕜] W)
    (hRank : ∀ (x : V), x ∈ R → ∀ (S : Set X) (hS : MeasurableSet S) (hν : ν S ≠ ∞),
      F (indicatorConstLp 1 hS hν x) ∈ T) (f : Lp V 1 ν) : F f ∈ T := by
  refine Lp.induction ENNReal.one_ne_top (fun f => F f ∈ T) ?_ ?_ (hT.preimage F.continuous) f
  · intro v S hS hν
    let L := F.comp (indicatorL1CLM hS hν.ne)
    have hS' : Submodule.span 𝕜 R ≤ T.comap L.toLinearMap :=
      Submodule.span_le.mpr (fun x hx => hRank x hx S hS hν.ne)
    exact closure_minimal hS' (hT.preimage L.continuous) (hR v)
  · intro x y hx hy hxy hx' hy'
    rw [map_add]
    exact T.add_mem hx' hy'

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous]
    {L : ContinuousLength G} {E : BanachPair 𝕜 B}
    (U : WeightedBanachPairAction L E β.toMonoidHom)
    [NormedSpace ℝ E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Left] [IsScalarTower ℝ 𝕜 E.Right]

variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (M : ContinuousLength G)

theorem haarCompactConvolution_mem_compact_of_rankOneIndicators
    (hRank : ∀ (x : E.Right) (y : E.Left) (S : Set G) (hS : MeasurableSet S) (hμ : μ S ≠ ∞),
      haarCompactConvolution U μ M (indicatorConstLp 1 hS hμ ⟨E.rankOne x y, E.rankOne_mem_compact x y⟩) ∈
        (haarDescendedBanachPair β μ M E).compactOperators)
    (f : Lp E.compactOperators 1 μ) :
    haarCompactConvolution U μ M f ∈ (haarDescendedBanachPair β μ M E).compactOperators := by
  let J := haarDescendedBanachPair β μ M E
  let R : Set E.Operator := Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2
  apply map_L1_topologicalSpan_mem (ν := μ) R J.compactOperators J.isClosed_compactOperators
    (haarCompactConvolution U μ M) _ f
  rintro _ ⟨⟨x,y⟩, rfl⟩ S hS hμ
  exact hRank x y S hS hμ

end Bost.LocallyCompact
