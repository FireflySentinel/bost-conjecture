module

public import Bost.LocallyCompact.HaarLinkingPairing
public import Bost.LocallyCompact.HaarRegularCoefficientMap
public import Bost.LocallyCompact.HaarReducedCornerModule
public import Bost.LocallyCompact.NormContinuousEndomorphisms

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact


variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "D" => E.linkingModule
local notation "K" => E.linkingModule.CompactEndomorphismAlgebra
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction
local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction

def linkingFirstMultiplier : Y :=
  (D).mkNormContinuousEndomorphism E.linkingFirstProjection
    ((D).mem_normContinuousEndomorphisms_of_fixed E.linkingFirstProjection_fixed)

def linkingSecondMultiplier : Y :=
  (D).mkNormContinuousEndomorphism E.linkingSecondProjection
    ((D).mem_normContinuousEndomorphisms_of_fixed E.linkingSecondProjection_fixed)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem linkingFirstMultiplier_star : IsSelfAdjoint E.linkingFirstMultiplier :=
  (D).normContinuousEndomorphism_injective E.linkingFirstProjection_star

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem linkingSecondMultiplier_star : IsSelfAdjoint E.linkingSecondMultiplier :=
  (D).normContinuousEndomorphism_injective E.linkingSecondProjection_star

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem linkingFirstMultiplier_sq : E.linkingFirstMultiplier * E.linkingFirstMultiplier = E.linkingFirstMultiplier :=
  (D).normContinuousEndomorphism_injective E.linkingFirstProjection_sq

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem linkingSecondMultiplier_sq : E.linkingSecondMultiplier * E.linkingSecondMultiplier = E.linkingSecondMultiplier :=
  (D).normContinuousEndomorphism_injective E.linkingSecondProjection_sq

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem linkingFirstMultiplier_fixed (g : G) : (λ₁) g E.linkingFirstMultiplier = E.linkingFirstMultiplier :=
  (D).normContinuousEndomorphism_injective (E.linkingFirstProjection_fixed g)

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem linkingSecondMultiplier_fixed (g : G) : (λ₁) g E.linkingSecondMultiplier = E.linkingSecondMultiplier :=
  (D).normContinuousEndomorphism_injective (E.linkingSecondProjection_fixed g)

def haarLinkingInclusion : HaarCrossedProduct λ₀ μ →ₙₐ[ℂ] HaarCrossedProduct λ₁ μ :=
  HaarCrossedProduct.mapCoefficients (D).compactEndomorphismsInclusion.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (D).compactEndomorphismsInclusion) (D).compactEndomorphismsInclusion_equivariant

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] in
theorem haarLinkingInclusion_ae (f : HaarCrossedProduct λ₀ μ) :
    (E.haarLinkingInclusion μ f : G → Y) =ᵐ[μ] fun g => (D).compactEndomorphismsInclusion (f g) :=
  HaarCrossedProduct.coe_mapCoefficients _ _ _ f

local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "S" => UniversalReducedHaarCrossedProduct λ₁ μ

def haarLinkingRectangularModule :=
  regularCornerHilbertModule λ₁ μ (ρₙ) (hρ) (map_star (ρ))
    E.linkingFirstMultiplier E.linkingSecondMultiplier E.linkingSecondMultiplier_star

def haarLinkingRectangularVector (x : Lp E.hilbert.V 1 μ) :
    restrictedRectangularCorner ((P).representation E.linkingFirstMultiplier)
      ((P).representation E.linkingSecondMultiplier) S :=
  regularCornerOnL1 λ₁ μ (ρₙ) (hρ) (map_star (ρ))
    E.linkingFirstMultiplier E.linkingSecondMultiplier E.linkingFirstMultiplier_sq E.linkingSecondMultiplier_sq
    E.linkingSecondMultiplier_fixed (E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] in
private theorem linkingCreation_compression (x : E.hilbert.V) :
    E.linkingFirstMultiplier * (D).compactEndomorphismsInclusion (E.linkingCreationCompact x) *
      E.linkingSecondMultiplier = (D).compactEndomorphismsInclusion (E.linkingCreationCompact x) := by
  apply (D).normContinuousEndomorphism_injective
  let C : (D).hilbert.adjointable := E.hilbert.linkingCreation x
  change E.linkingFirstProjection * C * E.linkingSecondProjection = C
  rw [show E.linkingFirstProjection * C = C from E.linkingCreation_leftProjection x,
    show C * E.linkingSecondProjection = C from E.linkingCreation_rightProjection x]

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] in
theorem compressHaarCoefficients_haarLinking (x : Lp E.hilbert.V 1 μ) :
    compressHaarCoefficients λ₁ μ E.linkingFirstMultiplier E.linkingSecondMultiplier
      (E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x)) =
    E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x) := by
  let f := E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x)
  have hf := (E.haarLinkingInclusion_ae μ (E.haarLinkingCoefficients μ x)).trans
    ((E.haarLinkingCoefficients_ae μ x).fun_comp (D).compactEndomorphismsInclusion)
  apply HaarCrossedProduct.ext
  refine (HaarCrossedProduct.coe_ofIntegrable _ _).trans ?_
  filter_upwards [hf] with g hg
  change E.linkingFirstMultiplier * f g * E.linkingSecondMultiplier = f g
  rw [hg]
  exact E.linkingCreation_compression (x g)

theorem haarLinkingRectangularVector_val (x : Lp E.hilbert.V 1 μ) :
    (E.haarLinkingRectangularVector μ x).val =
    (P).integratedHaarAlgHom μ (E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x)) := by
  let p := E.linkingFirstMultiplier
  let q := E.linkingSecondMultiplier
  let f := E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x)
  change (P).representation p * (P).integratedHaarAlgHom μ f * (P).representation q = _
  rw [← regularCompression_onHaar λ₁ μ (ρₙ) (hρ) p q E.linkingSecondMultiplier_fixed,
    E.compressHaarCoefficients_haarLinking μ x]

local notation "ι" => E.linkingModule.compactEndomorphismsInclusion
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (ι)
local notation "ρ₀ₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ₀)
local notation "hρ₀" => NonUnitalStarAlgHom.norm_apply_le (ρ₀)
local notation "P₀" => haarRegularCovariant λ₀ μ (ρ₀ₙ) (hρ₀)
local notation "LinkingOperator" =>
  HaarL2 (H := faithfulCoefficientHilbert Y) μ →L[ℂ] HaarL2 (H := faithfulCoefficientHilbert Y) μ

def reducedCompactLinkingAlgebra := reducedHaarStarSubalgebra λ₀ μ (ρ₀ₙ) (hρ₀) (map_star (ρ₀))

theorem isClosed_reducedCompactLinkingAlgebra :
    IsClosed (E.reducedCompactLinkingAlgebra μ).carrier := isClosed_closure

omit [μ.InnerRegular] [SFinite μ] in
omit [T2Space G] [LocallyCompactSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem regularLinkingFirstProjection_star : IsSelfAdjoint ((P).representation E.linkingFirstMultiplier) :=
  (haarRegularCovariant_star_representation λ₁ μ (ρₙ) (hρ) (map_star (ρ)) E.linkingFirstMultiplier).trans
    (congrArg (P).representation E.linkingFirstMultiplier_star.star_eq)

omit [μ.InnerRegular] [SFinite μ] in
omit [T2Space G] [LocallyCompactSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem regularLinkingSecondProjection_star : IsSelfAdjoint ((P).representation E.linkingSecondMultiplier) :=
  (haarRegularCovariant_star_representation λ₁ μ (ρₙ) (hρ) (map_star (ρ)) E.linkingSecondMultiplier).trans
    (congrArg (P).representation E.linkingSecondMultiplier_star.star_eq)

def haarCompactLinkingRectangularModule :=
  restrictedRectangularHilbertModule ((P).representation E.linkingFirstMultiplier)
    ((P).representation E.linkingSecondMultiplier) (E.regularLinkingSecondProjection_star μ)
    (E.reducedCompactLinkingAlgebra μ) (E.isClosed_reducedCompactLinkingAlgebra μ)

theorem haarCompactLinkingRectangularVector_mem (x : Lp E.hilbert.V 1 μ) :
    (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ x) ∈
      restrictedRectangularCorner ((P).representation E.linkingFirstMultiplier)
        ((P).representation E.linkingSecondMultiplier) (E.reducedCompactLinkingAlgebra μ) := by
  let f := E.haarLinkingCoefficients μ x
  let R := (P₀).integratedHaarAlgHom μ
  let T := R f
  let v := E.haarLinkingRectangularVector μ x
  let z : restrictedRectangularCorner ((P).representation E.linkingFirstMultiplier)
    ((P).representation E.linkingSecondMultiplier) S := v
  have h : T = z.val :=
    (regularIntegrated_mapCoefficients μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ) f).trans
      (E.haarLinkingRectangularVector_val μ x).symm
  refine ⟨NonUnitalSubalgebra.le_topologicalClosure _ (R.mem_range_self f), ?_, ?_⟩
  · change (P).representation E.linkingFirstMultiplier * T = T
    exact (congrArg (fun z : LinkingOperator => (P).representation E.linkingFirstMultiplier * z) h).trans
      (z.property.2.1.trans h.symm)
  · change T * (P).representation E.linkingSecondMultiplier = T
    exact (congrArg (fun z : LinkingOperator => z * (P).representation E.linkingSecondMultiplier) h).trans
      (z.property.2.2.trans h.symm)

def haarCompactLinkingRectangularVector (x : Lp E.hilbert.V 1 μ) :
    restrictedRectangularCorner ((P).representation E.linkingFirstMultiplier)
      ((P).representation E.linkingSecondMultiplier) (E.reducedCompactLinkingAlgebra μ) :=
  ⟨(P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ x),
    haarCompactLinkingRectangularVector_mem E μ x⟩

theorem haarCompactLinkingRectangularVector_val (x : Lp E.hilbert.V 1 μ) :
    (E.haarCompactLinkingRectangularVector μ x).val =
      (P₀).integratedHaarAlgHom μ (E.haarLinkingCoefficients μ x) := rfl

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] in
private theorem haarLinking_vector_of_compression (f : HaarCrossedProduct λ₀ μ) :
    let x := E.linkingCompressionVector.compLp (show Lp K 1 μ from f)
    E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x) =
      compressHaarCoefficients λ₁ μ E.linkingFirstMultiplier E.linkingSecondMultiplier
        (E.haarLinkingInclusion μ f) := by
  let x := E.linkingCompressionVector.compLp (show Lp K 1 μ from f)
  let p := E.linkingFirstMultiplier
  let q := E.linkingSecondMultiplier
  have hx : (x : G → E.hilbert.V) =ᵐ[μ] fun g => E.linkingCompressionVector (f g) :=
    E.linkingCompressionVector.coeFn_compLp (show Lp K 1 μ from f)
  apply HaarCrossedProduct.ext
  have hleft := (E.haarLinkingInclusion_ae μ (E.haarLinkingCoefficients μ x)).trans
    ((E.haarLinkingCoefficients_ae μ x).trans (hx.fun_comp E.linkingCreationCompact) |>.fun_comp (ι))
  have hright := compressHaarCoefficients_ae λ₁ μ p q (E.haarLinkingInclusion μ f)
  filter_upwards [hleft, hright, E.haarLinkingInclusion_ae μ f] with g hg hh hf
  change E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x) g =
    compressHaarCoefficients λ₁ μ p q (E.haarLinkingInclusion μ f) g
  rw [hg,hh,hf]
  apply (D).normContinuousEndomorphism_injective
  exact E.linkingCompressionVector_spec (f g)

private theorem denseRange_subtype_of_compressed_range {A X T : Type*} [PseudoMetricSpace T]
    {Q : T → Prop} (r : A → T) (v : X → Subtype Q) (c : T → T) (hc : Continuous c)
    (hz : ∀ z : Subtype Q, z.val ∈ closure (Set.range r))
    (hfix : ∀ z : Subtype Q, c z.val = z.val)
    (hr : ∀ y, ∃ x, (v x).val = c (r y)) : DenseRange v := by
  intro z
  have hd : z.val ∈ closure (c '' Set.range r) :=
    hfix z ▸ mem_closure_image hc.continuousAt (hz z)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hd ε hε
  obtain ⟨x, hx⟩ := hr y
  refine ⟨v x, ⟨x, rfl⟩, ?_⟩
  change dist z.val (v x).val < ε
  exact hx.symm ▸ hy

private theorem compactLinkingCompression_integrated (f : HaarCrossedProduct λ₀ μ) :
    let x := E.linkingCompressionVector.compLp (show Lp K 1 μ from f)
    (E.haarCompactLinkingRectangularVector μ x).val =
      (P).representation E.linkingFirstMultiplier * (P₀).integratedHaarAlgHom μ f *
        (P).representation E.linkingSecondMultiplier := by
  let x := E.linkingCompressionVector.compLp (show Lp K 1 μ from f)
  let R := (P₀).integratedHaarAlgHom μ
  let R' := (P).integratedHaarAlgHom μ
  let p := (P).representation E.linkingFirstMultiplier
  let q := (P).representation E.linkingSecondMultiplier
  have h (b : HaarCrossedProduct λ₀ μ) : R b = R' (E.haarLinkingInclusion μ b) :=
    regularIntegrated_mapCoefficients μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ) b
  calc
    _ = R (E.haarLinkingCoefficients μ x) := E.haarCompactLinkingRectangularVector_val μ x
    _ = R' (E.haarLinkingInclusion μ (E.haarLinkingCoefficients μ x)) := h _
    _ = R' (compressHaarCoefficients λ₁ μ E.linkingFirstMultiplier E.linkingSecondMultiplier
        (E.haarLinkingInclusion μ f)) := congrArg R' (E.haarLinking_vector_of_compression μ f)
    _ = p * R' (E.haarLinkingInclusion μ f) * q := regularCompression_onHaar λ₁ μ (ρₙ) (hρ)
        E.linkingFirstMultiplier E.linkingSecondMultiplier E.linkingSecondMultiplier_fixed _
    _ = p * R f * q := congrArg (fun x : LinkingOperator => p * x * q) (h f).symm

theorem denseRange_haarCompactLinkingRectangularVector : DenseRange (E.haarCompactLinkingRectangularVector μ) := by
  let p := E.linkingFirstMultiplier
  let q := E.linkingSecondMultiplier
  let R := (P₀).integratedHaarAlgHom μ
  let C (T : HaarL2 (H := faithfulCoefficientHilbert Y) μ →L[ℂ] HaarL2 (H := faithfulCoefficientHilbert Y) μ) :=
    (P).representation p * T * (P).representation q
  have hC : Continuous C := (continuous_const.mul continuous_id).mul continuous_const
  refine denseRange_subtype_of_compressed_range R (E.haarCompactLinkingRectangularVector μ) C hC
    (fun z => z.property.1) ?_ ?_
  · intro z
    change (P).representation p * z.val * (P).representation q = z.val
    rw [z.property.2.1, z.property.2.2]
  · intro f
    exact ⟨E.linkingCompressionVector.compLp (show Lp K 1 μ from f), compactLinkingCompression_integrated E μ f⟩

end Bost.Analytic.EquivariantHilbertModule
