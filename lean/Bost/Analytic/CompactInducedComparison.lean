module

public import Bost.Analytic.CompactInduction
public import Bost.Analytic.ReducedCrossedProduct
public import Bost.Analytic.NonUnitalFiniteCornerK

@[expose] public section

noncomputable section

open scoped ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 : Type} {G X A H : Type*} [RCLike 𝕜] [Group G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (o : X) (s : X → G) (hs : ∀ x, s x • o = x)
  (β : IsometricAction 𝕜 (MulAction.stabilizer G o) A)
  (ρ : C₀(X, A) →ₙₐ[𝕜] (H →L[𝕜] H))
  (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

local notation "α" => inducedAction o s hs β
local notation "RInd" => CrossedProduct α
local notation "QInd" => reducedSubalgebra α ρ hρ

def regularInducedCornerComparison (D : Finset X) :
    inducedCornerSubalgebra o s hs β D →ₙₐ[𝕜] QInd :=
  (regularComparison α ρ hρ).comp (NonUnitalSubalgebraClass.subtype (inducedCornerSubalgebra o s hs β D))

variable [Fintype (MulAction.stabilizer G o)] (hi : ∀ a, ‖ρ a‖ = ‖a‖)

include hi in
theorem regularInducedCornerComparison_closedEmbedding (D : Finset X) :
    Topology.IsClosedEmbedding (regularInducedCornerComparison o s hs β ρ hρ D) := by
  let E := L2Vectors G H →L[𝕜] L2Vectors G H
  let f : RInd →+ E := (regularCovariant α ρ hρ).integrated.toAddMonoidHom
  have hf : UniformContinuous f := (regularCovariant α ρ hρ).integratedLinear.uniformContinuous
  have hcoef (a : RInd) (g : G) : ‖a g‖ ≤ ‖f a‖ :=
    norm_coefficient_le_regularComparison α ρ hρ hi a g
  have he := inducedCorner_closedEmbedding (E := E) o s hs β f hf hcoef D
  let k := regularInducedCornerComparison o s hs β ρ hρ D
  have hek : Topology.IsClosedEmbedding (Subtype.val ∘ k : _ → E) := he
  refine ⟨Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hek.isEmbedding, ?_⟩
  have hset : Set.range k = Subtype.val ⁻¹' Set.range (Subtype.val ∘ k : _ → E) := by
    ext z
    exact ⟨fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩,
      fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  rw [hset]
  exact hek.isClosed_range.preimage continuous_subtype_val

include hi in
theorem regularInducedCornerComparison_bijective (D : Finset X) :
    let f := regularInducedCornerComparison o s hs β ρ hρ D
    Function.Bijective (f.codRestrict f.range (fun a => f.mem_range_self a)) := by
  dsimp only
  exact ⟨fun _ _ h => (regularInducedCornerComparison_closedEmbedding o s hs β ρ hρ hi D).injective
    (congrArg Subtype.val h), fun z => by
    obtain ⟨a, ha⟩ := z.property
    exact ⟨a, Subtype.ext ha⟩⟩

omit [Fintype (MulAction.stabilizer G o)] in
theorem dense_regularInducedCorners :
    Dense (⋃ D : Finset X, Set.range (regularInducedCornerComparison o s hs β ρ hρ D)) := by
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
    Metric.mem_closure_iff.mp (denseRange_regularComparison α ρ hρ z) (ε / 2) (by positivity)
  obtain ⟨D, b, hb, hab⟩ := exists_inducedCorner_close o s hs β a (ε := ε / 2) (by positivity)
  refine ⟨regularComparison α ρ hρ b, Set.mem_iUnion.mpr ⟨D, ⟨⟨b, hb⟩, rfl⟩⟩, ?_⟩
  have hcomp : dist (regularComparison α ρ hρ b) (regularComparison α ρ hρ a) ≤ ‖a - b‖ := by
    let f := (regularCovariant α ρ hρ).integrated
    change dist (f b) (f a) ≤ ‖a - b‖
    have hh : ‖f (a - b)‖ ≤ ‖a - b‖ :=
      norm_regularComparison_le α ρ hρ (a - b)
    simpa only [dist_comm (f b), dist_eq_norm, map_sub] using hh
  have ha' : dist (regularComparison α ρ hρ a) z < ε / 2 := by rwa [dist_comm]
  rw [dist_comm]
  exact (dist_triangle _ (regularComparison α ρ hρ a) _).trans_lt (by linarith)

omit [Fintype (MulAction.stabilizer G o)] in
theorem regularInducedCorner_image_eq_range (D : Finset X) :
    ((inducedCornerSubalgebra o s hs β D).map (regularComparison α ρ hρ) : Set QInd) =
      Set.range (regularInducedCornerComparison o s hs β ρ hρ D) := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, rfl⟩

theorem inducedCorner_mono : Monotone (fun D : Finset X => inducedCornerSubalgebra o s hs β D) := by
  intro D E hDE a ha g x hx
  exact ha g x (hx.imp (fun h h' => h (hDE h')) (fun h h' => h (hDE h')))

theorem dense_inducedCorners :
    Dense (⋃ D : Finset X, (inducedCornerSubalgebra o s hs β D : Set RInd)) := by
  intro a
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨D, b, hb, hab⟩ := exists_inducedCorner_close o s hs β a hε
  exact ⟨b, Set.mem_iUnion.mpr ⟨D, hb⟩, by rwa [dist_eq_norm]⟩

include hi in
theorem regularInducedComparison_injective : Function.Injective (regularComparison α ρ hρ) := by
  intro a b hab
  apply CrossedProduct.ext
  intro g
  apply sub_eq_zero.mp
  have h := norm_coefficient_le_regularComparison α ρ hρ hi (a - b) g
  rw [CrossedProduct.sub_apply, map_sub, hab, sub_self] at h
  have h' : ‖a g - b g‖ ≤ ‖(0 : L2Vectors G H →L[𝕜] L2Vectors G H)‖ := h
  exact norm_le_zero_iff.mp (by simpa only [norm_zero] using h')

def regularInducedCornerComparisonData : NonUnitalCornerComparison 𝕜 X RInd QInd := by
  let f : RInd →ₙₐ[𝕜] QInd := regularComparison α ρ hρ
  let S : Finset X → NonUnitalSubalgebra 𝕜 RInd := inducedCornerSubalgebra o s hs β
  have hf : Function.Injective f := regularInducedComparison_injective o s hs β ρ hρ hi
  have hc : Continuous f := (uniformContinuous_regularComparison α ρ hρ).continuous
  have hmono : Monotone S := inducedCorner_mono o s hs β
  have hClosed (D : Finset X) : IsClosed (S D : Set RInd) := isClosed_inducedCorner o s hs β D
  have hDense : Dense (⋃ D, (S D : Set RInd)) := dense_inducedCorners o s hs β
  have hImage (D : Finset X) : ((S D).map f : Set QInd) =
      Set.range (regularInducedCornerComparison o s hs β ρ hρ D) :=
    regularInducedCorner_image_eq_range o s hs β ρ hρ D
  have hClosed' (D : Finset X) : IsClosed ((S D).map f : Set QInd) := by
    rw [hImage D]
    exact (regularInducedCornerComparison_closedEmbedding o s hs β ρ hρ hi D).isClosed_range
  have hDense' : Dense (⋃ D, ((S D).map f : Set QInd)) := by
    simpa only [hImage] using dense_regularInducedCorners o s hs β ρ hρ
  have hCorner (D : Finset X) : Topology.IsEmbedding (fun a : S D => f a.val) :=
    (regularInducedCornerComparison_closedEmbedding o s hs β ρ hρ hi D).isEmbedding
  exact ⟨f, hc, hf, S, hmono, hClosed, hDense, hClosed', hDense', hCorner⟩

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def regularInducedKComparisonEquiv (j : ℤ) :=
  NonUnitalCornerComparison.kEquiv (𝕜 := 𝕜) (X := X) (A := RInd) (B := QInd)
    (regularInducedCornerComparisonData o s hs β ρ hρ hi) j

end Bost.Analytic
