module

public import Bost.Amenable.HigsonKasparovExcitedPathObject
public import Bost.Amenable.HigsonKasparovExcitedPath
public import Bost.Amenable.HigsonKasparovDiracPathSection

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w w'

local instance excitedRangeOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance excitedRangeDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance excitedRangeBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

theorem linearPath_mem_range {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {I₀ : Type w} [Preorder I₀]
    [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type w'} [∀ i, NonUnitalCStarAlgebra (F i)]
    (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
    (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle)
    (equivariant : ∀ g i x, ∃ j y,
      hilbertAlgebraAction A g (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
      Tendsto (fun t => ‖fiberAction A t g ((diracSections τ hc i x).2 t) -
        (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
    (K : I × DiracBase.{u} → (Fock H →L[ℂ] Fock H))
    (hK : Continuous K) (hKc : ∀ p, IsCompactOperator (K p))
    (hKv : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ R : ℝ, ∀ (l : I) (y : DiracBase.{u}),
      ((y.down.1 : ℝ) < δ ∨ 1 - δ < (y.down.1 : ℝ) ∨ R < |y.down.2|) → ‖K (l, y)‖ ≤ ε)
    (S : (diracPathHilbert.{u} H).adjointable)
    (hS : ∀ (x : C(I, C₀(DiracBase.{u}, Fock H))) (l : I) (y : DiracBase.{u}),
      (show C(I, C₀(DiracBase.{u}, Fock H)) from S.val x) l y = K (l, y) (x l y)) :
    (show (linearPathObj.{u,v} A hlinear hcocycle).module.hilbert.adjointable from S) ∈
      range (linearPathObj.{u,v} A hlinear hcocycle).compactsInclusion := by
  let k : C₀(I × (OpenTime × ℝ), compactOps (Fock H)) :=
    ⟨⟨fun p => ⟨K (p.1, ULift.up p.2), hKc _⟩,
      (hK.comp (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))).subtype_mk _⟩,
    by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, R, hR⟩ := hKv (ε / 2) (half_pos hε)
      refine mem_cocompact.mpr ⟨univ ×ˢ ({s : OpenTime | δ ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 - δ} ×ˢ
        Icc (-R) R), isCompact_univ.prod (isCompact_openTime_box hδ R), fun p hp => ?_⟩
      have h₁ : (p.2.1 : ℝ) < δ ∨ 1 - δ < (p.2.1 : ℝ) ∨ R < |p.2.2| := by
        by_contra hn
        rw [not_or, not_or, not_lt, not_lt, not_lt] at hn
        exact hp ⟨mem_univ _, ⟨hn.1, hn.2.1⟩, abs_le.mp hn.2.2⟩
      change dist (⟨K (p.1, ULift.up p.2), hKc _⟩ : compactOps (Fock H)) 0 < ε
      rw [dist_zero_right]
      exact (hR p.1 (ULift.up p.2) h₁).trans_lt (half_lt_self hε)⟩
  let z (l : I) : C₀(OpenTime, CompactFiber H) := c0Curry (c0Curry k l)
  have hz : Continuous z := lipschitz_c0Curry.continuous.comp (c0Curry k).continuous
  let incl := suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ)
  have hincl : Continuous incl := AddMonoidHomClass.continuous_of_bound incl 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le incl a).trans_eq (one_mul _).symm
  let f : C(I, DiracExtension τ hc hτ) := ⟨fun l => incl (z l), hincl.comp hz⟩
  have e : (show (linearPathObj.{u,v} A hlinear hcocycle).module.hilbert.adjointable from S) =
      diracPathOp τ hc hτ A hlinear hcocycle (fun _ : I => MonoidHom.id G) continuous_snd f := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun l =>
      ZeroAtInftyContinuousMap.ext fun y => ?_)
    refine (hS x l y).trans ?_
    change K (l, y) ((show C(I, C₀(DiracBase.{u}, Fock H)) from x) l y) =
      (openValue (z l) (openTime y.down.1) y.down.2).val
        ((show C(I, C₀(DiracBase.{u}, Fock H)) from x) l y)
    rw [openValue_open]
    rfl
  rw [e]
  exact diracPathOp_mem_range τ hc hτ A hlinear hcocycle (fun _ : I => MonoidHom.id G)
    continuous_snd equivariant f fun r => (evaluateZero_eq_zero_iff_mem_range _ _ _).mpr ⟨_, rfl⟩

end Bost.Amenable.HigsonKasparov
