module

public import Bost.Amenable.HigsonKasparovExcitedPathRange
public import Bost.Amenable.HigsonKasparovExcitedSymbolRotation

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

attribute [local irreducible] excitedSymbol

local instance excitedPathMulOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance excitedPathMulDiracBase.{u} : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance excitedPathMulCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local instance excitedPathMulBaseCStar.{u} : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

local instance excitedPathMulCompacts.{u, v} {G : Type v} [Group G] [TopologicalSpace G]
    {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem excitedPathMul_vanishing.{u, w} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : I → OpenTime → ℝ → E) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ l s x, ‖K l s x‖ ≤ C)
    (hfar : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ (l : I) (s : OpenTime) (x : ℝ), R ≤ |x| → ‖K l s x‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ R : ℝ, ∀ (l : I) (y : DiracBase.{w}),
      ((y.down.1 : ℝ) < δ ∨ 1 - δ < (y.down.1 : ℝ) ∨ R < |y.down.2|) →
        ‖((((1 - (y.down.1 : ℝ)) * (y.down.1 : ℝ) : ℝ)) : ℂ) • K l y.down.1 y.down.2‖ ≤ ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := hfar ε hε
  have hM : (0 : ℝ) < C + 1 := by positivity
  refine ⟨ε / (C + 1), div_pos hε hM, R, fun l y hy => ?_⟩
  have h₀ := y.down.1.property.1
  have h₁ := y.down.1.property.2
  have hn : ‖((((1 - (y.down.1 : ℝ)) * (y.down.1 : ℝ) : ℝ)) : ℂ)‖ =
      (1 - (y.down.1 : ℝ)) * (y.down.1 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) h₀.le)]
  rw [norm_smul, hn]
  rcases hy with hy | hy | hy
  rotate_right
  · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hR _ _ _ hy.le)
    exact (mul_le_of_le_one_left h₀.le (by linarith)).trans h₁.le
  all_goals
    have hb : (1 - (y.down.1 : ℝ)) * (y.down.1 : ℝ) ≤ ε / (C + 1) := by
      first
        | exact (mul_le_of_le_one_left h₀.le (by linarith)).trans hy.le
        | exact (mul_le_of_le_one_right (by linarith) h₁.le).trans (by linarith)
    refine (mul_le_mul hb (hbound _ _ _) (norm_nonneg _) (div_pos hε hM).le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le

theorem linearPathSection_mul.{u, v, w, z} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {I₀ : Type w} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀]
    {F : I₀ → Type z} [∀ i, NonUnitalCStarAlgebra (F i)]
    (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
    (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (h : CompactWeight H)
    (equivariant : ∀ g i x, ∃ j y,
      hilbertAlgebraAction A g (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
      Tendsto (fun t => ‖fiberAction A t g ((diracSections τ hc i x).2 t) -
        (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
    (a b : C₀(openCube 1, ULift.{u} ℂ)) :
    linearPathSection.{u,v} A hlinear hcocycle h (a * b) -
        linearPathSection A hlinear hcocycle h a * linearPathSection A hlinear hcocycle h b ∈
      range (linearPathObj.{u,v} A hlinear hcocycle).compactsInclusion := by
  set g := innerSymbol.{u} a with hg
  set g' := innerSymbol.{u} b with hg'
  have e : linearPathSection.{u,v} A hlinear hcocycle h (a * b) =
      excitedPathOperator h (g * g') := congrArg (excitedPathOperator h) (map_mul innerSymbol a b)
  rw [e]
  have hs : Continuous fun p : I × DiracBase.{u} => p.2.down.1 :=
    continuous_fst.comp (continuous_uliftDown.comp continuous_snd)
  refine linearPath_mem_range τ hc hτ A hlinear hcocycle equivariant
    (fun p => ((((1 - (p.2.down.1 : ℝ)) * (p.2.down.1 : ℝ) : ℝ)) : ℂ) •
      excitedSymbol h p.1 p.2.down.1 (g * g') p.2.down.2) ?_ (fun p => ?_)
    (excitedPathMul_vanishing (fun l s x => excitedSymbol h l s (g * g') x) (2 * ‖g * g'‖)
      (by positivity) (fun l s x => norm_excitedSymbol_le h l s (g * g') x)
      (fun _ hε => exists_norm_excitedSymbol_le h (g * g') hε))
    (excitedPathOperator h (g * g') - excitedPathOperator h g * excitedPathOperator h g')
    (excitedPathOperator_mul_defect h g g')
  · refine (Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_subtype_val.comp hs)).mul
        (continuous_subtype_val.comp hs))).smul ?_
    exact (continuous_excitedSymbol h (g * g')).comp (continuous_fst.prodMk
      (hs.prodMk (continuous_snd.comp (continuous_uliftDown.comp continuous_snd))))
  · exact (compact_excitedSymbol h p.1 p.2.down.1 (g * g') p.2.down.2).smul
      ((((1 - (p.2.down.1 : ℝ)) * (p.2.down.1 : ℝ) : ℝ)) : ℂ)

end Bost.Amenable.HigsonKasparov
