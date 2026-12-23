module

public import Bost.Amenable.HigsonKasparovExcitedPathRange
public import Bost.Amenable.HigsonKasparovExcitedPathKernelCompact
public import Bost.Amenable.HigsonKasparovExcitedPathKernelVanishing

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

universe u v w x

attribute [local irreducible] excitedSymbol

local instance excitedEquivariantOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance excitedEquivariantDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance excitedEquivariantCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local instance excitedEquivariantBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

local instance excitedEquivariantCompacts {G : Type v} [Group G] [TopologicalSpace G]
    {C : Obj.{u} ℂ G} (E : HilbertObj C) : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem fockRep_linear {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G]
    (A : AffineData H G) (h₀ : ∀ g, A.cocycle g = 0) (t : Time) (g : G) :
    fockRep A t g = secondQuantizationEquiv (A.linear g) := by
  refine LinearIsometryEquiv.ext fun ξ => ?_
  rw [fockRep_apply, h₀, smul_zero]
  exact translationIsometry_zero _

theorem linearPathSection_rotation_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (A : AffineData H G)
    (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
    (h₀ : ∀ g, A.cocycle g = 0) (h : CompactWeight H) (g : G)
    (a : C₀(openCube 1, ULift.{u} ℂ)) (x : C(I, C₀(DiracBase.{u}, Fock H))) (l : I)
    (y : DiracBase.{u}) :
    (show C(I, C₀(DiracBase.{u}, Fock H)) from
        (multiplierAction (linearPathObj.{u,v} A hlinear hcocycle).module g
            (linearPathSection.{u,v} A hlinear hcocycle h a) -
          linearPathSection.{u,v} A hlinear hcocycle h a).val x) l y =
      (((1 - (y.down.1 : ℝ) : ℝ) : ℂ) •
        ((secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv
            (excitedSymbol h l y.down.1 (innerSymbol.{u} a) y.down.2) -
          excitedSymbol h l y.down.1 (innerSymbol.{u} a) y.down.2)) (x l y) := by
  have e : fockRep A (openTime y.down.1) g = secondQuantizationEquiv (A.linear g) :=
    fockRep_linear A h₀ _ g
  have e' : fockRep A (openTime y.down.1) g⁻¹ =
      (secondQuantizationEquiv (A.linear g)).symm := by
    rw [map_inv, e]
    rfl
  change fockRep A (openTime y.down.1) g (excitedFamily h l (innerSymbol.{u} a) y
      (fockRep A (openTime y.down.1) g⁻¹ (x l y))) -
      excitedFamily h l (innerSymbol.{u} a) y (x l y) = _
  rw [e, e', excitedFamily_apply]
  simp only [_root_.smul_apply, _root_.sub_apply, map_smul, smul_sub]
  rfl

theorem continuous_conjStarAlgEquiv_of_isometry {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (U : Y ≃ₗᵢ[ℂ] Y) :
    Continuous U.conjStarAlgEquiv :=
  (AddMonoidHomClass.isometry_of_norm U.conjStarAlgEquiv
    fun S => StarAlgEquiv.norm_map _ S).continuous

theorem continuous_one_sub_smul_sub {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (t : X → ℝ) (F : X → E) (Γ : E → E) (ht : Continuous t)
    (hF : Continuous F) (hΓ : Continuous Γ) :
    Continuous fun p => ((1 - t p : ℝ) : ℂ) • (Γ (F p) - F p) :=
  (Complex.continuous_ofReal.comp (continuous_const.sub ht)).smul ((hΓ.comp hF).sub hF)

theorem continuous_excitedSymbol_base {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H)
    (f : C₀(ℝ, ℂ)) :
    Continuous fun p : I × DiracBase.{u} => excitedSymbol h p.1 p.2.down.1 f p.2.down.2 :=
  (continuous_excitedSymbol h f).comp (continuous_fst.prodMk
    ((continuous_fst.comp (continuous_uliftDown.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_uliftDown.comp continuous_snd))))

theorem continuous_linearPathSection_kernel {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H)
    (U : H ≃ₗᵢ[ℝ] H) (f : C₀(ℝ, ℂ)) :
    Continuous fun p : I × DiracBase.{u} => ((1 - (p.2.down.1 : ℝ) : ℝ) : ℂ) •
      ((secondQuantizationEquiv U).conjStarAlgEquiv
          (excitedSymbol h p.1 p.2.down.1 f p.2.down.2) -
        excitedSymbol h p.1 p.2.down.1 f p.2.down.2) :=
  continuous_one_sub_smul_sub (fun p : I × DiracBase.{u} => (p.2.down.1 : ℝ))
    (fun p => excitedSymbol h p.1 p.2.down.1 f p.2.down.2)
    (secondQuantizationEquiv U).conjStarAlgEquiv
    (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_uliftDown.comp continuous_snd)))
    (continuous_excitedSymbol_base h f)
    (continuous_conjStarAlgEquiv_of_isometry (secondQuantizationEquiv U))

theorem linearPathSection_equivariant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] {I₀ : Type w} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀]
    {F : I₀ → Type x} [∀ i, NonUnitalCStarAlgebra (F i)]
    (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
    (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (h₀ : ∀ g, A.cocycle g = 0) (h : CompactWeight H)
    (equivariant : ∀ g i x, ∃ j y,
      hilbertAlgebraAction A g (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
      Tendsto (fun t => ‖fiberAction A t g ((diracSections τ hc i x).2 t) -
        (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
    (hA : h.Adapted A) (g : G) (a : C₀(openCube 1, ULift.{u} ℂ)) :
    multiplierAction (linearPathObj.{u,v} A hlinear hcocycle).module g
          (linearPathSection.{u,v} A hlinear hcocycle h a) -
        linearPathSection.{u,v} A hlinear hcocycle h a ∈
      range (linearPathObj.{u,v} A hlinear hcocycle).compactsInclusion :=
  linearPath_mem_range τ hc hτ A hlinear hcocycle equivariant
    (fun p => ((1 - (p.2.down.1 : ℝ) : ℝ) : ℂ) •
      ((secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv
          (excitedSymbol h p.1 p.2.down.1 (innerSymbol.{u} a) p.2.down.2) -
        excitedSymbol h p.1 p.2.down.1 (innerSymbol.{u} a) p.2.down.2))
    (continuous_linearPathSection_kernel h (A.linear g) (innerSymbol.{u} a))
    (compact_linearPathSection_kernel h (A.linear g) (innerSymbol.{u} a))
    (vanishing_linearPathSection_kernel hA g (innerSymbol.{u} a))
    (multiplierAction (linearPathObj.{u,v} A hlinear hcocycle).module g
        (linearPathSection.{u,v} A hlinear hcocycle h a) -
      linearPathSection.{u,v} A hlinear hcocycle h a)
    (linearPathSection_rotation_apply A hlinear hcocycle h₀ h g a)

end Bost.Amenable.HigsonKasparov
