module

public import Bost.Amenable.HigsonKasparovDiracPathMorphism

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathFiberBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [BaireSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (hmotion : ∀ (p : Γ) i x, ∃ j y,
    hilbertAlgebraAction D p (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction D t p ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
  (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
  (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
  (hcc : ∀ g, D.cocycle (μ s g) = S.cocycle g)

omit [IsTopologicalGroup Γ] [BaireSpace Γ] in
theorem operatorHom_diracPathOp (f : C(I, DiracExtension τ hc hτ)) :
    (diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc).operatorHom
        (diracPathOp τ hc hτ D hDl hDc μ hμ f) =
      diracBottOperator S hSl hSc τ hc hτ (f s) :=
  (diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc).operatorHom_eq fun _ => rfl

omit [IsTopologicalGroup Γ] [BaireSpace Γ] in
theorem operatorHom_mem_range_compactsInclusion
    {T : (diracPathObj D hDl hDc μ hμ).module.hilbert.adjointable}
    (hT : T ∈ range (diracPathObj D hDl hDc μ hμ).compactsInclusion) :
    (diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc).operatorHom T ∈
      range (diracBottTarget S hSl hSc).compactsInclusion := by
  obtain ⟨k, rfl⟩ := hT
  exact ⟨(diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc).compactsHom k, rfl⟩

include hDl hDc hμ hmotion hl hcc in
theorem diracBottOperator_sub_mem_range (x y : DiracExtension τ hc hτ)
    (h : diracQuotient τ hc hτ x = diracQuotient τ hc hτ y) :
    diracBottOperator S hSl hSc τ hc hτ x - diracBottOperator S hSl hSc τ hc hτ y ∈
      range (diracBottTarget S hSl hSc).compactsInclusion := by
  have k := operatorHom_mem_range_compactsInclusion D hDl hDc μ hμ s S hSl hSc hl hcc
    (diracPathOp_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion (ContinuousMap.const I x)
      (ContinuousMap.const I y) fun _ => h)
  rw [map_sub, operatorHom_diracPathOp τ hc hτ D hDl hDc μ hμ s S hSl hSc hl hcc,
    operatorHom_diracPathOp τ hc hτ D hDl hDc μ hμ s S hSl hSc hl hcc] at k
  exact k

include hDl hDc hμ hl hcc in
theorem multiplierAction_diracBottOperator (g : G) (x : DiracExtension τ hc hτ) :
    multiplierAction (diracBottTarget S hSl hSc).module g
        (diracBottOperator S hSl hSc τ hc hτ x) =
      diracBottOperator S hSl hSc τ hc hτ
        (diracExtensionAction D hDl hDc τ hc hτ hmotion (μ s g) x) := by
  let E := diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc
  let T := diracPathOp τ hc hτ D hDl hDc μ hμ (ContinuousMap.const I x)
  have h₁ : E.operatorHom T = diracBottOperator S hSl hSc τ hc hτ x :=
    operatorHom_diracPathOp τ hc hτ D hDl hDc μ hμ s S hSl hSc hl hcc (ContinuousMap.const I x)
  have h₂ : E.operatorHom (multiplierAction (diracPathObj D hDl hDc μ hμ).module g T) =
      multiplierAction (diracBottTarget S hSl hSc).module g (E.operatorHom T) :=
    E.operatorHom_translate g T
  have h₃ := translate_diracPathOp τ hc hτ D hDl hDc μ hμ hmotion g (ContinuousMap.const I x)
  have h₄ := operatorHom_diracPathOp τ hc hτ D hDl hDc μ hμ s S hSl hSc hl hcc
    (pathExtensionAction τ hc hτ D hDl hDc μ hμ hmotion g (ContinuousMap.const I x))
  have h₅ : pathExtensionAction τ hc hτ D hDl hDc μ hμ hmotion g (ContinuousMap.const I x) s =
      diracExtensionAction D hDl hDc τ hc hτ hmotion (μ s g) x :=
    pathExtensionAction_apply τ hc hτ D hDl hDc μ hμ hmotion g (ContinuousMap.const I x) s
  refine (congrArg (multiplierAction (diracBottTarget S hSl hSc).module g) h₁).symm.trans ?_
  refine h₂.symm.trans ?_
  refine (congrArg E.operatorHom h₃).trans ?_
  exact h₄.trans (congrArg (diracBottOperator S hSl hSc τ hc hτ) h₅)

include hl hcc in
omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [BaireSpace Γ] in
theorem hilbertAlgebraAction_endpoint (g : G) (a : HilbertAlgebra H) :
    hilbertAlgebraAction D (μ s g) a = hilbertAlgebraAction S g a :=
  hilbertAlgebraAction_congr D S (hl g) (hcc g) a

end Bost.Amenable.HigsonKasparov
