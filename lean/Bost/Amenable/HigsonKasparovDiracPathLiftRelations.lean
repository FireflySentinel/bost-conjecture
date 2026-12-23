module

public import Bost.Amenable.HigsonKasparovDiracPathFiber

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathRelationsBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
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
  (q : HilbertAlgebra H → DiracExtension τ hc hτ) (hq : ∀ a, diracQuotient τ hc hτ (q a) = a)

include hDl hDc hμ hmotion hl hcc hq in
theorem diracBottLift_mul (a b : HilbertAlgebra H) :
    diracBottOperator S hSl hSc τ hc hτ (q (a * b)) -
        diracBottOperator S hSl hSc τ hc hτ (q a) * diracBottOperator S hSl hSc τ hc hτ (q b) ∈
      range (diracBottTarget S hSl hSc).compactsInclusion := by
  have h := diracBottOperator_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
    (q (a * b)) (q a * q b) (by rw [map_mul, hq, hq, hq])
  rwa [show diracBottOperator S hSl hSc τ hc hτ (q a * q b) =
    diracBottOperator S hSl hSc τ hc hτ (q a) * diracBottOperator S hSl hSc τ hc hτ (q b) from
      map_mul (extensionOperatorHom τ hc hτ) (q a) (q b)] at h

include hDl hDc hμ hmotion hl hcc hq in
theorem diracBottLift_add (a b : HilbertAlgebra H) :
    diracBottOperator S hSl hSc τ hc hτ (q (a + b)) -
        (diracBottOperator S hSl hSc τ hc hτ (q a) +
          diracBottOperator S hSl hSc τ hc hτ (q b)) ∈
      range (diracBottTarget S hSl hSc).compactsInclusion := by
  have h := diracBottOperator_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
    (q (a + b)) (q a + q b) (by rw [map_add, hq, hq, hq])
  rwa [show diracBottOperator S hSl hSc τ hc hτ (q a + q b) =
    diracBottOperator S hSl hSc τ hc hτ (q a) + diracBottOperator S hSl hSc τ hc hτ (q b) from
      map_add (extensionOperatorHom τ hc hτ) (q a) (q b)] at h

include hDl hDc hμ hmotion hl hcc hq in
theorem diracBottLift_smul (c : ℂ) (a : HilbertAlgebra H) :
    diracBottOperator S hSl hSc τ hc hτ (q (c • a)) -
        c • diracBottOperator S hSl hSc τ hc hτ (q a) ∈
      range (diracBottTarget S hSl hSc).compactsInclusion := by
  have h := diracBottOperator_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
    (q (c • a)) (c • q a) (by rw [map_smul, hq, hq])
  rwa [show diracBottOperator S hSl hSc τ hc hτ (c • q a) =
    c • diracBottOperator S hSl hSc τ hc hτ (q a) from
      map_smul (extensionOperatorHom τ hc hτ) c (q a)] at h

include hDl hDc hμ hmotion hl hcc hq in
theorem diracBottLift_star (a : HilbertAlgebra H) :
    diracBottOperator S hSl hSc τ hc hτ (q (star a)) -
        star (diracBottOperator S hSl hSc τ hc hτ (q a)) ∈
      range (diracBottTarget S hSl hSc).compactsInclusion := by
  have h := diracBottOperator_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
    (q (star a)) (star (q a)) (by rw [map_star, hq, hq])
  rwa [show diracBottOperator S hSl hSc τ hc hτ (star (q a)) =
    star (diracBottOperator S hSl hSc τ hc hτ (q a)) from
      map_star (extensionOperatorHom τ hc hτ) (q a)] at h

include hDl hDc hμ hmotion hl hcc hq in
theorem diracBottLift_equivariant (g : G) (a : HilbertAlgebra H) :
    multiplierAction (diracBottTarget S hSl hSc).module g
          (diracBottOperator S hSl hSc τ hc hτ (q a)) -
        diracBottOperator S hSl hSc τ hc hτ (q (hilbertAlgebraAction S g a)) ∈
      range (diracBottTarget S hSl hSc).compactsInclusion := by
  rw [multiplierAction_diracBottOperator τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc]
  refine diracBottOperator_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
    _ _ ?_
  refine (diracQuotient_equivariant D hDl hDc τ hc hτ hmotion (μ s g) (q a)).trans ?_
  refine (congrArg (hilbertAlgebraAction D (μ s g)) (hq a)).trans ?_
  exact (hilbertAlgebraAction_endpoint D μ s S hl hcc g a).trans (hq _).symm

end Bost.Amenable.HigsonKasparov
