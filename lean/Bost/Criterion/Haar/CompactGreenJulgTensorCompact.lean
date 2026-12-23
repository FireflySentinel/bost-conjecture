module

public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Existence.TensorCreationAdjoint
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic Statement Set

variable {G B C : Type*} [Group G] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (c : KasparovCycle β γ) (M : HilbertModule ℂ B) (hM : M.CountablyGenerated)

local notation "N" => c.E.hilbert
local notation "W" => c.tensorHilbert M
local notation "T" => c.generalTensorCreation M
local notation "T⋆" => c.generalTensorCreationAdjoint M
local notation "amp" => c.tensorAmpHom M

variable (hC : ∀ b : B, c.representation b ∈ c.E.hilbert.compactOperators)

include hM hC in
theorem greenTensorCreation_compact (x : M.V) :
    (T) x ∈ (N).mixedCompactOperators (W) := by
  let S := ((N).mixedCompactOperators (W)).comap (T).toLinearMap
  have hs : IsClosed (S : Set M.V) := (Submodule.isClosed_topologicalClosure _).preimage (T).continuous
  obtain ⟨v,hv⟩ := hM
  have h : Submodule.span ℂ {p : M.V | ∃ i a, M.right a (v i)=p} ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,a,rfl⟩
    change (T) (M.right a (v i)) ∈ (N).mixedCompactOperators (W)
    have he : (T) (M.right a (v i))=((T) (v i)).comp (c.representation a) := by
      ext b
      exact c.generalTensorCreation_balanced M a (v i) b
    rw [he]
    exact (N).comp_compact_mem_mixedCompact (W) ((T) (v i))
      (c.generalTensorCreation_right M (v i)) (hC a)
  exact closure_minimal h hs (hv x)

include hM hC in
theorem greenTensorAmp_compact {S : M.adjointable} (hS : S.val ∈ M.compactOperators) :
    ((amp) S).val ∈ (W).compactOperators := by
  let L : M.adjointable →L[ℂ] ((W).V →L[ℂ] (W).V) :=
    LinearMap.mkContinuous ((W).adjointable.toSubmodule.subtype.comp (amp).toAlgHom.toLinearMap)
      1 (fun a => by
        change ‖((amp) a).val‖ ≤ 1 * ‖a‖
        rw [one_mul]
        exact c.tensorAmp_norm_le M a)
  change L S ∈ (W).compactOperators
  refine M.mapsTo_compact_of_adjointable (W) L (fun x y => ?_) hS
  change ((amp) (M.adjointableRankOne x y)).val ∈ (W).compactOperators
  rw [c.tensorAmpRankOne]
  exact (W).precomp_mixedCompact (N) (W) ((T⋆) y) ((T) y)
    (fun a b => by rw [← (N).inner_star,← (W).inner_star,c.generalTensorCreation_isAdjoint M])
    (greenTensorCreation_compact c M hM hC x)

end Bost.Criterion.Haar
