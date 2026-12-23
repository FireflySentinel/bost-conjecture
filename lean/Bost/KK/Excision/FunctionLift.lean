module

public import Bost.KK.Excision.LiftFunctions
public import Bost.KK.Excision.PositiveSection
public import Bost.Amenable.HigsonKasparovNuclearFunctions
public import Bost.Analytic.C0OpenClosed
public import Bost.KK.SuspensionAlgebra

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder ZeroAtInfty

namespace Bost.KK.Excision

open Bost.Analytic Bost.Amenable.HigsonKasparov.Lifting OAI.WeakPureInfiniteness

universe u

local notation "F" => (ℂ →L[ℂ] ℂ)

theorem exists_positive_section {Y Z : Type u} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] [SecondCountableTopology Z] {i : Z → Y} (hi : IsClosedEmbedding i) :
    ∃ σ : C₀(Z, ℂ) →L[ℂ] C₀(Y, ℂ), (∀ f, ‖σ f‖ ≤ ‖f‖) ∧ (∀ f z, σ f (i z) = f z) ∧
      ∀ f, (∀ z, 0 ≤ f z) → ∀ y, 0 ≤ σ f y := by
  let r : CocompactMap Z Y := ⟨⟨i, hi.continuous⟩, hi.tendsto_cocompact⟩
  let q : C₀(Y, F) →⋆ₙₐ[ℂ] C₀(Z, F) :=
    { toFun := fun f => f.comp r
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  have hq : Function.Surjective q := by
    intro f
    obtain ⟨g, hg⟩ := restrictClosedC0Hom_surjective (𝕜 := ℂ) hi (scalarOut f)
    refine ⟨scalarIn g, ?_⟩
    have h : q (scalarIn g) = scalarIn (scalarOut f) :=
      ZeroAtInftyContinuousMap.ext fun z => congrArg (fun c : ℂ => c • (1 : F))
        (DFunLike.congr_fun hg z)
    rw [h, scalarIn_scalarOut]
  obtain ⟨ψ, hn, hs, hpos⟩ := exists_square_lift (B := C₀(Y, F)) (C := C₀(Z, F))
    (fun o s => @nuclear_zeroAtInfty Z _ _ _ ℂ _ _ _ _ o s) q hq
  let e : C₀(Z, ℂ) →L[ℂ] C₀(Z, F) :=
    Bost.KK.Suspension.constField (ContinuousLinearMap.toSpanSingleton ℂ (1 : F))
  refine ⟨scalarOut.comp (ψ.comp e), fun f => ?_, fun f z => ?_, fun f hf y => ?_⟩
  · have h1 : ‖ψ (scalarIn f)‖ ≤ ‖scalarIn f‖ :=
      (ψ.le_of_opNorm_le hn (scalarIn f)).trans_eq (one_mul _)
    exact (norm_scalarOut_le _).trans (h1.trans (norm_scalarIn_le f))
  · change ψ (scalarIn f) (i z) 1 = f z
    have h : ψ (scalarIn f) (i z) = scalarIn f z := DFunLike.congr_fun (hs (scalarIn f)) z
    rw [h, scalarIn_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  · obtain ⟨g, hg⟩ := scalarIn_square f hf
    obtain ⟨H, hH⟩ := hpos g
    change 0 ≤ scalarOut (ψ (scalarIn f)) y
    rw [hg, hH]
    exact scalarOut_square H y

end Bost.KK.Excision
