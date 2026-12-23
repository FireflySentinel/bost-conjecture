module

public import Definitions.Analytic.Unitization

public import Mathlib.Analysis.Normed.Algebra.UnitizationL1
public import Mathlib.Topology.Algebra.Algebra

@[expose] public noncomputable section

namespace Bost.Analytic

open WithLp

variable (𝕜 : Type*) [NormedField 𝕜] {I : Type*} [NonUnitalNormedRing I] [NormedSpace 𝕜 I]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]

def scalarSection : 𝕜 →A[𝕜] BanachUnitization 𝕜 I where
  toAlgHom := Algebra.ofId 𝕜 _
  cont := continuous_algebraMap 𝕜 _

@[simp] theorem scalarQuotient_section :
    (scalarQuotient 𝕜 (I := I)).comp (scalarSection 𝕜) =
      ContinuousAlgHom.id 𝕜 𝕜 := rfl

@[simp] theorem scalarQuotient_apply (a : BanachUnitization 𝕜 I) :
    scalarQuotient 𝕜 a = (ofLp a).fst := rfl

@[simp] theorem scalarQuotient_includeIdeal (a : I) :
    scalarQuotient 𝕜 (includeIdeal 𝕜 a) = 0 := rfl

@[simp] theorem includeIdeal_second (a : I) :
    (ofLp (includeIdeal 𝕜 a)).snd = a := rfl

@[simp] theorem includeIdeal_norm (a : I) :
    ‖includeIdeal 𝕜 a‖ = ‖a‖ := unitization_norm_inr a

theorem scalarQuotient_norm_le (a : BanachUnitization 𝕜 I) :
    ‖scalarQuotient 𝕜 a‖ ≤ ‖a‖ := by
  rw [scalarQuotient_apply, unitization_norm_def]
  exact le_add_of_nonneg_right (norm_nonneg _)

@[simp] theorem scalarSection_norm (r : 𝕜) : ‖scalarSection 𝕜 (I := I) r‖ = ‖r‖ := by
  rw [unitization_norm_def]
  change ‖r‖ + ‖(0 : I)‖ = ‖r‖
  rw [norm_zero, add_zero]

def unitizationEquiv (f : I ≃+* I) (hf : ∀ (r : 𝕜) (a : I), f (r • a) = r • f a) :
    BanachUnitization 𝕜 I ≃+* BanachUnitization 𝕜 I where
  toFun a := toLp 1 ⟨(ofLp a).fst, f (ofLp a).snd⟩
  invFun a := toLp 1 ⟨(ofLp a).fst, f.symm (ofLp a).snd⟩
  left_inv a := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact f.symm_apply_apply _
  right_inv a := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact f.apply_symm_apply _
  map_add' a b := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · exact map_add f _ _
  map_mul' a b := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · change f (((ofLp a) * (ofLp b)).snd) =
        ((⟨(ofLp a).fst, f (ofLp a).snd⟩ : Unitization 𝕜 I) *
          ⟨(ofLp b).fst, f (ofLp b).snd⟩).snd
      simp only [Unitization.snd_mul, map_add, map_mul, hf]

@[simp] theorem unitizationEquiv_first (f : I ≃+* I) (hf)
    (a : BanachUnitization 𝕜 I) :
    (ofLp (unitizationEquiv 𝕜 f hf a)).fst = (ofLp a).fst := rfl

@[simp] theorem unitizationEquiv_second (f : I ≃+* I) (hf)
    (a : BanachUnitization 𝕜 I) :
    (ofLp (unitizationEquiv 𝕜 f hf a)).snd = f (ofLp a).snd := rfl

end Bost.Analytic
