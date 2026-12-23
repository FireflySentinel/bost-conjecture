module

public import Bost.Amenable.HigsonKasparovBoundedContinuity
public import Bost.Amenable.HigsonKasparovWeylVonNeumann

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

attribute [local irreducible] monomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*}

theorem norm_actionOfBounded_diagonalizable [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A)
    (hd : WeylVonNeumann.Diagonalizable A) (c : Mode (⊤ : Submodule ℝ H) →₀ ℂ) :
    ‖actionOfBounded c A‖ ≤
      ‖A‖*‖actMap ⊤ (⊤ : Submodule ℝ H).subtype c‖ := by
  obtain ⟨κ,b,μ,he⟩ := hd
  let E : Diagonalization (⊤ : Submodule ℝ H) (⊤ : Submodule ℝ H).subtype κ :=
    ⟨b,fun _ => 1,fun _ => trivial,fun i => (one_smul ℝ (b i)).symm,fun _ _ => rfl⟩
  refine E.norm_actMap_le _ μ he (fun x y => hA.isSymmetric x y) (norm_nonneg A) (fun i => ?_) c
  change |μ i| ≤ ‖A‖*|(1:ℝ)|
  have hb : ‖b i‖=1 := b.orthonormal.1 i
  have h := A.le_opNorm (b i)
  rw [he,norm_smul,hb,Real.norm_eq_abs,mul_one,mul_one] at h
  rwa [abs_one,mul_one]

theorem norm_bounded_action_le [CompleteSpace H] [SeparableSpace H] (t : H →L[ℝ] H)
    (ht : IsSelfAdjoint t) (c : Mode D →₀ ℂ) :
    ‖actMap D ((t : H →ₗ[ℝ] H) ∘ₗ D.subtype) c‖ ≤ ‖t‖*‖actMap D D.subtype c‖ := by
  have hB : actMap D D.subtype c=
      actMap ⊤ (⊤ : Submodule ℝ H).subtype (Finsupp.mapDomain topMode c) :=
    actMap_top LinearMap.id c
  rw [actMap_top,hB]
  set d := Finsupp.mapDomain (topMode (D:=D)) c
  set b := ‖actMap ⊤ (⊤ : Submodule ℝ H).subtype d‖
  change ‖actionOfBounded d t‖ ≤ ‖t‖*b
  have hb : 0 ≤ b := norm_nonneg _
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ/(2*b+1)
  have hε : 0<ε := div_pos hδ (by positivity)
  obtain ⟨A,K,hAd,hAs,hKd,hKs,hsum,hle,hK⟩ := WeylVonNeumann.weyl_vonNeumann ht hε
  have hAn : ‖A‖ ≤ ‖t‖+ε := by
    have h : A=t-∑' n,K n := by
      rw [hK.tsum_eq,sub_sub_cancel]
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_tsum_le_tsum_norm hsum).trans hle))
  have hL := hK.map (actionOfBounded d) (continuous_actionOfBounded d)
  have hKb (n : ℕ) : ‖actionOfBounded d (K n)‖ ≤ ‖K n‖*b :=
    norm_actionOfBounded_diagonalizable (K n) (hKs n) (hKd n) d
  have hsK : Summable fun n => ‖actionOfBounded d (K n)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hKb (hsum.mul_right b)
  have h₁ : ‖actionOfBounded d (t-A)‖ ≤ ε*b := by
    rw [← hL.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsK).trans ?_
    refine (hsK.tsum_le_tsum hKb (hsum.mul_right b)).trans ?_
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hle hb
  have h₂ : actionOfBounded d t=actionOfBounded d A+actionOfBounded d (t-A) := by
    rw [← map_add,add_sub_cancel]
  have h₃ := (norm_actionOfBounded_diagonalizable A hAs hAd d).trans
    (mul_le_mul_of_nonneg_right hAn hb)
  have h₄ : ε*(2*b) ≤ δ := by
    have h : ε*(2*b+1)=δ := div_mul_cancel₀ δ (by positivity)
    nlinarith
  rw [h₂]
  refine (norm_add_le _ _).trans ((add_le_add h₃ h₁).trans ?_)
  nlinarith

theorem norm_action_sub_le [CompleteSpace H] [SeparableSpace H] (h₁ h₂ : D →ₗ[ℝ] H)
    (t : H →L[ℝ] H) (ht : IsSelfAdjoint t) (hd : ∀ x : D,h₂ x=h₁ x+t x) (c : Mode D →₀ ℂ) :
    ‖actMap D h₂ c-actMap D h₁ c‖ ≤ ‖t‖*‖actMap D D.subtype c‖ := by
  have he : h₂=h₁+(t : H →ₗ[ℝ] H) ∘ₗ D.subtype := LinearMap.ext hd
  have hf : image D h₂=fun p => image D h₁ p+image D ((t : H →ₗ[ℝ] H) ∘ₗ D.subtype) p := by
    rw [he]
    exact funext (image_add D _ _)
  have h : actMap D h₂ c=actMap D h₁ c+actMap D ((t : H →ₗ[ℝ] H) ∘ₗ D.subtype) c := by
    simp only [actMap,hf,Finsupp.linearCombination_apply,smul_add,Finsupp.sum_add]
  rw [h,add_sub_cancel_left]
  exact norm_bounded_action_le t ht c

end FockSpace

end Bost.Amenable.HigsonKasparov
