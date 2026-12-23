module

public import Bost.KK.RealCStar.InverseSqrt
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section
open scoped unitInterval

namespace Bost.KK.RealCStar

variable {N D Q : Type*} [NormedRing N] [NormedAlgebra ℝ N] [CompleteSpace N]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [StarRing D] [StarModule ℝ D] [ContinuousStar D]
  [NormedRing Q] [NormedAlgebra ℝ Q] [CompleteSpace Q]
  (φ : N →ₐ[ℝ] D) (q : N →ₐ[ℝ] Q)
  (hφ : Continuous φ) (hq : Continuous q)
  (hφn : ∀ a : N, ‖φ a‖ ≤ ‖a‖) (hqn : ∀ a : N, ‖q a‖ ≤ ‖a‖)
  (F G b : N) (Γ : D)


private def r (t : I) : ℝ := (1-(t : ℝ))*(t : ℝ)
private theorem r_nonneg (t : I) : 0 ≤ r t := mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1
private theorem r_le (t : I) : r t ≤ 1/4 := by dsimp [r]; nlinarith [sq_nonneg ((t:ℝ)-1/2)]
private theorem continuous_r : Continuous r :=
  (continuous_const.sub continuous_subtype_val).mul continuous_subtype_val

include hφ hq hφn hqn in
theorem exists_normalizedPath (hb : ‖b‖ < 3) (hbS : IsSelfAdjoint (φ b)) (hbΓ : Commute Γ (φ b))
    (hFS : IsSelfAdjoint (φ F)) (hGS : IsSelfAdjoint (φ G))
    (hFΓ : Γ*φ F = -(φ F*Γ)) (hGΓ : Γ*φ G = -(φ G*Γ))
    (hFq : q F*q F=1) (hGq : q G*q G=1) (hbq : q b = (q F-q G)^2) :
    ∃ H : C(I,N), H 0 = F ∧ H 1 = G ∧ ∀ t, IsSelfAdjoint (φ (H t)) ∧
      Γ*φ (H t) = -(φ (H t)*Γ) ∧ q (H t)*q (H t)=1 := by
  let X (t : I) := r t • b
  let S (t : I) := (1-(t:ℝ)) • F+(t:ℝ) • G
  let U (t : I) := inverseSqrtOneSub (X t)
  let H (t : I) := (1/2 : ℝ) • (S t*U t+U t*S t)
  have hX : Continuous X := continuous_r.smul continuous_const
  have hS : Continuous S := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)
  have hXn (t : I) : ‖X t‖ < 1 := calc
    ‖X t‖ ≤ ‖r t‖*‖b‖ := norm_smul_le _ _
    _ ≤ (1/4)*‖b‖ := by rw [Real.norm_of_nonneg (r_nonneg t)]; gcongr; exact r_le t
    _ < 1 := by linarith
  have hUn : Continuous U := by
    exact continuousOn_univ.mp (continuousOn_inverseSqrtOneSub.comp hX.continuousOn fun t _ => hXn t)
  have hH : Continuous H := ((hS.mul hUn).add (hUn.mul hS)).const_smul _
  have hH₀ : H 0 = F := by
    change (1/2:ℝ) • (((1-(0:ℝ)) • F+(0:ℝ) • G)*inverseSqrtOneSub (r 0 • b)+
      inverseSqrtOneSub (r 0 • b)*((1-(0:ℝ)) • F+(0:ℝ) • G))=F
    simp only [r,show ((0 : I) : ℝ) = 0 from rfl,mul_zero,sub_zero,one_smul,zero_smul,add_zero,inverseSqrtOneSub_zero,mul_one,one_mul]
    rw [← two_smul ℝ,smul_smul]; norm_num
  have hH₁ : H 1 = G := by
    change (1/2:ℝ) • (((1-(1:ℝ)) • F+(1:ℝ) • G)*inverseSqrtOneSub (r 1 • b)+
      inverseSqrtOneSub (r 1 • b)*((1-(1:ℝ)) • F+(1:ℝ) • G))=G
    simp only [r,show ((1 : I) : ℝ) = 1 from rfl,sub_self,zero_smul,one_smul,zero_add,inverseSqrtOneSub_zero,mul_one,one_mul]
    rw [← two_smul ℝ,smul_smul]; norm_num
  refine ⟨⟨H,hH⟩,hH₀,hH₁,?_⟩
  intro t
  have hφXn := (hφn (X t)).trans_lt (hXn t)
  have hqXn := (hqn (X t)).trans_lt (hXn t)
  have hφX : IsSelfAdjoint (φ (X t)) := by
    rw [show φ (X t) = r t • φ b from map_smul φ _ _]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) hbS
  have hφS : IsSelfAdjoint (φ (S t)) := by
    dsimp [S]
    rw [map_add,map_smul,map_smul]
    exact (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hFS).add (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hGS)
  have hφU : IsSelfAdjoint (φ (U t)) := by
    rw [show φ (U t)=inverseSqrtOneSub (φ (X t)) from map_inverseSqrtOneSub φ hφ (hXn t) hφXn]
    exact inverseSqrtOneSub_sa hφXn hφX
  have hΓX : Commute Γ (φ (X t)) := by
    rw [show φ (X t) = r t • φ b from map_smul φ _ _]
    exact hbΓ.smul_right _
  have hΓU : Commute Γ (φ (U t)) := by
    rw [show φ (U t)=inverseSqrtOneSub (φ (X t)) from map_inverseSqrtOneSub φ hφ (hXn t) hφXn]
    exact commute_inverseSqrtOneSub hφXn hΓX
  have hΓS : Γ*φ (S t) = -(φ (S t)*Γ) := by
    dsimp [S]
    rw [map_add,map_smul,map_smul,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      hFΓ,hGΓ,smul_neg,smul_neg,neg_add]
  have hφH : φ (H t) = (1/2:ℝ) • (φ (S t)*φ (U t)+φ (U t)*φ (S t)) := by dsimp [H]; rw [map_smul,map_add,map_mul,map_mul]
  change IsSelfAdjoint (φ (H t)) ∧ Γ * φ (H t) = -(φ (H t) * Γ) ∧ q (H t) * q (H t) = 1
  have hHS : IsSelfAdjoint (φ (H t)) := by
    rw [hφH,IsSelfAdjoint,star_smul,star_trivial,star_add,star_mul,star_mul,hφU.star_eq,hφS.star_eq,add_comm]
  have hHOdd : Γ*φ (H t)=-(φ (H t)*Γ) := by
    rw [hφH,mul_smul_comm,smul_mul_assoc,←smul_neg]
    congr 1
    rw [mul_add,add_mul,←mul_assoc Γ,←mul_assoc Γ,hΓS,hΓU.eq,neg_mul,mul_assoc (φ (U t)),hΓS,mul_neg,←neg_add]
    noncomm_ring
    rw [hΓU.eq]
    abel
  refine ⟨hHS,hHOdd,?_⟩
  have hqS : q (S t)=(1-(t:ℝ)) • q F+(t:ℝ) • q G := by dsimp [S]; rw [map_add,map_smul,map_smul]
  have hqX : q (X t)=r t • (q F-q G)^2 := by dsimp [X]; rw [map_smul,hbq]
  have he : q (S t)*q (S t)=1-q (X t) := by
    rw [hqS,hqX,pow_two,sub_mul,mul_sub,mul_sub,hFq,hGq]
    simp only [add_mul,mul_add,smul_mul_smul_comm,hFq,hGq,r,smul_sub]
    module
  have hqu : q (U t)=inverseSqrtOneSub (q (X t)) := map_inverseSqrtOneSub q hq (hXn t) hqXn
  have hqC : Commute (q (S t)) (q (X t)) := by
    have h : q (X t)=1-q (S t)*q (S t) := by rw [he,sub_sub_cancel]
    rw [h]
    exact (Commute.one_right _).sub_right ((Commute.refl _).mul_right (Commute.refl _))
  have hqU : Commute (q (S t)) (q (U t)) := by rw [hqu]; exact commute_inverseSqrtOneSub hqXn hqC
  have hqH : q (H t)=q (S t)*q (U t) := by
    dsimp [H]
    rw [map_smul,map_add,map_mul,map_mul,←hqU.eq,←two_smul ℝ,smul_smul]
    norm_num
  change q (H t)*q (H t)=1
  rw [hqH]
  have hInv := inverseSqrtOneSub_mul_self (q (X t)) hqXn
  rw [← hqu,←he] at hInv
  calc (q (S t)*q (U t))*(q (S t)*q (U t)) = q (U t)*(q (U t))*(q (S t)*q (S t)) := by
        rw [hqU.eq]
        calc _ = q (U t)*(q (S t)*q (U t))*q (S t) := by noncomm_ring
          _ = _ := by rw [hqU.eq]; noncomm_ring
    _ = 1 := hInv

end Bost.KK.RealCStar
