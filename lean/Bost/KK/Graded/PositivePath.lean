module

public import Bost.KK.Graded.AutomorphismEvenPartition
public import Bost.KK.RealCStar.InverseSqrt
public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.KK.Graded

open Bost.KK.RealCStar

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (J : OAI.Pureness.ClosedStarIdeal D) (Γ : D →⋆ₐ[ℂ] D)
    (Γ' : J.Quotient →⋆ₐ[ℂ] J.Quotient)

local notation "q" => J.quotientStarHom
local instance pathRealD : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ ℂ _
local instance pathRealQ : NormedAlgebra ℝ J.Quotient := NormedAlgebra.restrictScalars ℝ ℂ _
local instance pathTowerD : IsScalarTower ℝ ℂ D :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance pathTowerQ : IsScalarTower ℝ ℂ J.Quotient :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance pathStarRealD : StarModule ℝ D where
  star_smul r x := by
    change star ((r:ℂ) • x)=(r:ℂ) • star x
    rw [star_smul,Complex.star_def,Complex.conj_ofReal]

private theorem exists_evenSmallLift (hΓ : Function.Involutive Γ)
    (hΓq : ∀ x, (q) (Γ x)=Γ' ((q) x)) (F G : D)
    (hFs : IsSelfAdjoint F) (hGs : IsSelfAdjoint G)
    (hFΓ : Γ F=-F) (hGΓ : Γ G=-G) (hFq : (q) F*(q) F=1) (hGq : (q) G*(q) G=1)
    (hPos : 0≤(q) (F*G+G*F)) :
    ∃ b : D, IsSelfAdjoint b ∧ Γ b=b ∧ ‖b‖<3 ∧ (q) b=((q) F-(q) G)^2 := by
  let δ := ((q) F-(q) G)^2
  have hd : IsSelfAdjoint ((q) F-(q) G) := (hFs.map (q)).sub (hGs.map (q))
  have hδ : 0≤δ := by
    simpa only [hd.star_eq,pow_two,δ] using star_mul_self_nonneg ((q) F-(q) G)
  have hδs : IsSelfAdjoint δ := hδ.isSelfAdjoint
  have hδΓ : Γ' δ=δ := by
    have hF : Γ' ((q) F)=-((q) F) := by rw [← hΓq,hFΓ,map_neg]
    have hG : Γ' ((q) G)=-((q) G) := by rw [← hΓq,hGΓ,map_neg]
    have he : -((q) F)- -((q) G)= -((q) F-(q) G) := by abel
    rw [show δ=((q) F-(q) G)^2 from rfl,map_pow,map_sub,hF,hG,he,neg_sq]
  have hδB : ‖δ‖≤2 := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap δ (by norm_num) hδ).mpr
    have he : δ = 1+1-(q) (F*G+G*F) := by
      rw [show δ=((q) F-(q) G)^2 from rfl,pow_two,map_add,map_mul,map_mul,
        sub_mul,mul_sub,mul_sub,hFq,hGq]
      abel
    rw [he,map_ofNat]
    exact (sub_le_self _ hPos).trans_eq (by norm_num)
  obtain ⟨v,hv,hvN⟩ := J.quotient_norm_lt_rep δ (show 0<(1:ℝ) by norm_num)
  have hv' : (q) v=δ := hv
  let v' := (1/2:ℝ) • (v+star v)
  have hv'S : IsSelfAdjoint v' := by
    change star ((1/2:ℝ) • (v+star v))=_
    rw [star_smul,star_trivial,star_add,star_star,add_comm]
  have hv'Q : (q) v'=δ := by
    change (q) (((1/2:ℝ):ℂ) • (v+star v))=δ
    rw [map_smul,map_add,map_star,hv',hδs.star_eq,←two_smul ℂ,smul_smul]
    norm_num
  have hv'N : ‖v'‖<3 := calc
    ‖v'‖ ≤ ‖(1/2:ℝ)‖*‖v+star v‖ := norm_smul_le _ _
    _ ≤ (1/2)*(‖v‖+‖v‖) := by
      rw [Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [norm_star])) (by norm_num)
    _ < 3 := by linarith
  let b := evenPart Γ v'
  have hHalf : (1/2:ℂ)=((1/2:ℝ):ℂ) := by norm_num
  have hbS : IsSelfAdjoint b := by
    have hvSa := hv'S.add (hv'S.map Γ)
    unfold b evenPart
    rw [hHalf]
    change IsSelfAdjoint ((1/2:ℝ) • (v'+Γ v'))
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) hvSa
  have hbQ : (q) b=δ := by
    change (q) ((1/2:ℂ) • (v'+Γ v'))=δ
    rw [map_smul,map_add,hΓq,hv'Q,hδΓ,←two_smul ℂ,smul_smul]
    norm_num
  have hbN : ‖b‖<3 := calc
    ‖b‖ ≤ ‖(1/2:ℝ)‖*‖v'+Γ v'‖ := by
      unfold b evenPart
      rw [hHalf]
      change ‖(1/2:ℝ) • (v'+Γ v')‖ ≤ _
      exact norm_smul_le _ _
    _ ≤ (1/2)*(‖v'‖+‖v'‖) := by
      rw [Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add_right (NonUnitalStarAlgHom.norm_apply_le Γ v') _)) (by norm_num)
    _ < 3 := by linarith
  exact ⟨b,hbS,evenPart_fixed Γ hΓ v',hbN,hbQ⟩

private def interpolateScale (t : I) : ℝ := (1-(t:ℝ))*(t:ℝ)

private theorem interpolateScale_mem (t : I) : interpolateScale t ∈ Set.Icc (0:ℝ) (1/4) :=
  ⟨mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1,by
    unfold interpolateScale
    nlinarith [sq_nonneg ((t:ℝ)-1/2)]⟩

private theorem interpolateScale_continuous : Continuous interpolateScale :=
  (continuous_const.sub continuous_subtype_val).mul continuous_subtype_val

theorem exists_gradedPositivePath {K : Type*} (τ : K → J.Quotient →⋆ₐ[ℂ] J.Quotient)
    (hΓ : Function.Involutive Γ) (hΓq : ∀ x, (q) (Γ x)=Γ' ((q) x)) (F G : D)
    (hFs : IsSelfAdjoint F) (hGs : IsSelfAdjoint G)
    (hFΓ : Γ F=-F) (hGΓ : Γ G=-G) (hFq : (q) F*(q) F=1) (hGq : (q) G*(q) G=1)
    (hFτ : ∀ g, τ g ((q) F)=(q) F) (hGτ : ∀ g, τ g ((q) G)=(q) G)
    (hPos : 0≤(q) (F*G+G*F)) :
    ∃ L : C(I,D), L 0=F ∧ L 1=G ∧ ∀ t, IsSelfAdjoint (L t) ∧ Γ (L t)= -L t ∧
      (q) (L t)*(q) (L t)=1 ∧ ∀ g, τ g ((q) (L t))=(q) (L t) := by
  obtain ⟨b,hbS,hbΓ,hbN,hbQ⟩ := exists_evenSmallLift J Γ Γ' hΓ hΓq F G hFs hGs hFΓ hGΓ hFq hGq hPos
  let X (t : I) := interpolateScale t • b
  let S (t : I) := (1-(t:ℝ)) • F+(t:ℝ) • G
  let U (t : I) := inverseSqrtOneSub (X t)
  let L (t : I) := (1/2 : ℝ) • (S t*U t+U t*S t)
  have hX : Continuous X := interpolateScale_continuous.smul continuous_const
  have hS : Continuous S := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)
  have hXN (t : I) : ‖X t‖<1 := calc
    ‖X t‖ ≤ ‖interpolateScale t‖*‖b‖ := norm_smul_le _ _
    _ ≤ (1/4)*‖b‖ := by
      rw [Real.norm_of_nonneg (interpolateScale_mem t).1]
      exact mul_le_mul_of_nonneg_right (interpolateScale_mem t).2 (norm_nonneg b)
    _ < 1 := by linarith
  have hU : Continuous U := continuousOn_univ.mp
    (continuousOn_inverseSqrtOneSub.comp hX.continuousOn fun t _ => hXN t)
  have hL : Continuous L := ((hS.mul hU).add (hU.mul hS)).const_smul _
  have hL₀ : L 0=F := by
    change (1/2:ℝ) • (((1-(0:ℝ)) • F+(0:ℝ) • G)*inverseSqrtOneSub (interpolateScale 0 • b)+
      inverseSqrtOneSub (interpolateScale 0 • b)*((1-(0:ℝ)) • F+(0:ℝ) • G))=F
    simp only [interpolateScale,show ((0 : I):ℝ)=0 from rfl,sub_zero,mul_zero,one_smul,zero_smul,
      add_zero,inverseSqrtOneSub_zero,mul_one,one_mul,←two_smul ℝ,smul_smul]
    norm_num
  have hL₁ : L 1=G := by
    change (1/2:ℝ) • (((1-(1:ℝ)) • F+(1:ℝ) • G)*inverseSqrtOneSub (interpolateScale 1 • b)+
      inverseSqrtOneSub (interpolateScale 1 • b)*((1-(1:ℝ)) • F+(1:ℝ) • G))=G
    simp only [interpolateScale,show ((1 : I):ℝ)=1 from rfl,sub_self,one_smul,zero_smul,
      zero_add,inverseSqrtOneSub_zero,mul_one,one_mul,←two_smul ℝ,smul_smul]
    norm_num
  refine ⟨⟨L,hL⟩,hL₀,hL₁,fun t => ?_⟩
  let Γr : D →ₐ[ℝ] D := (Γ.restrictScalars ℝ).toAlgHom
  let qr : D →ₐ[ℝ] J.Quotient := ((q).restrictScalars ℝ).toAlgHom
  have hXS : IsSelfAdjoint (X t) := IsSelfAdjoint.smul (IsSelfAdjoint.all _) hbS
  have hSS : IsSelfAdjoint (S t) :=
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hFs).add (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hGs)
  have hUS : IsSelfAdjoint (U t) := inverseSqrtOneSub_sa (hXN t) hXS
  have hLS : IsSelfAdjoint (L t) := by
    change star ((1/2:ℝ) • (S t*U t+U t*S t))=_
    rw [star_smul,star_trivial,star_add,star_mul,star_mul,hSS.star_eq,hUS.star_eq,add_comm]
  have hΓX : Γr (X t)=X t := by
    change Γr (interpolateScale t • b)=_
    rw [map_smul,show Γr b=b from hbΓ]
  have hΓS : Γr (S t)=-S t := by
    change Γr ((1-(t:ℝ)) • F+(t:ℝ) • G)=_
    rw [map_add,map_smul,map_smul,show Γr F=-F from hFΓ,show Γr G=-G from hGΓ,smul_neg,smul_neg,←neg_add]
  have hΓc : Continuous Γr := AddMonoidHomClass.continuous_of_bound Γ 1
    (fun x => (NonUnitalStarAlgHom.norm_apply_le Γ x).trans_eq (one_mul _).symm)
  have hΓU : Γr (U t)=U t := by
    apply (map_inverseSqrtOneSub Γr hΓc (hXN t) (hΓX.symm ▸ hXN t)).trans
    rw [hΓX]
  have hΓL : Γ (L t)=-L t := by
    change Γr ((1/2:ℝ) • (S t*U t+U t*S t))=_
    rw [map_smul,map_add,map_mul,map_mul,hΓS,hΓU,neg_mul,mul_neg,←neg_add,smul_neg]
  have hqXN : ‖qr (X t)‖<1 := (J.quotientMap_norm_le _).trans_lt (hXN t)
  have hqX : qr (X t)=interpolateScale t • ((q) F-(q) G)^2 :=
    (map_smul qr _ _).trans (congrArg (interpolateScale t • ·) hbQ)
  have hqS : qr (S t)=(1-(t:ℝ)) • (q) F+(t:ℝ) • (q) G := by
    change qr ((1-(t:ℝ)) • F+(t:ℝ) • G)=_
    rw [map_add,map_smul,map_smul]
    rfl
  have hqU : qr (U t)=inverseSqrtOneSub (qr (X t)) :=
    map_inverseSqrtOneSub qr J.quotientStarHom_continuous (hXN t) hqXN
  have he : qr (S t)*qr (S t)=1-qr (X t) := by
    rw [hqS,hqX,pow_two,sub_mul,mul_sub,mul_sub,hFq,hGq]
    simp only [add_mul,mul_add,smul_mul_smul_comm,hFq,hGq,interpolateScale,smul_sub]
    module
  have hqComm : Commute (qr (S t)) (qr (U t)) := by
    rw [hqU]
    apply commute_inverseSqrtOneSub hqXN
    rw [show qr (X t)=1-qr (S t)*qr (S t) by rw [he,sub_sub_cancel]]
    exact (Commute.one_right _).sub_right ((Commute.refl _).mul_right (Commute.refl _))
  have hqL : qr (L t)=qr (S t)*qr (U t) := by
    change qr ((1/2:ℝ) • (S t*U t+U t*S t))=_
    rw [map_smul,map_add,map_mul,map_mul,← hqComm.eq]
    module
  have hqSquare : qr (L t)*qr (L t)=1 := by
    rw [hqL]
    have h := inverseSqrtOneSub_mul_self (qr (X t)) hqXN
    rw [← hqU,← he] at h
    calc
      _ = (qr (U t)*qr (S t))*(qr (S t)*qr (U t)) :=
        congrArg (fun v => v*(qr (S t)*qr (U t))) hqComm.eq
      _ = (qr (U t)*qr (S t))*(qr (U t)*qr (S t)) :=
        congrArg (fun v => (qr (U t)*qr (S t))*v) hqComm.eq
      _ = qr (U t)*(qr (S t)*qr (U t))*qr (S t) := by noncomm_ring
      _ = qr (U t)*(qr (U t)*qr (S t))*qr (S t) :=
        congrArg (fun v => qr (U t)*v*qr (S t)) hqComm.eq
      _ = qr (U t)*qr (U t)*(qr (S t)*qr (S t)) := by noncomm_ring
      _ = 1 := h
  refine ⟨hLS,hΓL,hqSquare,fun g => ?_⟩
  let τr : J.Quotient →ₐ[ℝ] J.Quotient := ((τ g).restrictScalars ℝ).toAlgHom
  have hτS : τr (qr (S t))=qr (S t) := by
    rw [hqS,map_add,map_smul,map_smul,show τr ((q) F)=(q) F from hFτ g,
      show τr ((q) G)=(q) G from hGτ g]
  have hτX : τr (qr (X t))=qr (X t) := by
    rw [hqX,map_smul,map_pow,map_sub,show τr ((q) F)=(q) F from hFτ g,
      show τr ((q) G)=(q) G from hGτ g]
  have hτC : Continuous τr := AddMonoidHomClass.continuous_of_bound (τ g) 1
    (fun x => (NonUnitalStarAlgHom.norm_apply_le (τ g) x).trans_eq (one_mul _).symm)
  have hτU : τr (qr (U t))=qr (U t) := by
    rw [hqU]
    exact (map_inverseSqrtOneSub τr hτC hqXN (hτX.symm ▸ hqXN)).trans
      (congrArg inverseSqrtOneSub hτX)
  change τr (qr (L t))=qr (L t)
  rw [hqL,map_mul,hτS,hτU]

end Bost.KK.Graded
