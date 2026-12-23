module

public import Bost.Almost.GraphPair
public import Bost.Lafforgue.Homotopy.Sum

@[expose] public section

noncomputable section
open ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (P : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X)) (e : X)

abbrev scalarAugmentRightSpace := (ℂ × X) × (ℂ × X)
abbrev scalarAugmentLeftSpace := (ℂ × Y) × (ℂ × Y)

def scalarAugmentRightMap : scalarAugmentRightSpace (X := X) →L[ℂ] X × X :=
  ((ContinuousLinearMap.snd ℂ ℂ X).comp (ContinuousLinearMap.fst ℂ _ _)).prod
    ((ContinuousLinearMap.snd ℂ ℂ X).comp (ContinuousLinearMap.snd ℂ _ _) -
      (ContinuousLinearMap.toSpanSingleton ℂ e).comp ((ContinuousLinearMap.fst ℂ ℂ X).comp (ContinuousLinearMap.fst ℂ _ _)))

def scalarAugmentRightGraph : Submodule ℂ (scalarAugmentRightSpace (X := X)) :=
  (D.comap (scalarAugmentRightMap e).toLinearMap) ⊓
    ((ContinuousLinearMap.fst ℂ ℂ X).comp (ContinuousLinearMap.snd ℂ _ _)).toLinearMap.ker

omit [CompleteSpace X] in
theorem scalarAugmentRight_mem (x : scalarAugmentRightSpace (X := X)) :
    x ∈ scalarAugmentRightGraph D e ↔ (x.1.2,x.2.2-x.1.1 • e) ∈ D ∧ x.2.1 = 0 := Iff.rfl

def scalarAugmentRightInto : ℂ × D →L[ℂ] scalarAugmentRightGraph D e := by
  let f : ℂ × D →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ _ _
  let u : ℂ × D →L[ℂ] X := (ContinuousLinearMap.fst ℂ X X).comp (D.subtypeL.comp (ContinuousLinearMap.snd ℂ _ _))
  let v : ℂ × D →L[ℂ] X := (ContinuousLinearMap.snd ℂ X X).comp (D.subtypeL.comp (ContinuousLinearMap.snd ℂ _ _))
  exact ((f.prod u).prod ((0 : ℂ × D →L[ℂ] ℂ).prod (v+(ContinuousLinearMap.toSpanSingleton ℂ e).comp f))).codRestrict _ fun x => by
    apply (scalarAugmentRight_mem D e _).2
    change (x.2.val.1,x.2.val.2+x.1 • e-x.1 • e) ∈ D ∧ (0 : ℂ) = 0
    rw [add_sub_cancel_right]
    exact ⟨x.2.property,rfl⟩

def scalarAugmentRightOut : scalarAugmentRightGraph D e →L[ℂ] ℂ × D :=
  (((ContinuousLinearMap.fst ℂ ℂ X).comp (ContinuousLinearMap.fst ℂ _ _)).comp (scalarAugmentRightGraph D e).subtypeL).prod
    (((scalarAugmentRightMap e).comp (scalarAugmentRightGraph D e).subtypeL).codRestrict D fun x => x.property.1)

def scalarAugmentRightEquiv : (ℂ × D) ≃L[ℂ] scalarAugmentRightGraph D e :=
  ContinuousLinearEquiv.equivOfInverse (scalarAugmentRightInto D e) (scalarAugmentRightOut D e)
    (fun _ => Prod.ext rfl (Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))))
    (fun x => Subtype.ext (Prod.ext rfl (Prod.ext x.property.2.symm (sub_add_cancel _ _))))

def scalarAugmentPairing : (ℂ × Y) →L[ℂ] (ℂ × X) →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearComp (ContinuousLinearMap.fst ℂ ℂ Y) (ContinuousLinearMap.fst ℂ ℂ X) +
    P.bilinearComp (ContinuousLinearMap.snd ℂ ℂ Y) (ContinuousLinearMap.snd ℂ ℂ X)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem scalarAugmentPairing_apply (y : ℂ × Y) (x : ℂ × X) : scalarAugmentPairing P y x = y.1*x.1+P y.2 x.2 := rfl

abbrev scalarAugmentLeftGraph := pairingDualGraph (scalarAugmentPairing P) (scalarAugmentRightGraph D e)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem scalarAugmentLeft_mem (y : scalarAugmentLeftSpace (Y := Y)) :
    y ∈ scalarAugmentLeftGraph P D e ↔ (y.1.2,y.2.2) ∈ pairingDualGraph P D ∧ y.2.1 = P y.1.2 e := by
  constructor
  · intro hy
    refine ⟨?_,?_⟩
    · intro x hx
      have hz : ((0,x.1),(0,x.2)) ∈ scalarAugmentRightGraph D e :=
        (scalarAugmentRight_mem D e _).2 ⟨by simpa only [zero_smul,sub_zero] using hx,rfl⟩
      have h := hy _ hz
      change y.2.1*0+P y.2.2 x.1 = y.1.1*0+P y.1.2 x.2 at h
      simpa only [mul_zero,zero_add] using h
    · have hz : ((1,(0:X)),(0,e)) ∈ scalarAugmentRightGraph D e :=
        (scalarAugmentRight_mem D e _).2 ⟨by simpa only [one_smul,sub_self] using (show ((0,0) : X × X) ∈ D from D.zero_mem),rfl⟩
      have h := hy _ hz
      change y.2.1*1+P y.2.2 0 = y.1.1*0+P y.1.2 e at h
      simpa only [mul_one,mul_zero,map_zero,add_zero,zero_add] using h
  · rintro ⟨hy,hc⟩ x hx
    obtain ⟨hx,h0⟩ := (scalarAugmentRight_mem D e x).1 hx
    have h := hy _ hx
    change P y.2.2 x.1.2 = P y.1.2 (x.2.2-x.1.1 • e) at h
    change y.2.1*x.1.1+P y.2.2 x.1.2 = y.1.1*x.2.1+P y.1.2 x.2.2
    rw [hc,h0,h,map_sub,map_smul,mul_comm (P y.1.2 e),smul_eq_mul,mul_zero,zero_add]
    abel

def scalarAugmentLeftInto : ℂ × pairingDualGraph P D →L[ℂ] scalarAugmentLeftGraph P D e := by
  let f : ℂ × pairingDualGraph P D →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ _ _
  let u : ℂ × pairingDualGraph P D →L[ℂ] Y := (ContinuousLinearMap.fst ℂ Y Y).comp ((pairingDualGraph P D).subtypeL.comp (ContinuousLinearMap.snd ℂ _ _))
  let v : ℂ × pairingDualGraph P D →L[ℂ] Y := (ContinuousLinearMap.snd ℂ Y Y).comp ((pairingDualGraph P D).subtypeL.comp (ContinuousLinearMap.snd ℂ _ _))
  exact ((f.prod u).prod (((P.flip e).comp u).prod v)).codRestrict _ fun x => by
    apply (scalarAugmentLeft_mem P D e _).2
    exact ⟨x.2.property,rfl⟩

def scalarAugmentLeftOut : scalarAugmentLeftGraph P D e →L[ℂ] ℂ × pairingDualGraph P D :=
  (((ContinuousLinearMap.fst ℂ ℂ Y).comp (ContinuousLinearMap.fst ℂ _ _)).comp (scalarAugmentLeftGraph P D e).subtypeL).prod
    (((((ContinuousLinearMap.snd ℂ ℂ Y).comp (ContinuousLinearMap.fst ℂ _ _)).prod
      ((ContinuousLinearMap.snd ℂ ℂ Y).comp (ContinuousLinearMap.snd ℂ _ _))).comp (scalarAugmentLeftGraph P D e).subtypeL).codRestrict _ fun x =>
        (scalarAugmentLeft_mem P D e x.val).1 x.property |>.1)

def scalarAugmentLeftEquiv : (ℂ × pairingDualGraph P D) ≃L[ℂ] scalarAugmentLeftGraph P D e :=
  ContinuousLinearEquiv.equivOfInverse (scalarAugmentLeftInto P D e) (scalarAugmentLeftOut P D e)
    (fun _ => rfl)
    (fun x => Subtype.ext (Prod.ext rfl (Prod.ext ((scalarAugmentLeft_mem P D e x.val).1 x.property).2.symm rfl)))

omit [CompleteSpace X] [CompleteSpace Y] in
theorem scalarAugment_equiv_pairing (y : ℂ × pairingDualGraph P D) (x : ℂ × D) :
    scalarAugmentPairing P (scalarAugmentLeftEquiv P D e y).val.1 (scalarAugmentRightEquiv D e x).val.1 =
      y.1*x.1+P y.2.val.1 x.2.val.1 := rfl

end Bost.Lafforgue
