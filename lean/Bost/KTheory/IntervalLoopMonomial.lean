module

public import Bost.KTheory.LoopMonomial
public import Bost.KTheory.MonomialDifference

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec Bost.KTheory.Toeplitz
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι R

set_option backward.isDefEq.respectTransparency false

theorem circleScalar_reverse (t : I) :
    circleScalar (((unitInterval.symm t:I):ℝ):LoopCircle)=(exponentialCircleUnit t).val := by
  rw [circleScalar,fourier_coe_apply]
  change Complex.exp _=Complex.exp _
  have h : ((unitInterval.symm t:I):ℝ)=1-(t:ℝ) := rfl
  rw [h]
  push_cast
  simp only [mul_one,div_one]
  rw [show (2:ℂ)*Real.pi*Complex.I*(1-(t:ℝ))=2*Real.pi*Complex.I+(((-2:ℝ)*Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]
  congr 1
  push_cast
  ring

theorem circle_endpoint_one : (((1:I):ℝ):LoopCircle)=0 := by
  change ((1:ℝ):AddCircle (1:ℝ))=0
  rw [AddCircle.coe_period]

theorem interval_loop_monomial (g : C(X×I,Mˣ)) (x₀ : X)
    (hg0 : ∀ x,g (x,0)=1) (hg1 : ∀ x,g (x,1)=1) (hgref : ∀ t,g (x₀,t)=1) :
    ∃ (n : ℕ) (p : X → {p : Matrix (ι⊕Fin n) (ι⊕Fin n) R // p*p=p}), Continuous p ∧
      ∃ J : C(I×(X×I),(Matrix (ι⊕Fin n) (ι⊕Fin n) R)ˣ),
        (∀ x t,J (0,x,t)=padLoopUnit (Fin n) (g (x,t))) ∧
        (∀ x t,J (1,x,t)=matrixMonomial (p x) (exponentialCircleUnit t)*
          (matrixMonomial (p x₀) (exponentialCircleUnit t))⁻¹) ∧
        (∀ s x,J (s,x,0)=1 ∧ J (s,x,1)=1) ∧
        (∀ x,(∀ t,g (x,t)=1) → p x=p x₀ ∧ ∀ s t,J (s,x,t)=1) := by
  let f : C(X×I,M) := ⟨fun w=>(g (w.1,unitInterval.symm w.2)).val,
    Units.continuous_val.comp (g.continuous.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩
  have hf (x : X) : f (x,0)=f (x,1) := by
    change (g (x,unitInterval.symm 0)).val=(g (x,unitInterval.symm 1)).val
    rw [unitInterval.symm_zero,unitInterval.symm_one,hg1,hg0]
  let F (w : X×LoopCircle) := closedLoopFamily f hf w.1 w.2
  have hF : Continuous F := continuous_eval.comp (((continuous_closedLoopFamily f hf).comp continuous_fst).prodMk continuous_snd)
  have hFu (w : X×LoopCircle) : IsUnit (F w) := by
    obtain ⟨t,ht⟩ := loopCircle_surjective w.2
    have hh : F (w.1,((t:ℝ):LoopCircle))=(g (w.1,unitInterval.symm t)).val := closedLoopFamily_apply f hf w.1 t
    have ht' : ((t:ℝ):LoopCircle)=w.2 := ht
    have hF' : F w=(g (w.1,unitInterval.symm t)).val := by rw [← hh,ht']
    rw [hF']; exact (g (w.1,unitInterval.symm t)).isUnit
  let G : C(X×LoopCircle,Mˣ) := ⟨unitsFamily F hFu,continuous_unitsFamily hF hFu⟩
  have hG (x : X) (t : I) : G (x,((t:ℝ):LoopCircle))=g (x,unitInterval.symm t) := by
    apply Units.ext
    exact (unitsFamily_val F hFu (x,((t:ℝ):LoopCircle))).trans (closedLoopFamily_apply f hf x t)
  have hG0 (x : X) : G (x,0)=1 := by
    have he := hG x 0
    rw [show (((0:I):ℝ):LoopCircle)=0 from rfl,unitInterval.symm_zero,hg1] at he
    exact he
  have hGref (t : LoopCircle) : G (x₀,t)=1 := by
    obtain ⟨s,rfl⟩ := loopCircle_surjective t
    rw [hG,hgref]
  obtain ⟨n,p,hp,hpId,H,hH0,hH1,hHb,hHr⟩ := loop_monomial_homotopy G x₀ hG0 hGref
  let P (x : X) : {p : Matrix (ι⊕Fin n) (ι⊕Fin n) R // p*p=p} := ⟨p x,hpId x⟩
  let e (t : I) : LoopCircle := (((unitInterval.symm t:I):ℝ):LoopCircle)
  have he : Continuous e := (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_subtype_val.comp unitInterval.continuous_symm)
  let J : C(I×(X×I),(Matrix (ι⊕Fin n) (ι⊕Fin n) R)ˣ) :=
    H.comp ⟨fun w=>(w.1,w.2.1,e w.2.2),continuous_fst.prodMk (continuous_snd.fst.prodMk (he.comp continuous_snd.snd))⟩
  refine ⟨n,P,hp.subtype_mk _,J,?_,?_,?_,?_⟩
  · intro x t
    change H (0,x,e t)=_
    rw [hH0,hG,unitInterval.symm_symm]
  · intro x t
    change H (1,x,e t)=_
    have h := hH1 x (e t)
    rw [circleScalar_reverse] at h
    apply (mul_right_cancel (b := matrixMonomial (P x₀) (exponentialCircleUnit t)))
    apply Units.ext
    change (H (1,x,e t)).val*((exponentialCircleUnit t).val•p x₀+(1-p x₀))=_
    rw [h]
    rw [mul_assoc,inv_mul_cancel,mul_one]
    rfl
  · intro s x
    change H (s,x,e 0)=1 ∧ H (s,x,e 1)=1
    have h0 : e 0=0 := by change (((unitInterval.symm (0:I):I):ℝ):LoopCircle)=0; rw [unitInterval.symm_zero]; exact circle_endpoint_one
    have h1 : e 1=0 := by change (((unitInterval.symm (1:I):I):ℝ):LoopCircle)=0; rw [unitInterval.symm_one]; rfl
    rw [h0,h1]
    exact ⟨hHb s x,hHb s x⟩
  · intro x hx
    have hGx (t : LoopCircle) : G (x,t)=1 := by
      obtain ⟨s,rfl⟩ := loopCircle_surjective t
      rw [hG,hx]
    obtain ⟨he,hJ⟩ := hHr x hGx
    exact ⟨Subtype.ext he,fun s t=>hJ s (e t)⟩

end Bost.KTheory
