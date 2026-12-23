module

public import Bost.KTheory.LaurentApproximation
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy
open Bost.KTheory.Toeplitz

namespace Bost.KTheory


variable {E X : Type*} [NormedRing E] [NormedAlgebra ℝ E] [TopologicalSpace X]

def halfLoopStart (F : C(X×I,Cplx E)) : C(X,Cplx E) :=
  F.comp ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩

def halfLoopEnd (F : C(X×I,Cplx E)) : C(X,Cplx E) :=
  F.comp ⟨fun x => (x,1),continuous_id.prodMk continuous_const⟩

def halfLoopPath (F : C(X×I,Cplx E)) :
    (halfLoopStart F).Homotopy (halfLoopEnd F) :=
  ⟨⟨fun w => F (w.2,w.1),F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,fun _=>rfl,fun _=>rfl⟩

def halfLoopReflectPath (F : C(X×I,Cplx E))
    (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) :
    (halfLoopEnd F).Homotopy (halfLoopStart F) :=
  ⟨⟨fun w => cplxConjugation (F (w.2,unitInterval.symm w.1)),
    cplxConjugation.continuous.comp (F.continuous.comp
      (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst)))⟩,
    fun x => by simpa [halfLoopEnd] using h1 x,
    fun x => by simpa [halfLoopStart] using h0 x⟩

def halfLoopDouble (F : C(X×I,Cplx E))
    (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) : C(X×I,Cplx E) :=
  ((halfLoopPath F).trans (halfLoopReflectPath F h0 h1)).toContinuousMap.comp
    ⟨fun w => (w.2,w.1),continuous_snd.prodMk continuous_fst⟩

theorem halfLoopDouble_closed (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) (x : X) :
    halfLoopDouble F h0 h1 (x,0) = halfLoopDouble F h0 h1 (x,1) :=
  (((halfLoopPath F).trans (halfLoopReflectPath F h0 h1)).apply_zero x).trans
    (((halfLoopPath F).trans (halfLoopReflectPath F h0 h1)).apply_one x).symm

def halfLoopFamily (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) : X → C(LoopCircle,Cplx E) :=
  closedLoopFamily (halfLoopDouble F h0 h1) (halfLoopDouble_closed F h0 h1)

theorem continuous_halfLoopFamily (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) :
    Continuous (halfLoopFamily F h0 h1) :=
  continuous_closedLoopFamily _ _

theorem halfLoopDouble_left (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) (x : X) (t : I)
    (ht : (t:ℝ) ≤ 1/2) :
    halfLoopDouble F h0 h1 (x,t) = F (x,⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩) := by
  change ((halfLoopPath F).trans (halfLoopReflectPath F h0 h1)) (t,x) = _
  rw [ContinuousMap.Homotopy.trans_apply,dite_eq_left ht]
  rfl

theorem halfLoopDouble_right (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) (x : X) (t : I)
    (ht : 1/2 ≤ (t:ℝ)) :
    halfLoopDouble F h0 h1 (x,t) =
      cplxConjugation (F (x,unitInterval.symm ⟨2*(t:ℝ)-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht,t.2.2⟩⟩)) := by
  change ((halfLoopPath F).trans (halfLoopReflectPath F h0 h1)) (t,x) = _
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with h
  · have he : (t:ℝ)=1/2 := le_antisymm h ht
    have hl : (⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,h⟩⟩ : I)=1 := by
      apply Subtype.ext
      norm_num [he]
    have hr : unitInterval.symm ⟨2*(t:ℝ)-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht,t.2.2⟩⟩=1 := by
      apply Subtype.ext
      norm_num [unitInterval.symm,he]
    rw [hl,hr]
    exact (h1 x).symm
  · rfl

theorem halfLoopFamily_left (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) (x : X) (t : I)
    (ht : (t:ℝ) ≤ 1/2) :
    halfLoopFamily F h0 h1 x ((t:ℝ):LoopCircle) =
      F (x,⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩) :=
  (closedLoopFamily_apply _ _ x t).trans (halfLoopDouble_left F h0 h1 x t ht)

theorem halfLoopFamily_right (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) (x : X) (t : I)
    (ht : 1/2 ≤ (t:ℝ)) :
    halfLoopFamily F h0 h1 x ((t:ℝ):LoopCircle) =
      cplxConjugation (F (x,unitInterval.symm ⟨2*(t:ℝ)-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht,t.2.2⟩⟩)) :=
  (closedLoopFamily_apply _ _ x t).trans (halfLoopDouble_right F h0 h1 x t ht)

theorem halfLoopFamily_reality (F : C(X×I,Cplx E)) (h0 : ∀ x,cplxConjugation (F (x,0))=F (x,0))
    (h1 : ∀ x,cplxConjugation (F (x,1))=F (x,1)) (x : X) (z : LoopCircle) :
    cplxConjugation (halfLoopFamily F h0 h1 x (-z)) = halfLoopFamily F h0 h1 x z := by
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  have hs : ((unitInterval.symm t : I):ℝ) = 1-(t:ℝ) := rfl
  have hc : (((unitInterval.symm t : I):ℝ):LoopCircle) = -((t:ℝ):LoopCircle) := by
    rw [hs,AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
  rw [← hc]
  by_cases ht : (t:ℝ) ≤ 1/2
  · have hs' : 1/2 ≤ (unitInterval.symm t : ℝ) := by rw [hs]; linarith
    rw [halfLoopFamily_left F h0 h1 _ _ ht, halfLoopFamily_right F h0 h1 _ _ hs']
    have he : unitInterval.symm ⟨2*(unitInterval.symm t : ℝ)-1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨hs',(unitInterval.symm t).2.2⟩⟩ =
        (⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩ : I) := by
      apply Subtype.ext
      simp [unitInterval.symm]
      ring
    rw [he]
    apply Cplx.ext
    · rfl
    · change -(-(F (x,⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩)).im) = _
      rw [neg_neg]
  · have ht' : 1/2 ≤ (t:ℝ) := (not_le.mp ht).le
    have hs' : (unitInterval.symm t : ℝ) ≤ 1/2 := by rw [hs]; linarith
    rw [halfLoopFamily_right F h0 h1 _ _ ht', halfLoopFamily_left F h0 h1 _ _ hs']
    have he : (⟨2*(unitInterval.symm t : ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨(unitInterval.symm t).2.1,hs'⟩⟩ : I) =
        unitInterval.symm ⟨2*(t:ℝ)-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht',t.2.2⟩⟩ := by
      apply Subtype.ext
      simp [unitInterval.symm]
      ring
    rw [he]

theorem halfLoopFamily_parameter_eq (F : C(X×I,Cplx E)) (h0 h1) {x y : X}
    (h : ∀ t, F (x,t)=F (y,t)) : halfLoopFamily F h0 h1 x = halfLoopFamily F h0 h1 y := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  by_cases ht : (t:ℝ)≤1/2
  · rw [halfLoopFamily_left F h0 h1 x t ht,halfLoopFamily_left F h0 h1 y t ht,h]
  · have ht' : 1/2≤(t:ℝ) := (not_le.mp ht).le
    rw [halfLoopFamily_right F h0 h1 x t ht',halfLoopFamily_right F h0 h1 y t ht',h]

theorem halfLoopFamily_one (F : C(X×I,Cplx E)) (h0 h1) {x : X}
    (h : ∀ t, F (x,t)=1) : halfLoopFamily F h0 h1 x = 1 := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  by_cases ht : (t:ℝ)≤1/2
  · rw [halfLoopFamily_left F h0 h1 x t ht,h]
    rfl
  · have ht' : 1/2≤(t:ℝ) := (not_le.mp ht).le
    rw [halfLoopFamily_right F h0 h1 x t ht',h]
    change cplxConjugation (1:Cplx E)=1
    apply Cplx.ext
    · rfl
    · change -(0:E)=0
      simp

theorem halfLoopFamily_mul_one (F G : C(X×I,Cplx E)) (hf0 hf1 hg0 hg1) (x : X)
    (h : ∀ t, F (x,t)*G (x,t)=1) :
    halfLoopFamily F hf0 hf1 x * halfLoopFamily G hg0 hg1 x=1 := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  change halfLoopFamily F hf0 hf1 x _ * halfLoopFamily G hg0 hg1 x _ = 1
  by_cases ht : (t:ℝ)≤1/2
  · rw [halfLoopFamily_left F hf0 hf1 x t ht,halfLoopFamily_left G hg0 hg1 x t ht,h]
  · have ht' : 1/2≤(t:ℝ) := (not_le.mp ht).le
    rw [halfLoopFamily_right F hf0 hf1 x t ht',halfLoopFamily_right G hg0 hg1 x t ht']
    let s := unitInterval.symm ⟨2*(t:ℝ)-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht',t.2.2⟩⟩
    change cplxConjugation (F (x,s))*cplxConjugation (G (x,s))=1
    have hm : cplxConjugation (F (x,s)*G (x,s)) =
        cplxConjugation (F (x,s))*cplxConjugation (G (x,s)) := by
      apply Cplx.ext
      · change (F (x,s)*G (x,s)).re = (F (x,s)).re*(G (x,s)).re -
          (-(F (x,s)).im)*(-(G (x,s)).im)
        simp only [Cplx.mul_re, neg_mul, mul_neg, neg_neg]
      · change -(F (x,s)*G (x,s)).im = (F (x,s)).re * (-(G (x,s)).im) +
          (-(F (x,s)).im)*(G (x,s)).re
        simp only [Cplx.mul_im, neg_add, mul_neg, neg_mul]
    rw [← hm,h]
    apply Cplx.ext
    · rfl
    · change -(0:E)=0
      simp

theorem evalLaurent_complexify_reality [CompleteSpace E] (a : Toeplitz.Laurent E) (t : LoopCircle) :
    cplxConjugation (evalLaurent (complexifyLaurent a) (-t)) = evalLaurent (complexifyLaurent a) t := by
  rw [←evalLaurent_conjugateLaurent cplxConjugation cplxConjugation_smul]
  have he : conjugateLaurent cplxConjugation (complexifyLaurent a) = complexifyLaurent a := by
    apply Ell1.ext
    intro g
    rw [conjugateLaurent_apply,complexifyLaurent_apply]
    apply Cplx.ext
    · rfl
    · change -(0:E)=0
      simp
  rw [he]

theorem halfLoopFamily_eq_realLaurent [CompleteSpace E]
    (F : C(X×I,Cplx E)) (h0 h1) (x : X) (a : Toeplitz.Laurent E)
    (he : ∀ t : I, (ht : (t:ℝ)≤1/2) →
      F (x,⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩) =
        evalLaurent (complexifyLaurent a) ((t:ℝ):LoopCircle)) :
    halfLoopFamily F h0 h1 x = evalLaurent (complexifyLaurent a) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  by_cases ht : (t:ℝ)≤1/2
  · exact (halfLoopFamily_left F h0 h1 x t ht).trans (he t ht)
  · have hs : ((unitInterval.symm t : I):ℝ)=1-(t:ℝ) := rfl
    have hts : (unitInterval.symm t : ℝ)≤1/2 := by rw [hs]; linarith
    have hc : (((unitInterval.symm t : I):ℝ):LoopCircle) = -((t:ℝ):LoopCircle) := by
      rw [hs,AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
    rw [←halfLoopFamily_reality F h0 h1 x ((t:ℝ):LoopCircle),←hc,halfLoopFamily_left F h0 h1 x _ hts,he _ hts,hc]
    exact evalLaurent_complexify_reality a _

end Bost.KTheory
