module

public import Bost.KTheory.LaurentNewton
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public noncomputable section
open Filter Topology

namespace Bost.KTheory.Toeplitz

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]


theorem exists_exact_laurent_inverse {a : X → Laurent A} (ha : Continuous a)
    (r : ℕ) (hra : ∀ x, radius (a x) r) {g : X → C(LoopCircle,A)}
    (hg : Continuous g) (hfg : ∀ x, evalLaurent (a x)*g x=1)
    (hgf : ∀ x, g x*evalLaurent (a x)=1) :
    ∃ b : X → Laurent A, Continuous b ∧ (∀ x, a x*b x=1) ∧ (∀ x, b x*a x=1) := by
  let f := fun x => evalLaurent (a x)
  have hf : Continuous f := continuous_evalLaurent.comp ha
  obtain ⟨Nf,hNf⟩ := (isCompact_range hf).isBounded.exists_norm_le
  obtain ⟨Ng,hNg⟩ := (isCompact_range hg).isBounded.exists_norm_le
  let N := max (max Nf Ng) 0
  have hN : 0≤N := le_max_right _ _
  have hfn (x) : ‖f x‖≤N := (hNf _ ⟨x,rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgn (x) : ‖g x‖≤N := (hNg _ ⟨x,rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hη : 0<1/(8*(N+1)) := by positivity
  obtain ⟨s,b,hb,hrb,hbc,_⟩ := exists_uniform_laurentApprox hg hη
  let R := max r s
  have hRa (x) : radius (a x) R := by
    intro j hj
    apply hra x j
    rcases hj with hh|hh
    · left; have hR : r≤R := le_max_left _ _; omega
    · right; have hR : r≤R := le_max_left _ _; omega
  have hRb (x) : radius (b x) R := by
    intro j hj
    apply hrb x j
    rcases hj with hh|hh
    · left; have hR : s≤R := le_max_right _ _; omega
    · right; have hR : s≤R := le_max_right _ _; omega
  obtain ⟨_,k,M,ε,hk,hM,hε,hfactor,hc,_,_,_,_,hL,hR⟩ :=
    exists_newtonOfSupApprox (f:=f) (g:=g) ha hb R hRa hRb hN hfn hgn hfg hgf
      (fun x => by change ‖f x-f x‖≤_; rw [sub_self,norm_zero]; exact hη.le)
      (fun x => (hbc x).le)
  let c := fun x => newtonInverse (a x) (b x) k
  have herror : 1≤errorFactor M := by
    unfold errorFactor
    nlinarith [sq_nonneg M, mul_nonneg hM (sq_nonneg M)]
  have hε₁ : ε<1 := lt_of_le_of_lt (le_mul_of_one_le_right hε herror) (hfactor.trans (by norm_num))
  have huL (x) : IsUnit (a x*c x) := by
    have h : ‖1-a x*c x‖<1 := by
      rw [← norm_neg,neg_sub]
      exact (hL x).trans_lt hε₁
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  have huR (x) : IsUnit (c x*a x) := by
    have h : ‖1-c x*a x‖<1 := by
      rw [← norm_neg,neg_sub]
      exact (hR x).trans_lt hε₁
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  let d := fun x => c x*Ring.inverse (a x*c x)
  let e := fun x => Ring.inverse (c x*a x)*c x
  have hInv : Continuous (fun x : X => Ring.inverse (a x*c x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨u,hu⟩ := huL x
    have hi : ContinuousAt Ring.inverse (a x*c x) := hu ▸ NormedRing.inverse_continuousAt u
    have hAt : ContinuousAt (fun y : X => a y*c y) x := (ha.mul hc).continuousAt
    exact ContinuousAt.comp' (f := fun y : X => a y*c y) hi hAt
  have hd : Continuous d := hc.mul hInv
  have h₁ (x) : a x*d x=1 := by
    dsimp [d]
    rw [← mul_assoc,Ring.mul_inverse_cancel _ (huL x)]
  have h₂ (x) : e x*a x=1 := by
    dsimp [e]
    rw [mul_assoc,Ring.inverse_mul_cancel _ (huR x)]
  have he (x) : e x=d x := by
    calc
      e x=e x*(a x*d x) := by rw [h₁,mul_one]
      _=(e x*a x)*d x := (mul_assoc _ _ _).symm
      _=d x := by rw [h₂,one_mul]
  exact ⟨d,hd,h₁,fun x => he x ▸ h₂ x⟩

end Bost.KTheory.Toeplitz
