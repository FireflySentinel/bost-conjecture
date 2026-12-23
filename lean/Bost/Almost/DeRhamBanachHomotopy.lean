module

public import Bost.Almost.FieldCycle
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open Bost.Analytic
open scoped BigOperators

namespace Bost.Lafforgue

section Algebra

variable {R : Type*} [Ring R]

theorem differential_step (d a k m : R) (hd : d*d = 0) (ha : (d+a)*(d+a) = 0)
    (hk : d*k+k*d = 1-m) :
    (d+a)*(1+a*k) = (1+a*k)*d+a*m := by
  have hda : (d+a)*a = -a*d := by
    calc
      (d+a)*a = (d+a)*(d+a)-(d+a)*d := by noncomm_ring
      _ = -a*d := by rw [ha]; noncomm_ring [hd]
  calc
    _ = d+a+((d+a)*a)*k := by noncomm_ring
    _ = d+a-a*(d*k) := by rw [hda]; noncomm_ring
    _ = (1+a*k)*d+a*(1-(d*k+k*d)) := by noncomm_ring
    _ = _ := by rw [hk]; noncomm_ring

def differentialChange (S : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => S n * differentialChange S n

def differentialRemainder (S B : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => S n*differentialRemainder S B n + B n*differentialChange S n

theorem differential_change_identity (D S B : ℕ → R) (h : ∀ j, D (j+1)*S j = S j*D j+B j) (n : ℕ) :
    D n*differentialChange S n = differentialChange S n*D 0+differentialRemainder S B n := by
  induction n with
  | zero => simp [differentialChange,differentialRemainder]
  | succ n ih =>
    simp only [differentialChange,differentialRemainder,← mul_assoc,h n]
    calc
      _ = S n*(D n*differentialChange S n)+B n*differentialChange S n := by noncomm_ring
      _ = _ := by rw [ih]; noncomm_ring

theorem differentialChange_unit (S : ℕ → R) (hS : ∀ j, IsUnit (S j)) (n : ℕ) : IsUnit (differentialChange S n) := by
  induction n with
  | zero => exact isUnit_one
  | succ n ih => exact (hS n).mul ih

theorem differential_transport (D B : ℕ → R) (S : ℕ → Rˣ)
    (h : ∀ j, D (j+1)*(S j : R) = (S j : R)*D j+B j) (n : ℕ) :
    ∃ (U : Rˣ), (U : R) = differentialChange (fun j => (S j : R)) n ∧
      (↑U⁻¹ : R)*D n*(U : R) = D 0+(↑U⁻¹ : R)*differentialRemainder (fun j => (S j : R)) B n := by
  obtain ⟨U,hU⟩ := differentialChange_unit (fun j => (S j : R)) (fun j => (S j).isUnit) n
  refine ⟨U,hU,?_⟩
  have he := differential_change_identity D (fun j => (S j : R)) B h n
  rw [← hU] at he
  calc
    _ = (↑U⁻¹ : R)*(D n*(U : R)) := mul_assoc _ _ _
    _ = _ := by rw [he,mul_add,← mul_assoc,Units.inv_mul,one_mul]

theorem step_commutator_defect (φ : R →+* R) (w k m δ a b : R)
    (hφw : φ w = w+δ) (hφk : φ k = k) (hφm : φ m = m)
    (hφa : φ a = a) (hφb : φ b = b)
    (hδk : δ*k = 0) (hkδ : k*δ = 0) (hδm : δ*m = 0)
    (haδ : Commute a δ) (hbδ : Commute b δ) (hwδ : δ*w = -w*δ) :
    let S := 1+b*w*k
    let B := b*w*m-b*w*S-a*w*S+S*a*w
    φ S = S ∧ δ*S = δ ∧ S*δ = δ ∧ φ B = B-b*δ := by
  dsimp only
  have hS : φ (1+b*w*k) = 1+b*w*k := by
    calc
      _ = 1+b*(w+δ)*k := by rw [map_add,map_one,map_mul,map_mul,hφb,hφw,hφk]
      _ = _ := by noncomm_ring [hδk]
  have hδS : δ*(1+b*w*k) = δ := by
    calc
      _ = δ+(δ*b)*w*k := by noncomm_ring
      _ = δ+b*(δ*w)*k := by rw [hbδ.eq.symm]; noncomm_ring
      _ = δ-b*w*(δ*k) := by rw [hwδ]; noncomm_ring
      _ = _ := by rw [hδk,mul_zero,sub_zero]
  have hSδ : (1+b*w*k)*δ = δ := by noncomm_ring [hkδ]
  refine ⟨hS,hδS,hSδ,?_⟩
  let S := 1+b*w*k
  change φ (b*w*m-b*w*S-a*w*S+S*a*w) = b*w*m-b*w*S-a*w*S+S*a*w-b*δ
  have haS : S*a*δ = a*δ := by
    calc _ = S*(δ*a) := by rw [← haδ.eq]; noncomm_ring
         _ = δ*a := by rw [← mul_assoc,hSδ]
         _ = _ := haδ.eq.symm
  calc
    _ = b*(w+δ)*m-b*(w+δ)*S-a*(w+δ)*S+S*a*(w+δ) := by simp only [map_add,map_sub,map_mul,hφa,hφb,hφw,hφm,show φ S=S from hS]
    _ = b*w*m+b*(δ*m)-(b*w*S+b*(δ*S))-(a*w*S+a*(δ*S))+(S*a*w+S*a*δ) := by noncomm_ring
    _ = _ := by rw [hδm,mul_zero,add_zero,hδS,haS]; abel

theorem product_commutator_defect (φ : R →+* R) (S T U V δ a b : R)
    (hS : φ S = S) (hT : φ T = T)
    (hU : φ U = U-a*δ) (hV : φ V = V-b*δ)
    (hδT : δ*T = δ) (hSδ : S*δ = δ) (hb : Commute b S) :
    φ (S*T) = S*T ∧ φ (U*T+S*V) = U*T+S*V-(a+b)*δ := by
  refine ⟨by rw [map_mul,hS,hT],?_⟩
  calc
    _ = (U-a*δ)*T+S*(V-b*δ) := by rw [map_add,map_mul,map_mul,hU,hT,hS,hV]
    _ = U*T+S*V-a*(δ*T)-(S*b)*δ := by noncomm_ring
    _ = U*T+S*V-a*(δ*T)-b*(S*δ) := by rw [hb.eq.symm,mul_assoc b S δ]
    _ = _ := by rw [hδT,hSδ]; noncomm_ring

theorem inverse_commutator_defect (φ : R →+* R) (S U B δ a : R)
    (hSU : S*U = 1) (hUS : U*S = 1) (hS : φ S = S)
    (hB : φ B = B-a*δ) (hδS : δ*S = δ) (hSδ : S*δ = δ) (ha : Commute a U) :
    φ U = U ∧ δ*U = δ ∧ U*δ = δ ∧ φ (-U*B*U) = -U*B*U+a*δ := by
  have hU : φ U = U := by
    have h := congrArg φ hSU
    rw [map_mul,map_one,hS] at h
    calc φ U = U*(S*φ U) := by rw [← mul_assoc,hUS,one_mul]
         _ = _ := by rw [h,mul_one]
  have hδU : δ*U = δ := calc
    _ = (δ*S)*U := congrArg (·*U) hδS.symm
    _ = _ := by rw [mul_assoc,hSU,mul_one]
  have hUδ : U*δ = δ := calc
    _ = U*(S*δ) := congrArg (U*·) hSδ.symm
    _ = _ := by rw [← mul_assoc,hUS,one_mul]
  refine ⟨hU,hδU,hUδ,?_⟩
  calc
    _ = -U*(B-a*δ)*U := by rw [map_mul,map_mul,map_neg,hU,hB]
    _ = -U*B*U+(U*a)*(δ*U) := by noncomm_ring
    _ = -U*B*U+a*(U*(δ*U)) := by rw [ha.eq.symm,mul_assoc a U (δ*U)]
    _ = _ := by rw [hδU,hUδ]

theorem odd_conjugation_defect (φ : R →+* R) (S U B V J L δ a : R)
    (hS : φ S = S) (hU : φ U = U) (hJ : φ J = J) (hL : φ L = L)
    (hB : φ B = B-a*δ) (hV : φ V = V+a*δ)
    (hδJ : δ*J = 0) (hJδ : J*δ = 0) (haJ : Commute a J) :
    φ (U*J*S) = U*J*S ∧
      φ (V*J*S+U*L*S-U*J*B) = V*J*S+U*L*S-U*J*B := by
  refine ⟨by rw [map_mul,map_mul,hU,hJ,hS],?_⟩
  calc
    _ = (V+a*δ)*J*S+U*L*S-U*J*(B-a*δ) := by simp only [map_add,map_sub,map_mul,hV,hJ,hS,hU,hL,hB]
    _ = V*J*S+U*L*S-U*J*B+a*(δ*J)*S+U*((J*a)*δ) := by noncomm_ring
    _ = _ := by rw [haJ.eq.symm,mul_assoc a J δ,hδJ,hJδ]; noncomm_ring

end Algebra

section Normed

variable {R : Type*} [NormedRing R] [CompleteSpace R]

def differentialStepUnit (A K : R) (h : ‖A*K‖ < 1) : Rˣ :=
  Units.oneSub (-(A*K)) (by rwa [norm_neg])

@[simp] theorem differentialStepUnit_val (A K : R) (h : ‖A*K‖ < 1) :
    (differentialStepUnit A K h : R) = 1+A*K := by
  rw [differentialStepUnit,Units.val_oneSub,sub_neg_eq_add]

end Normed

end Bost.Lafforgue
