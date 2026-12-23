module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace Bost.KK.Graded

open scoped CStarAlgebra

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem negPart_mul_eq_zero_of_compression_nonneg
    (S B : D) (hS : IsSelfAdjoint S) (hComm : Commute S B)
    (h : 0≤star B*S*B) : S⁻*B=0 := by
  let N := S⁻
  let R := CFC.sqrt N
  let X := N*B
  let P := R*N*B
  have hNpos : 0≤N := CFC.negPart_nonneg S
  have hN : star N=N := hNpos.isSelfAdjoint.star_eq
  have hR : star R=R := (CFC.sqrt_nonneg N).isSelfAdjoint.star_eq
  have hRR : R*R=N := CFC.sqrt_mul_sqrt_self N hNpos
  have hNB : N*B=B*N := by
    change Commute (S⁻) B
    rw [CFC.negPart_def]
    exact hComm.cfcₙ_real _
  have hpos : 0≤star X*S*X := by
    have h₁ := star_left_conjugate_nonneg h N
    rw [hN] at h₁
    have hX : X=B*N := hNB
    rw [hX,star_mul,hN]
    convert h₁ using 1
    noncomm_ring
  have hA : N*S*N=-(N*N*N) := by
    calc
      N*S*N = N*(S⁺-N)*N := congrArg (fun a => N*a*N) (CFC.posPart_sub_negPart S hS).symm
      _ = _ := by
        rw [mul_sub,show N*S⁺=0 from CFC.negPart_mul_posPart S,zero_sub,neg_mul]
  have he : star X*S*X=-(star P*P) := by
    dsimp [X,P]
    simp only [star_mul,hN,hR]
    calc
      _ = star B*(N*S*N)*B := by noncomm_ring
      _ = -(star B*(N*N*N)*B) := by rw [hA,mul_neg,neg_mul]
      _ = _ := by
        congr 1
        calc
          _ = star B*(N*(R*R)*N)*B := by rw [hRR]
          _ = _ := by noncomm_ring
  rw [he,neg_nonneg] at hpos
  have hP : P=0 := star_mul_self_eq_zero.mp (le_antisymm hpos (star_mul_self_nonneg _))
  have hN₂ : N*N*B=0 := by
    calc
      _ = (R*R)*N*B := by rw [hRR]
      _ = R*P := by dsimp [P]; noncomm_ring
      _ = 0 := by rw [hP,mul_zero]
  apply star_mul_self_eq_zero.mp
  change star (N*B)*(N*B)=0
  rw [star_mul,hN]
  calc
    _ = star B*(N*N*B) := by noncomm_ring
    _ = 0 := by rw [hN₂,mul_zero]

end Bost.KK.Graded
