module

public import Bost.KK.Associativity.CreationIdeal
public import Bost.KK.Associativity.LocalNegativePart
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open CStarAlgebra Bost.Analytic Filter
open scoped CStarAlgebra Topology

variable {D X : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem creation_positive_on_ideal (T : X → D) (Y W : D) (hY : IsSelfAdjoint Y) (hW : IsSelfAdjoint W)
    (hInt : ∀ i, Y*T i=T i*W) (hAnn : ∀ i, T i*W⁻=0)
    (z : D) (hz : z ∈ (creationRightIdeal T).submodule) : 0 ≤ star z*Y*z := by
  let a := W⁺
  let r := CFC.sqrt a
  have ha : 0 ≤ a := CFC.posPart_nonneg W
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hrr : r*r=a := CFC.sqrt_mul_sqrt_self a ha
  have hstar (i : X) : star (T i)*Y=W*star (T i) := by
    have hh := congrArg star (hInt i)
    simpa only [star_mul,hY.star_eq,hW.star_eq] using hh
  have hComm (i j : X) : Commute W (star (T i)*T j) := by
    change W*(star (T i)*T j)=(star (T i)*T j)*W
    calc
      _ = (W*star (T i))*T j := (mul_assoc _ _ _).symm
      _ = (star (T i)*Y)*T j := congrArg (·*T j) (hstar i).symm
      _ = _ := by rw [mul_assoc,hInt,← mul_assoc]
  have hAr (i j : X) : Commute r (star (T i)*T j) := by
    have hh : Commute a (star (T i)*T j) := by
      rw [show a=W⁺ from rfl,CFC.posPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
      exact (hComm i j).cfc_real _
    rw [show r=CFC.sqrt a from rfl,CFC.sqrt_eq_real_sqrt _ ha,cfcₙ_eq_cfc (hf0 := by simp)]
    exact hh.cfc_real _
  have hPosInt (i : X) : Y*T i=T i*a := by
    calc
      _ = T i*W := hInt i
      _ = T i*(a-W⁻) := congrArg (T i*·) (CFC.posPart_sub_negPart W hW).symm
      _ = _ := by rw [mul_sub,hAnn,sub_zero]
  let f (p : X × D) := T p.1*p.2
  let g (p : X × D) := T p.1*r*p.2
  have hf (p q : X × D) : star (f p)*Y*f q=star (g p)*g q := by
    dsimp only [f,g]
    simp only [star_mul,hr.star_eq]
    calc
      _ = star p.2*star (T p.1)*(Y*T q.1)*q.2 := by noncomm_ring
      _ = star p.2*((star (T p.1)*T q.1)*a)*q.2 := by rw [hPosInt]; noncomm_ring
      _ = _ := by
        rw [← hrr]
        calc
          _ = star p.2*(((star (T p.1)*T q.1)*r)*r)*q.2 := by noncomm_ring
          _ = _ := by rw [← (hAr _ _).eq]; noncomm_ring
  let L := Finsupp.linearCombination ℂ f
  let R := Finsupp.linearCombination ℂ g
  have hP (p : X × D) (b : (X × D) →₀ ℂ) : star (f p)*Y*L b=star (g p)*R b := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero,mul_zero,mul_zero]
    | add b c hb hc => rw [map_add,map_add,mul_add,mul_add,hb,hc]
    | single q t =>
      change star (f p)*Y*(Finsupp.linearCombination ℂ f (Finsupp.single q t))=
        star (g p)*(Finsupp.linearCombination ℂ g (Finsupp.single q t))
      rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,mul_smul_comm,mul_smul_comm,hf]
  have hAll (b c : (X × D) →₀ ℂ) : star (L b)*Y*L c=star (R b)*R c := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero,star_zero,zero_mul,zero_mul,zero_mul]
    | add a b ha hb => rw [map_add,map_add,star_add,star_add,add_mul,add_mul,add_mul,ha,hb]
    | single p t =>
      change star (Finsupp.linearCombination ℂ f (Finsupp.single p t))*Y*L c=
        star (Finsupp.linearCombination ℂ g (Finsupp.single p t))*R c
      rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,star_smul,star_smul,
        smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,hP]
  have hDense (z : D) (hz : z ∈ creationSpan T) : 0 ≤ star z*Y*z := by
    have hRange : z ∈ LinearMap.range L := by rwa [Finsupp.range_linearCombination]
    obtain ⟨b,rfl⟩ := hRange
    rw [hAll]
    exact star_mul_self_nonneg _
  have hClosed : IsClosed {q : D | 0 ≤ star q*Y*q} :=
    isClosed_le continuous_const ((continuous_star.mul continuous_const).mul continuous_id)
  exact closure_minimal (fun z hz => hDense z hz) hClosed hz

theorem creation_local_negative_annihilated (T : X → D) (Y p : D) (hY : IsSelfAdjoint Y)
    (hYN : Y ∈ (creationRightIdeal T).normalizer) (hp : p ∈ (creationRightIdeal T).normalizer)
    (h : ∀ z ∈ (creationRightIdeal T).submodule, 0 ≤ star z*Y*z)
    (z : D) (hz : z ∈ (creationRightIdeal T).submodule) : (p*Y*star p)⁻*z=0 := by
  let J := creationRightIdeal T
  let N := J.normalizer
  let S := p*Y*star p
  have hV : ∀ z ∈ J.submodule, 0 ≤ star z*S*z := by
    intro z hz
    have hh := h (star p*z) (hp.2 z hz)
    rw [star_mul,star_star] at hh
    have he : star z*S*z=star z*p*Y*(star p*z) := by dsimp only [S]; noncomm_ring
    exact he.symm ▸ hh
  have hSA : IsSelfAdjoint S := by
    change star (p*Y*star p)=p*Y*star p
    rw [star_mul,star_star,star_mul,hY.star_eq,mul_assoc]
  let : IsClosed (N : Set D) := J.isClosed_normalizer
  have hN : S ∈ N := N.mul_mem (N.mul_mem hp hYN) (N.star_mem' hp)
  have hNeg : S⁻ ∈ N := by
    rw [CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
    exact cfc_mem _ hN
  have hRoot : CFC.sqrt S⁻ ∈ N := by
    rw [CFC.sqrt_eq_real_sqrt _ (CFC.negPart_nonneg S),cfcₙ_eq_cfc (hf0 := by simp)]
    exact cfc_mem _ hNeg
  exact negPart_annihilates_of_sqrt_mem S hSA (J.submodule : Set D) (fun _ hz => hRoot.1 _ hz) hV z hz

end Bost.KK.Associativity
