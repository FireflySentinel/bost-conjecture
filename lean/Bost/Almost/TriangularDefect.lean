module

public import Bost.Almost.PairTriangular

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem contractionDeform_factor {a b P : R} (h : b*a = 1) (t : ℂ) :
    contractionDeform P t a = (1+(t-1) • (P*(1-a*P*b)))*a := by
  unfold contractionDeform
  rw [add_mul,one_mul,smul_mul_assoc,mul_assoc P (1-a*P*b) a,sub_mul,one_mul,mul_assoc (a*P) b a,h,mul_one]
  have he : P*a*(1-P) = P*(a-a*P) := by noncomm_ring
  rw [he]

theorem contractionDeform_conjugate {a b P F : R} (ha : a*b = 1) (hb : b*a = 1) (t : ℂ) :
    contractionDeform P t a * F * contractionDeform P t b =
    (1+(t-1) • (P*(1-a*P*b)))*(a*F*b)*(1+(t-1) • ((a*P*b)*(1-P))) := by
  rw [contractionDeform_factor hb,contractionDeform_factor ha]
  have h : a*(P*(1-b*P*a))*b = (a*P*b)*(1-P) := by
    calc a*(P*(1-b*P*a))*b = (a*P*b)-(a*P)*(b*P)*(a*b) := by noncomm_ring
      _ = _ := by rw [ha,mul_one]; noncomm_ring
  have he : a*(1+(t-1) • (P*(1-b*P*a)))*b = 1+(t-1) • ((a*P*b)*(1-P)) := by
    rw [mul_add,mul_one,add_mul,ha,mul_smul_comm,smul_mul_assoc,h]
  let n := 1+(t-1) • (P*(1-a*P*b))
  let m := 1+(t-1) • (P*(1-b*P*a))
  change (n*a)*F*(m*b) = n*(a*F*b)*(1+(t-1) • ((a*P*b)*(1-P)))
  calc
    _ = n*(a*F*(b*a)*m*b) := by rw [hb,mul_one]; noncomm_ring
    _ = n*(a*F*b)*(a*m*b) := by noncomm_ring
    _ = _ := by rw [show a*m*b = 1+(t-1) • ((a*P*b)*(1-P)) from he]

theorem contractionDeform_conjugate_mem {a b P F : R} (ha : a*b = 1) (hb : b*a = 1) (hP : P*P = P)
    (𝓘 : TwoSidedIdeal R) (hp : a*P*b-P ∈ 𝓘) (hf : a*F*b-F ∈ 𝓘) (t : ℂ) :
    contractionDeform P t a*F*contractionDeform P t b-F ∈ 𝓘 := by
  let C := a*P*b-P
  let D := a*F*b-F
  let l := P*(1-a*P*b)
  let r := (a*P*b)*(1-P)
  have hLm : l = -P*C := by
    change P*(1-a*P*b) = -P*(a*P*b-P)
    rw [mul_sub,mul_one,neg_mul,mul_sub,hP,neg_sub]
  have hRm : r = C*(1-P) := by
    change (a*P*b)*(1-P) = (a*P*b-P)*(1-P)
    rw [sub_mul,mul_sub P,mul_one,hP,sub_self,sub_zero]
  have hl : l ∈ 𝓘 := hLm.symm ▸ 𝓘.mul_mem_left (-P) C hp
  have hr : r ∈ 𝓘 := hRm.symm ▸ 𝓘.mul_mem_right C (1-P) hp
  let u := (t-1) • l
  let v := (t-1) • r
  have hu : u ∈ 𝓘 := by change (t-1) • l ∈ 𝓘; rw [Algebra.smul_def]; exact 𝓘.mul_mem_left _ _ hl
  have hv : v ∈ 𝓘 := by change (t-1) • r ∈ 𝓘; rw [Algebra.smul_def]; exact 𝓘.mul_mem_left _ _ hr
  rw [contractionDeform_conjugate ha hb]
  change (1+u)*(a*F*b)*(1+v)-F ∈ 𝓘
  have he : (1+u)*(a*F*b)*(1+v)-F = D + u*(a*F*b) + (a*F*b)*v + (u*(a*F*b))*v := by
    dsimp only [D]; noncomm_ring
  rw [he]
  exact 𝓘.add_mem (𝓘.add_mem (𝓘.add_mem hf (𝓘.mul_mem_right u (a*F*b) hu)) (𝓘.mul_mem_left (a*F*b) v hv)) (𝓘.mul_mem_left (u*(a*F*b)) v hv)

end Algebra

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (E : BanachPair ℂ ℂ) (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
  (U : WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)
  (P F : E.moduleOperatorAlgebra)

local notation "A" => actionPairHom E hL hR U

theorem actionPair_conjugate (g : G) (T : E.moduleOperatorAlgebra) :
    E.operatorComponents (A g * T * A g⁻¹) = U.translate g (E.operatorComponents T) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro x
    change U.leftAction.action g⁻¹⁻¹ ((E.operatorComponents T).1 (U.leftAction.action g⁻¹ x)) = _
    rw [inv_inv]
    rfl
  · intro x
    rfl

abbrev deformedPair (g : G) (t : ℂ) : E.moduleOperatorAlgebra := contractionDeform P t (A g)

abbrev triangularConjugate (g : G) (t : ℂ) : E.Operator :=
  E.operatorComponents (deformedPair E hL hR U P g t * F * deformedPair E hL hR U P g⁻¹ t)

theorem triangularConjugate_formula (g : G) (t : ℂ) : triangularConjugate E hL hR U P F g t =
    composeOperator (composeOperator (operatorId E+(t-1) • composeOperator (E.operatorComponents P)
      (operatorId E-U.translate g (E.operatorComponents P))) (U.translate g (E.operatorComponents F)))
      (operatorId E+(t-1) • composeOperator (U.translate g (E.operatorComponents P)) (operatorId E-E.operatorComponents P)) := by
  have ha : A g*A g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have hb : A g⁻¹*A g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have h := congrArg (fun T : E.moduleOperatorAlgebra => E.operatorComponents T) (contractionDeform_conjugate (P := P) (F := F) ha hb t)
  change triangularConjugate E hL hR U P F g t = _
  refine h.trans ?_
  have hP := actionPair_conjugate E hL hR U g P
  have hF := actionPair_conjugate E hL hR U g F
  change composeOperator (composeOperator (operatorId E+(t-1) • composeOperator (E.operatorComponents P)
      (operatorId E-E.operatorComponents (A g*P*A g⁻¹))) (E.operatorComponents (A g*F*A g⁻¹)))
    (operatorId E+(t-1) • composeOperator (E.operatorComponents (A g*P*A g⁻¹)) (operatorId E-E.operatorComponents P)) = _
  rw [hP,hF]

theorem triangularConjugate_compact (hP : P*P = P)
    (hp : ∀ g, U.translate g (E.operatorComponents P)-E.operatorComponents P ∈ E.compactOperators)
    (hf : ∀ g, U.translate g (E.operatorComponents F)-E.operatorComponents F ∈ E.compactOperators)
    (g : G) (t : ℂ) : triangularConjugate E hL hR U P F g t-E.operatorComponents F ∈ E.compactOperators := by
  have ha : A g*A g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have hb : A g⁻¹*A g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have hpp : A g*P*A g⁻¹-P ∈ E.compactOperatorIdeal := by
    apply (E.mem_compactOperatorIdeal _).2
    change E.operatorComponents (A g*P*A g⁻¹)-E.operatorComponents P ∈ E.compactOperators
    rw [actionPair_conjugate]
    exact hp g
  have hff : A g*F*A g⁻¹-F ∈ E.compactOperatorIdeal := by
    apply (E.mem_compactOperatorIdeal _).2
    change E.operatorComponents (A g*F*A g⁻¹)-E.operatorComponents F ∈ E.compactOperators
    rw [actionPair_conjugate]
    exact hf g
  have h := contractionDeform_conjugate_mem ha hb hP E.compactOperatorIdeal hpp hff t
  exact (E.mem_compactOperatorIdeal _).1 h

theorem triangularConjugate_continuous (hP : Continuous fun g => U.translate g (E.operatorComponents P) - E.operatorComponents P)
    (hF : Continuous fun g => U.translate g (E.operatorComponents F) - E.operatorComponents F) :
    Continuous fun z : G × ℂ => triangularConjugate E hL hR U P F z.1 z.2 := by
  have hp : Continuous fun g => U.translate g (E.operatorComponents P) :=
    (hP.add continuous_const).congr fun g => sub_add_cancel _ _
  have hf : Continuous fun g => U.translate g (E.operatorComponents F) :=
    (hF.add continuous_const).congr fun g => sub_add_cancel _ _
  simp only [triangularConjugate_formula]
  apply continuous_compose
  · apply continuous_compose
    · apply Continuous.add continuous_const
      apply Continuous.smul (continuous_snd.sub continuous_const)
      exact continuous_compose continuous_const (continuous_const.sub (hp.comp continuous_fst))
    · exact hf.comp continuous_fst
  · apply Continuous.add continuous_const
    apply Continuous.smul (continuous_snd.sub continuous_const)
    exact continuous_compose (hp.comp continuous_fst) continuous_const

end Bost.Lafforgue
