module

public import Bost.Almost.DeRhamFieldOperatorAlgebra
public import Bost.Almost.FieldCompactGlue

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Complex
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.FieldPair

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {P : FieldPair Z} (T : P.OperatorFamily)

omit [T2Space Z] in
theorem OperatorFamily.rankOneOn_fiber (z : Z)
    (hsep : ∀ y : P.L.Fiber z, (∀ x, P.pair z y x=0) → y=0)
    {v : P.R.Fiber z} {ℓ : P.R.Fiber z →L[ℂ] ℂ}
    (hr : ∀ x, (T.fiber z).2 x=ℓ x • v) (x : P.R.Fiber z) (y : P.L.Fiber z) :
    (P.fiberPair z).rankOne ((T.fiber z).2 x) ((T.fiber z).1 y) =
      P.pair z y ((T.fiber z).2 x) • T.fiber z := by
  let E := P.fiberPair z
  have hp (w : P.R.Fiber z) :
      P.pair z ((T.fiber z).1 y) w = ℓ w * P.pair z y v := by
    have h := (T.module_fiber z).pairing y w
    change P.pair z ((T.fiber z).1 y) w = P.pair z y ((T.fiber z).2 w) at h
    rw [h,hr,map_smul,smul_eq_mul]
  have hright :
      (E.rankOne ((T.fiber z).2 x) ((T.fiber z).1 y)).2 =
        (P.pair z y ((T.fiber z).2 x) • T.fiber z).2 := by
    apply ContinuousLinearMap.ext
    intro w
    rw [E.rankOne_right]
    change P.pair z ((T.fiber z).1 y) w • (T.fiber z).2 x =
      P.pair z y ((T.fiber z).2 x) • (T.fiber z).2 w
    rw [hp,hr x,hr w,map_smul,smul_eq_mul,← mul_smul,← mul_smul]
    congr 1
    ring
  have h1 : E.IsModuleOperator (E.rankOne ((T.fiber z).2 x) ((T.fiber z).1 y)) :=
    E.rankOne_isModuleOperator _ _
  have h2 : E.IsModuleOperator (P.pair z y ((T.fiber z).2 x) • T.fiber z) :=
    isModuleOperator_smul _ (T.module_fiber z)
  refine Prod.ext (ContinuousLinearMap.ext (fun y' => ?_)) hright
  apply sub_eq_zero.mp
  apply hsep
  intro x'
  change E.pairing (_ - _) x'=0
  rw [map_sub,sub_apply,h1.pairing,h2.pairing,hright,sub_self]

omit [T2Space Z] in
theorem OperatorFamily.compact_of_rankOne (hsep : ∀ z (y : P.L.Fiber z),
      (∀ x, P.pair z y x=0) → y=0)
    (hdet : ∀ z, ∃ (x : P.R.sections) (y : P.L.sections), P.pairFun y (T.sectionOp.2 x) z ≠ 0)
    (hRank : ∀ z, ∃ (v : P.R.Fiber z) (ℓ : P.R.Fiber z →L[ℂ] ℂ),
      ∀ x, (T.fiber z).2 x=ℓ x • v) :
    T.sectionOp ∈ P.toBanachPair.compactOperators := by
  classical
  choose x y hxy using hdet
  let c (z : Z) := P.pairFun (y z) (T.sectionOp.2 (x z))
  let U (z : Z) := {w | c z w ≠ 0}
  have hU : ∀ z, IsOpen (U z) := fun z => isOpen_ne_fun (c z).continuous continuous_const
  have hcov : (univ : Set Z) ⊆ ⋃ z, U z := fun z _ => mem_iUnion.mpr ⟨z,hxy z⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  let m (z : Z) := ∑ i : s, Complex.normSq (c i.val z)
  have hm (z : Z) : 0 < m z := by
    obtain ⟨i,hi,hn⟩ := mem_iUnion₂.mp (hs (mem_univ z))
    have hpos : 0 < Complex.normSq (c i z) := Complex.normSq_pos.mpr hn
    exact hpos.trans_le (Finset.single_le_sum (f := fun j : s => Complex.normSq (c j.val z))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ (⟨i,hi⟩ : s)))
  have hmc : Continuous m :=
    continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (c i.val).continuous
  let b (i : s) : C(Z,ℂ) :=
    ⟨fun z => star (c i.val z)/(m z : ℂ),
      (continuous_star.comp (c i.val).continuous).div (Complex.continuous_ofReal.comp hmc)
        (fun z => Complex.ofReal_ne_zero.mpr (hm z).ne')⟩
  let R (i : s) := P.R.secMul (b i) (T.sectionOp.2 (x i.val))
  let L (i : s) := T.sectionOp.1 (y i.val)
  let A : P.toBanachPair.Operator := ∑ i : s, P.toBanachPair.rankOne (R i) (L i)
  have hA : A ∈ P.toBanachPair.compactOperators :=
    P.toBanachPair.compactOperators.sum_mem fun i _ => P.toBanachPair.rankOne_mem_compact (R i) (L i)
  have hEval : P.Evaluates A fun z => ∑ i : s, (P.fiberPair z).rankOne ((R i).val z) ((L i).val z) :=
    Evaluates.sum Finset.univ fun i _ => Evaluates.rankOne (R i) (L i)
  have hsum (z : Z) : ∑ i : s, b i z*c i.val z = 1 := by
    simp only [b,ContinuousMap.coe_mk,div_mul_eq_mul_div,← Finset.sum_div]
    have he (i : s) : star (c i.val z)*c i.val z = (Complex.normSq (c i.val z):ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj _
    simp only [he,← Complex.ofReal_sum,m]
    exact div_self (Complex.ofReal_ne_zero.mpr (hm z).ne')
  have hf (z : Z) :
      (∑ i : s, (P.fiberPair z).rankOne ((R i).val z) ((L i).val z)) = T.fiber z := by
    obtain ⟨v,ℓ,hℓ⟩ := hRank z
    calc
      _ = ∑ i : s, (b i z*c i.val z) • T.fiber z := by
        apply Finset.sum_congr rfl
        intro i hi
        have hR : (R i).val z = b i z • (T.fiber z).2 ((x i.val).val z) := by
          change b i z • (T.sectionOp.2 (x i.val)).val z = _
          rw [show (T.sectionOp.2 (x i.val)).val z = (T.fiber z).2 ((x i.val).val z) from
            T.evaluates.right (x i.val) z]
        have hL : (L i).val z = (T.fiber z).1 ((y i.val).val z) := T.evaluates.left (y i.val) z
        have hc : c i.val z = P.pair z ((y i.val).val z) ((T.fiber z).2 ((x i.val).val z)) :=
          congrArg (P.pair z ((y i.val).val z)) (T.evaluates.right (x i.val) z)
        rw [hR,hL,P.rankOne_fiber_smul,T.rankOneOn_fiber z (hsep z) hℓ,hc,mul_smul]
      _ = _ := by rw [← Finset.sum_smul,hsum,one_smul]
  rw [← hEval.eq T.evaluates hf]
  exact hA

theorem OperatorFamily.rankOne_sections (hL : ∀ z, DenseRange (P.L.emb z))
    (hR : ∀ z, DenseRange (P.R.emb z)) (z : Z)
    (hsep : ∀ x : P.R.Fiber z, (∀ y, P.pair z y x = 0) → x = 0)
    (hn : (T.fiber z).2 ≠ 0) :
    ∃ (x : P.R.sections) (y : P.L.sections), P.pairFun y (T.sectionOp.2 x) z ≠ 0 := by
  classical
  have hx : ∃ x, (T.fiber z).2 x ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext (fun x => (h x).trans (zero_apply x).symm))
  obtain ⟨x,hx⟩ := hx
  have hy : ∃ y, P.pair z y ((T.fiber z).2 x) ≠ 0 := by
    by_contra! h
    exact hx (hsep _ h)
  obtain ⟨y,hy⟩ := hy
  obtain ⟨u,hu⟩ := P.R.fieldEval_surjective hR z x
  obtain ⟨v,hv⟩ := P.L.fieldEval_surjective hL z y
  refine ⟨u,v,?_⟩
  change P.pair z (P.L.evalSec z v) (P.R.evalSec z (T.sectionOp.2 u)) ≠ 0
  rw [T.evaluates.right,hv,hu]
  exact hy

end Bost.Lafforgue.FieldPair
