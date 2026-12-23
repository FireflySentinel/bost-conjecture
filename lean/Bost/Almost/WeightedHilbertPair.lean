module

public import Bost.Almost.HilbertCompactCompatible
public import Bost.Almost.GraphFiniteRank
public import Bost.Lafforgue.Banach.Conj

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : ‖P‖ ≤ 1)

def weightedHilbertPairing : Conj E →L[ℂ] E →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => (innerSL ℂ (Conj.ofConj x)).comp P
      map_add' := fun x y => ContinuousLinearMap.ext fun z => by
        change ⟪Conj.ofConj (x+y),P z⟫_ℂ=⟪Conj.ofConj x,P z⟫_ℂ+⟪Conj.ofConj y,P z⟫_ℂ
        rw [Conj.ofConj_add,inner_add_left]
      map_smul' := fun r x => ContinuousLinearMap.ext fun z => by
        change ⟪Conj.ofConj (r • x),P z⟫_ℂ=r • ⟪Conj.ofConj x,P z⟫_ℂ
        rw [Conj.ofConj_smul,inner_smul_left]
        simp }
    ‖P‖ (fun x => by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      change ‖⟪Conj.ofConj x,P y⟫_ℂ‖ ≤ ‖P‖*‖x‖*‖y‖
      exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (P.le_opNorm y) (norm_nonneg _))).trans_eq (by rw [Conj.norm_ofConj]; ring))

omit [CompleteSpace E] in
@[simp] theorem weightedHilbertPairing_apply (x : Conj E) (y : E) : weightedHilbertPairing P x y=⟪Conj.ofConj x,P y⟫_ℂ := rfl

abbrev weightedHilbertPair : BanachPair ℂ ℂ where
  Left := Conj E
  Right := E
  leftNorm := inferInstanceAs (NormedAddCommGroup (Conj E))
  rightNorm := inferInstanceAs (NormedAddCommGroup E)
  leftSpace := inferInstanceAs (NormedSpace ℂ (Conj E))
  rightSpace := inferInstanceAs (NormedSpace ℂ E)
  leftComplete := inferInstanceAs (CompleteSpace (Conj E))
  rightComplete := inferInstanceAs (CompleteSpace E)
  left := ContinuousLinearMap.lsmul ℂ ℂ
  right := ContinuousLinearMap.lsmul ℂ ℂ
  pairing := weightedHilbertPairing P
  left_mul a b x := mul_smul a b x
  right_mul a b x := by change (a*b) • x=b • a • x; rw [mul_comm,mul_smul]
  pairing_left a x y := by change weightedHilbertPairing P (a • x) y = a*weightedHilbertPairing P x y; rw [map_smul,smul_apply,smul_eq_mul]
  pairing_right a x y := by change weightedHilbertPairing P x (a • y)=weightedHilbertPairing P x y*a; rw [map_smul,smul_eq_mul,mul_comm]
  pairing_bound x y := by
    change ‖⟪Conj.ofConj x,P y⟫_ℂ‖ ≤ ‖x‖*‖y‖
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((P.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hP)) (norm_nonneg _))

local notation "B" => weightedHilbertPair P hP

theorem weightedHilbertPair_sepRight (hI : Function.Injective P) (x : (B).Right) (hx : ∀ y : (B).Left, (B).pairing y x=0) : x=0 := by
  have h := hx (Conj.toConj (P x))
  change ⟪P x,P x⟫_ℂ=0 at h
  exact hI ((inner_self_eq_zero.mp h).trans (P.map_zero).symm)

theorem weightedHilbertPair_sepLeft (hS : IsSelfAdjoint P) (hI : Function.Injective P) (x : (B).Left) (hx : ∀ y : (B).Right, (B).pairing x y=0) : x=0 := by
  have h := hx (P (Conj.ofConj (V:=E) x))
  change ⟪Conj.ofConj (V:=E) x,P (P (Conj.ofConj (V:=E) x))⟫_ℂ=0 at h
  rw [← sa_inner' hS] at h
  have he := hI ((inner_self_eq_zero.mp h).trans (P.map_zero).symm)
  exact (congrArg (Conj.toConj (V:=E)) he)

def weightedHilbertOperator (S T : E →L[ℂ] E) : (B).Operator := ((Conj.map S : Conj E →L[ℂ] Conj E),T)

theorem weightedHilbertOperator_module (S T : E →L[ℂ] E) (h : star S*P=P*T) :
    (B).IsModuleOperator (weightedHilbertOperator P hP S T) := by
  constructor
  · intro a x
    change Conj.map S (a • x)=a • Conj.map S x
    exact map_smul _ _ _
  · intro a y
    change T (a • y)=a • T y
    exact map_smul _ _ _
  · intro x y
    change ⟪S (Conj.ofConj (V:=E) x),P y⟫_ℂ = ⟪Conj.ofConj (V:=E) x,P (T y)⟫_ℂ
    rw [← S.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,h]
    rfl

variable (hp : 0 ≤ P) (hI : Function.Injective P)

include hp hI in
theorem weightedHilbertOperator_compact (S T : E →L[ℂ] E) (hS : IsCompactOperator S) (hT : IsCompactOperator T)
    (h : star S*P=P*T) : weightedHilbertOperator P hP S T ∈ (B).compactOperators := by
  apply (B).isClosed_compactOperators.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨S',T',hST,hSS,hTT,W,hW,hTW⟩ := compact_compatible_finiteApprox P hp hI S T hS hT h ε hε
  let : FiniteDimensional ℂ W := hW
  let U := weightedHilbertOperator P hP S' T'
  have hrange : LinearMap.range T'.toLinearMap ≤ W := by rintro _ ⟨x,rfl⟩; exact hTW x
  let : FiniteDimensional ℂ (LinearMap.range U.2.toLinearMap) :=
    FiniteDimensional.of_injective (Submodule.inclusion hrange) (Submodule.inclusion_injective hrange)
  have hU : U ∈ (B).compactOperators := finiteRank_pair_compact (B) (fun _ _ => rfl)
    (weightedHilbertPair_sepRight P hP hI) (weightedHilbertPair_sepLeft P hP (IsSelfAdjoint.of_nonneg hp) hI)
    U (weightedHilbertOperator_module P hP S' T' hST)
  refine ⟨U,hU,?_⟩
  rw [dist_eq_norm,Prod.norm_def,max_lt_iff]
  refine ⟨?_,hTT⟩
  change ‖Conj.map S-Conj.map S'‖ < ε
  rw [← Conj.map_sub_eq,Conj.norm_map_eq]
  exact hSS

end Bost.Lafforgue.Dirac
