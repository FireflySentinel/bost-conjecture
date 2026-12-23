module

public import Bost.KK.Descent.Factorization.CycleComparisonRep
public import Bost.KK.Descent.Factorization.CycleComparisonRepresentationAction
public import Bost.KK.Uniqueness.EquivariantLocal
public import Bost.KK.Group.Diagonal

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "A" => cycleAlgebra c hc
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)
local notation "Q" => (1-evenProjection c)

local instance cycleComparisonCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

def opDefect (g : G) : D := translateAction c g c.operator-c.operator

def comparisonOpDefect (g : G) : D := opDefect c g*Q

include hc in
omit [IsTopologicalGroup G] in
theorem opDefect_star (g : G) : star (opDefect c g)=opDefect c g := by
  rw [opDefect,star_sub,← IsometricAction.PreservesStar.map_star,hc]

omit [IsTopologicalGroup G] in
theorem opDefect_rep_compact (g : G) (b : X.alg.carrier) :
    (opDefect c g*repHom c b).val∈(M).compactOperators := c.compact_equivariance g b

omit [IsTopologicalGroup G] in
theorem opDefect_rep_continuous (b : X.alg.carrier) :
    Continuous fun g => opDefect c g*repHom c b :=
  (c.continuous_equivariance_defect b).subtype_mk _

theorem opDefect_compact_continuous (k : D) (hk : k.val∈(M).compactOperators) :
    Continuous fun g => opDefect c g*k := by
  have h := Uniqueness.continuous_translate_mul_compact c c.operator (fun _=>k.val) (fun _=>hk) continuous_const
  refine ((h.sub continuous_const).subtype_mk (fun g => (opDefect c g*k).property) : Continuous
    (fun g => (⟨(c.E.translateMap g c.operator.val)*k.val-c.operator.val*k.val,_⟩ : D))).congr ?_
  intro g
  apply Subtype.ext
  change _=(c.E.translateMap g c.operator.val-c.operator.val)*k.val
  exact (sub_mul _ _ _).symm

omit [IsTopologicalGroup G] in
theorem liftProjection_comm (i : Fin 2) (b : X.alg.carrier) :
    liftedProjection c i*repHom c b=repHom c b*liftedProjection c i := by
  fin_cases i
  · exact evenProjection_comm _ _
  · change (1-P)*repHom c b=repHom c b*(1-P)
    rw [sub_mul,mul_sub,one_mul,mul_one,evenProjection_comm]

omit [IsTopologicalGroup G] in
theorem opDefect_liftedEntry (g : G) (i j : Fin 2) (b : X.alg.carrier) :
    comparisonOpDefect c g*liftedEntry c i j b =
      opDefect c g*repHom c b*(Q*liftedProjection c i*liftedSwitch c i j) := by
  rw [comparisonOpDefect,liftedEntry_apply]
  have hQ : Q*repHom c b=repHom c b*Q := liftProjection_comm c 1 b
  calc
    _ = opDefect c g*(Q*(liftedProjection c i*repHom c b))*liftedSwitch c i j := by noncomm_ring
    _ = opDefect c g*(Q*(repHom c b*liftedProjection c i))*liftedSwitch c i j := by rw [liftProjection_comm]
    _ = opDefect c g*((Q*repHom c b)*liftedProjection c i)*liftedSwitch c i j := by rw [mul_assoc Q]
    _ = _ := by rw [hQ]; noncomm_ring

omit [IsTopologicalGroup G] in
theorem comparisonDefect_first (a : A) (g : G) :
    (comparisonOpDefect c g*a.val.2).val∈(M).compactOperators := by
  let k := a.val.2-liftMatrix c a.val.1
  have hk : k.val∈(M).compactOperators := (cycleAlgebra_mem c hc a.val).mp a.property
  nth_rewrite 1 [show a.val.2=k+liftMatrix c a.val.1 by exact (sub_add_cancel _ _).symm]
  rw [mul_add,liftMatrix_apply,Finset.mul_sum]
  apply (M).compactOperators.add_mem
  · exact (M).adjointable_mul_mem_compact _ hk
  · change (M).adjointable.val (∑ i : Fin 2, comparisonOpDefect c g*∑ j : Fin 2,
      liftedEntry c i j (Matrix2.entry X a.val.1 i j)) ∈ _
    rw [map_sum]
    apply (M).compactOperators.sum_mem
    intro i _
    rw [Finset.mul_sum,map_sum]
    exact (M).compactOperators.sum_mem fun j _ => by
      change (comparisonOpDefect c g*liftedEntry c i j (Matrix2.entry X a.val.1 i j)).val ∈ _
      rw [opDefect_liftedEntry]
      exact (M).mul_adjointable_mem_compact _ (opDefect_rep_compact c g _)

theorem comparisonDefect_first_continuous (a : A) :
    Continuous fun g => comparisonOpDefect c g*a.val.2 := by
  let k := a.val.2-liftMatrix c a.val.1
  have hk : k.val∈(M).compactOperators := (cycleAlgebra_mem c hc a.val).mp a.property
  have hK : Continuous fun g => comparisonOpDefect c g*k := by
    simpa only [comparisonOpDefect,mul_assoc] using
      opDefect_compact_continuous c (Q*k) ((M).adjointable_mul_mem_compact Q hk)
  have hR : Continuous fun g => comparisonOpDefect c g*liftMatrix c a.val.1 := by
    have he (g : G) : comparisonOpDefect c g*liftMatrix c a.val.1 =
        ∑ i : Fin 2, ∑ j : Fin 2, opDefect c g*repHom c (Matrix2.entry X a.val.1 i j)*
          (Q*liftedProjection c i*liftedSwitch c i j) := by
      rw [liftMatrix_apply,Finset.mul_sum]
      simp only [Finset.mul_sum,opDefect_liftedEntry]
    suffices h : Continuous fun (g : G) => ∑ i : Fin 2, ∑ j : Fin 2,
        opDefect c g*repHom c (Matrix2.entry X a.val.1 i j)*(Q*liftedProjection c i*liftedSwitch c i j) from
      h.congr fun g => (he g).symm
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (opDefect_rep_continuous c _).mul continuous_const
  refine (hK.add hR).congr fun g => ?_
  change comparisonOpDefect c g*k+comparisonOpDefect c g*liftMatrix c a.val.1=_
  rw [← mul_add,show k+liftMatrix c a.val.1=a.val.2 from sub_add_cancel _ _]

include hc in
omit [IsTopologicalGroup G] in
theorem comparisonDefect_even (g : G) (b : X.alg.carrier) :
    star (comparisonOpDefect c g)*evenRep c b=Q*(opDefect c g*repHom c b)*P := by
  simp only [comparisonOpDefect,star_mul,star_sub,star_one,evenProjection_star,opDefect_star c hc,evenRep]
  rw [evenProjection_comm c b]
  noncomm_ring


end Bost.KK.Factorization
