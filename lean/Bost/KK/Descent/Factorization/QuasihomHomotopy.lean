module

public import Bost.KK.Descent.Factorization.Quasihom
public import Bost.KK.Group.Section
public import Bost.KK.Group.Inverse
public import Bost.KK.Descent.Factorization.CompactRepresentation

@[expose] public noncomputable section

namespace Bost.KK.Factorization

open Analytic Statement _root_.Bost.KK.Group ContinuousLinearMap
open scoped unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (E : EquivariantHilbertModule β) (hE : E.hilbert.CountablyGenerated)

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "W" => SumSpace E.hilbert E.hilbert
local notation "S" => sumModule E.hilbert E.hilbert


variable (φ ψ : A →⋆ₙₐ[𝕜] ↥(E.hilbert.adjointable))

variable (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖) (hψ : ∀ a : A, ‖ψ a‖ ≤ ‖a‖)
  (heφ : ∀ (g : G) (a : A), E.translate g (φ a) = φ (α g a))
  (heψ : ∀ (g : G) (a : A), E.translate g (ψ a) = ψ (α g a))
  (hcompact : ∀ a : A, ((φ a).val - (ψ a).val) ∈ E.hilbert.compactOperators)

omit [TopologicalSpace G] [CStarRing A] in
theorem pairSwitch_scaled_defect (g : G) (r : 𝕜) (a : A) :
    ((sumEquivariant E E).translateMap g (r • (swapAdj M).val) - r • (swapAdj M).val) *
      pairRepresentation E φ ψ a = 0 := by
  rw [((sumEquivariant E E).translateMap g).map_smul, pairSwitch_fixed, sub_self, zero_mul]

section Scaling

variable (hφC : ∀ a : A, (φ a).val ∈ E.hilbert.compactOperators)
  (hψC : ∀ a : A, (ψ a).val ∈ E.hilbert.compactOperators)
  [α.StronglyContinuous] [β.StronglyContinuous] [E.StronglyContinuous]

abbrev pairCompactCycle : ContinuousKasparovCycle α β :=
  sumCycleC (compactRepContinuous E hE φ hφ heφ hφC)
    (compactRepContinuous E hE ψ hψ heψ hψC).opposite

omit [TopologicalSpace G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [α.StronglyContinuous] [β.StronglyContinuous] in
theorem admissible_of_compact_rep {c : KasparovCycle α β} (h : ∀ a, c.representation a ∈ c.E.hilbert.compactOperators)
    (T : c.E.hilbert.adjointable) (hT : c.grading*T= -(T*c.grading)) :
    c.admissibleOperator T := by
  refine ⟨hT,fun a => ?_,fun a => ?_,fun a => ?_,fun g a => ?_⟩
  · exact c.E.hilbert.compactOperators.sub_mem
      (c.E.hilbert.adjointable_mul_mem_compact T (h a))
      (c.E.hilbert.mul_adjointable_mem_compact T (h a))
  · exact c.E.hilbert.adjointable_mul_mem_compact (T*T-1) (h a)
  · exact c.E.hilbert.adjointable_mul_mem_compact (T-star T) (h a)
  · exact c.E.hilbert.adjointable_mul_mem_compact (c.E.translate g T-T) (h a)

def switchPath (d : ContinuousKasparovCycle α β)
    (U : d.E.hilbert.adjointable) (hOdd : d.grading*U= -(U*d.grading))
    (hzero : d.operator=0) (hcompact : ∀ a, d.representation a ∈ d.E.hilbert.compactOperators) :
    Path d.toKasparovCycle.operatorPoint ⟨U,admissible_of_compact_rep hcompact U hOdd⟩ := by
  let f : I → 𝕜 := fun t => (t.val : 𝕜)
  have hf : Continuous f := RCLike.continuous_ofReal.comp continuous_subtype_val
  have hp (t : I) : d.toKasparovCycle.admissibleOperator (f t • U) := by
    apply admissible_of_compact_rep hcompact
    rw [mul_smul_comm,smul_mul_assoc,hOdd,smul_neg]
  refine ⟨⟨fun t => ⟨f t • U,hp t⟩,(hf.smul continuous_const).subtype_mk _⟩,?_,?_⟩
  · apply Subtype.ext
    change (((0 : ℝ) : 𝕜) • U)=d.operator
    rw [RCLike.ofReal_zero,zero_smul,hzero]
  · apply Subtype.ext
    change (((1 : ℝ) : 𝕜) • U)=U
    rw [RCLike.ofReal_one,one_smul]

omit [CStarRing A] in
theorem pairCompactCycle_operator :
    (pairCompactCycle E hE φ ψ hφ hψ heφ heψ hφC hψC).operator = 0 := by
  change diagAdj M M ((0 : D), -(0:D)) = 0
  rw [neg_zero]
  exact (diagAdj M M).map_zero'

omit [CStarRing A] in
theorem pairCompactCycle_representation_compact (a : A) :
    (pairCompactCycle E hE φ ψ hφ hψ heφ heψ hφC hψC).representation a ∈
      (pairCompactCycle E hE φ ψ hφ hψ heφ heψ hφC hψC).E.hilbert.compactOperators :=
  mem_compact_of_eq_diagOp (hφC a) (hψC a) fun _ => SumSpace.ext rfl rfl

omit [CStarRing A] in
theorem pairCompactCycle_ofOperator
    (h : (pairCompactCycle E hE φ ψ hφ hψ heφ heψ hφC hψC).toKasparovCycle.admissibleOperator (swapAdj M)) :
    (pairCompactCycle E hE φ ψ hφ hψ heφ heψ hφC hψC).toKasparovCycle.ofOperator ⟨swapAdj M, h⟩ =
      quasihomCycle E hE φ ψ hφ hψ heφ heψ hcompact := rfl

def compactQuasihomHomotopy :
    ContinuousKasparovHomotopy (pairCompactCycle E hE φ ψ hφ hψ heφ heψ hφC hψC)
      (quasihomContinuous E hE φ ψ hφ hψ heφ heψ hcompact) := by
  let d := pairCompactCycle E hE φ ψ hφ hψ heφ heψ hφC hψC
  let U : d.E.hilbert.adjointable := swapAdj M
  have hOdd : d.grading*U= -(U*d.grading) := pairSwitch_odd E
  have hzero : d.operator=0 := pairCompactCycle_operator E hE φ ψ hφ hψ heφ heψ hφC hψC
  have hc (a : A) : d.representation a ∈ d.E.hilbert.compactOperators :=
    pairCompactCycle_representation_compact E hE φ ψ hφ hψ heφ heψ hφC hψC a
  let P := switchPath d U hOdd hzero hc
  have hP (a : A) : Continuous fun z : G × I =>
      (d.E.translateMap z.1 (P z.2).val.val-(P z.2).val.val)*d.representation a := by
    refine (continuous_const : Continuous fun _ : G × I => (0 : (S).V →L[𝕜] (S).V)).congr fun z => ?_
    exact (pairSwitch_scaled_defect E φ ψ z.1 (((z.2.val : ℝ)) : 𝕜) a).symm
  refine ⟨realizeContinuousOperatorPath d P hP,?_,?_⟩
  · have h := realizeOperatorEvaluation d.toKasparovCycle P 0
    rw [P.source,KasparovCycle.ofOperator_operatorPoint] at h
    exact h
  · have h := realizeOperatorEvaluation d.toKasparovCycle P 1
    rw [P.target, pairCompactCycle_ofOperator E hE φ ψ hφ hψ heφ heψ hcompact hφC hψC] at h
    exact h

end Scaling

end Bost.KK.Factorization
