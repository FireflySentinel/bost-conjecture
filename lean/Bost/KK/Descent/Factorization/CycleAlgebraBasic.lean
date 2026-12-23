module

public import Bost.KK.Descent.Factorization.CycleAlgebraLift

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "B" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency true

local instance cycleAlgebraBasicCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleAlgebraBasicRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleAlgebraBasicRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

abbrev cycleAmbient := B × ↥(c.E.hilbert.adjointable)

theorem quotient_graph_iff (a : cycleAmbient c) :
    q c a.2=q c (liftMatrix c a.1) ↔ (a.2-liftMatrix c a.1).val ∈ (M).compactOperators := by
  have h₁ : q c (a.2-liftMatrix c a.1)=q c a.2-q c (liftMatrix c a.1) := map_sub (q c) _ _
  have h₂ : q c (a.2-liftMatrix c a.1)=0 ↔ (a.2-liftMatrix c a.1) ∈ (cycleCompactIdeal c).ideal :=
    ClosedStarIdeal.quotientStarHom_eq_zero (cycleCompactIdeal c)
  have h₃ := Uniqueness.mem_compactIdealReal c.toKasparovCycle (a.2-liftMatrix c a.1)
  exact sub_eq_zero.symm.trans ((Iff.of_eq (congrArg (· = 0) h₁.symm)).trans (h₂.trans h₃))

section Graph

variable {L T R : Type*} [NonUnitalRing L] [NonUnitalRing T] [Ring R]
  [StarRing L] [StarRing T] [StarRing R] [Module 𝕜 L] [Module 𝕜 T]

def starGraph (f : L →ₙ+* R) (g : T →ₙ+* R)
    (hf : ∀ a, f (star a)=star (f a)) (hg : ∀ a, g (star a)=star (g a))
    (hs : ∀ (t : 𝕜) (a : L) (b : T), g b=f a → g (t • b)=f (t • a)) :
    NonUnitalStarSubalgebra 𝕜 (L × T) where
  carrier := {a | g a.2=f a.1}
  add_mem' {a b} ha hb := by
    change g (a.2+b.2)=f (a.1+b.1)
    rw [map_add,map_add,ha,hb]
  zero_mem' := by change g 0=f 0; rw [map_zero,map_zero]
  smul_mem' r a ha := hs r a.1 a.2 ha
  mul_mem' {a b} ha hb := by
    change g (a.2*b.2)=f (a.1*b.1)
    rw [map_mul,map_mul,ha,hb]
  star_mem' {a} ha := by
    change g (star a.2)=f (star a.1)
    rw [hf,hg,ha]

end Graph

def liftQuotientHom : B →ₙ+* cycleQuotient c where
  toFun a := q c (liftMatrix c a)
  map_zero' := (congrArg (q c) (map_zero (liftMatrix c))).trans (map_zero (q c))
  map_add' a b := (congrArg (q c) (map_add (liftMatrix c) a b)).trans (map_add (q c) _ _)
  map_mul' a b := q_liftMatrix_mul c hc a b

theorem quotient_graph_smul (r : 𝕜) (a : B) (b : D)
    (ha : q c b=q c (liftMatrix c a)) :
    q c (r • b)=q c (liftMatrix c (r • a)) := by
  apply (quotient_graph_iff c (r • a,r • b)).mpr
  have h := (quotient_graph_iff c (a,b)).mp ha
  change ((r • b)-liftMatrix c (r • a)).val ∈ _
  rw [map_smul (liftMatrix c),← smul_sub]
  exact (M).compactOperators.smul_mem r h

def cycleAlgebra : NonUnitalStarSubalgebra 𝕜 (cycleAmbient c) :=
  starGraph (liftQuotientHom c hc) ((q c).toRingHom.toNonUnitalRingHom)
    (q_liftMatrix_star c hc) (map_star (q c)) (quotient_graph_smul c)

theorem cycleAlgebra_mem (a : cycleAmbient c) : a ∈ cycleAlgebra c hc ↔
    (a.2-liftMatrix c a.1).val ∈ (M).compactOperators := by
  exact quotient_graph_iff c a

theorem cycleAlgebra_closed : IsClosed (cycleAlgebra c hc : Set (cycleAmbient c)) := by
  have hq : Continuous (q c) := (cycleCompactIdeal c).quotientStarHom_continuous
  exact isClosed_eq (hq.comp continuous_snd) (hq.comp ((liftMatrix c).continuous.comp continuous_fst))

instance : CompleteSpace (cycleAlgebra c hc) := by
  let : CompleteSpace ↥B := (Matrix2.obj X).alg.complete
  let : CompleteSpace ↥(c.E.hilbert.adjointable) := (M).isClosed_adjointable.completeSpace_coe
  let : CompleteSpace (cycleAmbient c) := inferInstanceAs (CompleteSpace (↥B × ↥(c.E.hilbert.adjointable)))
  exact (cycleAlgebra_closed c hc).completeSpace_coe

instance : CStarRing (cycleAlgebra c hc) where
  norm_mul_self_le a := by
    let : CStarRing ↥B := (Matrix2.obj X).alg.cstarRing
    let : CStarRing ↥(c.E.hilbert.adjointable) :=
      ⟨fun T => by
        change ‖T.val‖*‖T.val‖ ≤ ‖(star T).val*T.val‖
        simpa only [pow_two] using ((M).isAdjoint_star T).norm_mul_self_le⟩
    let : CStarRing (cycleAmbient c) := inferInstanceAs (CStarRing (↥B × ↥(c.E.hilbert.adjointable)))
    exact CStarRing.norm_mul_self_le (a.val : cycleAmbient c)

instance cycleAlgebra_normedSpaceReal : NormedSpace ℝ (cycleAlgebra c hc) :=
  NormedSpace.restrictScalars ℝ 𝕜 _

instance : IsScalarTower ℝ 𝕜 (cycleAlgebra c hc) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

instance : IsScalarTower ℝ (cycleAlgebra c hc) (cycleAlgebra c hc) :=
  ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩

instance : SMulCommClass ℝ (cycleAlgebra c hc) (cycleAlgebra c hc) :=
  ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩

end Bost.KK.Factorization
