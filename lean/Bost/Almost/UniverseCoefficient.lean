module

public import Bost.Almost.UniverseCoefficientK
public import Bost.Almost.UniverseZeroCycle
public import Bost.KK.External.PathTransport
public import Bost.KK.External.TensorCoefficient
public import Bost.KK.Pullback
public import Bost.KK.HomomorphismHomotopy
public import Bost.Paper.Criterion

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.NonUnitalK
  Bost.Analytic.RelativeK Bost.TopK.K Bost.TopK.map

open Bost.Analytic Bost.KK.External Bost.KK Bost.Statement
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.Almost

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    {B : Type u} [NonUnitalCStarAlgebra B] [SeparableSpace B]
    (α : IsometricAction ℂ G B) [α.PreservesStar] [α.StronglyContinuous]

local instance smallCoefficientSmall : Small.{0} B := smallOfSeparable B

abbrev smallCoefficient : Type := SmallCStar.{0} B

def smallCoefficientAction : IsometricAction ℂ G (smallCoefficient (B := B)) where
  toMonoidHom :=
    { toFun := fun g => (shrinkRingEquiv.trans (α.toMonoidHom g)).trans shrinkRingEquiv.symm
      map_one' := RingEquiv.ext fun b => by
        change shrinkEquiv.symm (α 1 (shrinkEquiv b)) = b
        rw [α.one_apply,Equiv.symm_apply_apply]
      map_mul' g h := RingEquiv.ext fun b => by
        change shrinkEquiv.symm (α (g*h) (shrinkEquiv b)) =
          shrinkEquiv.symm (α g (shrinkEquiv (shrinkEquiv.symm (α h (shrinkEquiv b)))))
        rw [Equiv.apply_symm_apply,α.mul_apply] }
  norm_toMonoidHom g b := by
    change ‖shrinkEquiv (shrinkEquiv.symm (α g (shrinkEquiv b)))‖ = ‖shrinkEquiv b‖
    rw [Equiv.apply_symm_apply,α.norm_apply]
  smul_toMonoidHom g r b := shrinkEquiv.injective (by
    change shrinkEquiv (shrinkEquiv.symm (α g (shrinkEquiv (r • b)))) =
      shrinkEquiv (r • shrinkEquiv.symm (α g (shrinkEquiv b)))
    rw [Equiv.apply_symm_apply,shrink_map_smul,shrink_map_smul,Equiv.apply_symm_apply,α.map_smul])

omit [TopologicalSpace G] [α.PreservesStar] [α.StronglyContinuous] in
theorem shrinkDown_smallCoefficientAction (g : G) (b : smallCoefficient (B := B)) :
    shrinkDown (smallCoefficientAction α g b) = α g (shrinkDown b) := Equiv.apply_symm_apply _ _

omit [TopologicalSpace G] [α.PreservesStar] [α.StronglyContinuous] in
theorem shrinkUp_smallCoefficientAction (g : G) (b : B) :
    shrinkUp (α g b) = smallCoefficientAction α g (shrinkUp b) := by
  apply shrinkEquiv.injective
  exact (Equiv.apply_symm_apply _ _).trans
    ((shrinkDown_smallCoefficientAction α g (shrinkUp b)).trans
      (congrArg (α g) (Equiv.apply_symm_apply _ _))).symm

instance smallCoefficientAction_preservesStar : (smallCoefficientAction α).PreservesStar :=
  ⟨fun g b => shrinkEquiv.injective (by
    change shrinkDown (smallCoefficientAction α g (star b)) =
      shrinkDown (star (smallCoefficientAction α g b))
    exact (shrinkDown_smallCoefficientAction α g (star b)).trans
      ((congrArg (α g) (map_star shrinkDown b)).trans
        ((IsometricAction.PreservesStar.map_star (α := α) g (shrinkDown b)).trans
          ((congrArg star (shrinkDown_smallCoefficientAction α g b).symm).trans
            (map_star shrinkDown _).symm))))⟩

instance smallCoefficientAction_continuous : (smallCoefficientAction α).StronglyContinuous :=
  ⟨fun b => shrinkIsometry.symm.continuous.comp
    (IsometricAction.StronglyContinuous.continuous_orbit (α := α) (shrinkDown b))⟩

end Bost.Almost

namespace Bost.Almost

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    (N : Obj.{u} ℂ G)

local notation "B" => N.alg.carrier
local instance smallCoefficientObjectSmall : Small.{0} B := smallOfSeparable B
abbrev smallCoefficientCarrier := SmallCStar.{0} B
abbrev smallCoefficientIso := shrinkCoefficientEquiv.{0} (X := B)
local notation "S" => smallCoefficientCarrier N
local notation "ν" => N.alg.action
local notation "β" => smallCoefficientAction (ν)
local notation "E" => smallCoefficientIso N

def smallCoefficientObject : Obj.{0} ℂ G where
  alg := GAlgebra.ofCStar (S) (β)
  admissible := GAlgebra.ofCStar_admissible (S) (β)
  continuous := smallCoefficientAction_continuous (ν)

def smallCoefficientCycle (c : N.Cycle N) :
    (smallCoefficientObject N).Cycle (smallCoefficientObject N) :=
  shrinkCycle.{0} (transportCycle c (E) (shrinkUp_smallCoefficientAction (ν)) shrinkDown
    (shrinkDown_smallCoefficientAction (ν)))

theorem smallCoefficientCycle_class_congr {c d : N.Cycle N}
    (h : (Quotient.mk (continuousKasparovHomotopySetoid (ν) (ν)) c) = Quotient.mk _ d) :
    Quotient.mk (continuousKasparovHomotopySetoid (β) (β)) (smallCoefficientCycle N c) =
      Quotient.mk _ (smallCoefficientCycle N d) := by
  have hr := Quotient.exact h
  clear h
  change Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d)) c d at hr
  induction hr with
  | rel _ _ h =>
      exact Quotient.sound (Relation.EqvGen.rel _ _
        ⟨smallHomotopy (transportHomotopy (E) (shrinkUp_smallCoefficientAction (ν)) shrinkDown
          (shrinkDown_smallCoefficientAction (ν)) h.some)⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

private theorem smallCoefficient_identity :
    cls (smallCoefficientCycle N (selfCycle (EquivHom.id N))) = 𝟙 (smallCoefficientObject N) := by
  let c := selfCycle (EquivHom.id N)
  let d := transportCycle c (E) (shrinkUp_smallCoefficientAction (ν)) shrinkDown
    (shrinkDown_smallCoefficientAction (ν))
  let m : SmallSpace.{0} d.E.hilbert.V ≃ₗᵢ[ℂ] B := moduleIso.{0} d.E.hilbert
  let U := (E).toLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap.comp
    m.toLinearIsometry.toContinuousLinearMap
  have hU : Function.Surjective U := (E).toLinearIsometryEquiv.surjective.comp m.surjective
  have hC : KasparovCycle.IsHomomorphismCycle (EquivHom.id (smallCoefficientObject N)).toHom
      (smallCoefficientCycle N c).toKasparovCycle := by
    refine ⟨U,hU,?_,?_,?_,?_,?_⟩
    · intro x y
      change star (shrinkUp (m x)) * shrinkUp (m y) = shrinkUp (star (m x)*m y)
      rw [map_mul,map_star]
    · intro g x
      change shrinkUp (m (m.symm (ν g (m x)))) = β g (shrinkUp (m x))
      rw [LinearIsometryEquiv.apply_symm_apply,shrinkUp_smallCoefficientAction]
    · intro a x
      let b : SmallCStar.{0} B := a
      change shrinkUp (m (m.symm (shrinkDown b*m x))) = b*shrinkUp (m x)
      rw [LinearIsometryEquiv.apply_symm_apply,map_mul]
      exact congrArg (fun y => y*shrinkUp (m x)) (shrinkEquiv.symm_apply_apply b)
    · apply Subtype.ext
      ext x
      change m.symm (m x) = x
      exact m.symm_apply_apply x
    · apply Subtype.ext
      ext x
      change m.symm 0 = 0
      exact map_zero _
  exact (ofHom_eq_of_isHomomorphismCycle _ _ hC).symm.trans (ofHom_id _)

theorem smallCoefficientObject_isZero (h : IsZero N) : IsZero (smallCoefficientObject N) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have hc : cls (selfCycle (EquivHom.id N)) = 𝟙 N :=
    (ofHom_eq_cls_selfCycle (EquivHom.id N)).symm.trans (ofHom_id N)
  have hZ : cls (selfCycle (EquivHom.id N)) = 0 := hc.trans ((IsZero.iff_id_eq_zero _).mp h)
  have h' := smallCoefficientCycle_class_congr N
    (d := KK.Group.zeroCycleC (ν) (ν)) hZ
  have h0 : Subsingleton (transportCycle (KK.Group.zeroCycleC (ν) (ν)) (E)
      (shrinkUp_smallCoefficientAction (ν)) shrinkDown
      (shrinkDown_smallCoefficientAction (ν))).E.hilbert.V := inferInstanceAs (Subsingleton PUnit)
  have hS : Subsingleton (smallCoefficientCycle N (KK.Group.zeroCycleC (ν) (ν))).E.hilbert.V :=
    (moduleIso.{0} (transportCycle (KK.Group.zeroCycleC (ν) (ν)) (E)
      (shrinkUp_smallCoefficientAction (ν)) shrinkDown
      (shrinkDown_smallCoefficientAction (ν))).E.hilbert).injective.subsingleton
  exact (smallCoefficient_identity N).symm.trans (h'.trans (zeroCycle_class_of_subsingleton _ hS))

theorem smallCoefficientObject_weaklyContractible (h : MeyerNest.WeaklyContractible N) :
    MeyerNest.WeaklyContractible (smallCoefficientObject N) := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  exact smallCoefficientObject_isZero (N.res K) (h.isZero K hK)

end Bost.Almost

namespace Bost.Paper

open Bost.Almost Bost.LocallyCompact MeasureTheory MeasureTheory.Measure

universe u v

theorem almost_of_smallCoefficient (h : Almost.{0,v}) : Almost.{u,v} := by
  intro G _ _ _ _ _ _ _ _ μ _ _ N hN
  let : Small.{0} N.alg.carrier := smallOfSeparable N.alg.carrier
  let N₀ := smallCoefficientObject N
  have hN₀ : WeaklyContractible N₀ :=
    (weaklyContractible_iff N₀).mpr
      (smallCoefficientObject_weaklyContractible N ((weaklyContractible_iff N).mp hN))
  exact vanishingK_of_coefficientInverse (B := N.alg.carrier) (D := N₀.alg.carrier)
    (α := N.alg.action) (β := N₀.alg.action) μ shrinkUp shrinkDown
    (fun _ => shrinkEquiv.apply_symm_apply _)
    (shrinkUp_smallCoefficientAction N.alg.action) (shrinkDown_smallCoefficientAction N.alg.action)
    (h μ N₀ hN₀)

end Bost.Paper
