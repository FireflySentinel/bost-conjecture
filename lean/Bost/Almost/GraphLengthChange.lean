module

public import Bost.Almost.TensorUnit
public import Bost.Almost.GraphAction
public import Bost.LocallyCompact.HaarWeightLimit

@[expose] public noncomputable section

open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue

universe w w₁ w₂

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L M : ContinuousLength G}
    (h : ∀ g, L g≤M g)

def WeightedPairedCovariance.enlargeLength {E : BanachPair ℂ B} (c : WeightedPairedCovariance α β L E) :
    WeightedPairedCovariance α β M E where
  group := c.group.enlargeLength h
  right :=
    { action := c.right.action.enlargeLength h
      representation := c.right.representation
      representation_bound := c.right.representation_bound
      covariant := c.right.covariant }
  right_group := congrArg (fun a : WeightedAction (𝕜:=ℂ) L E.Right => a.enlargeLength h) c.right_group
  left := c.left
  left_bound := c.left_bound
  left_mul := c.left_mul
  left_covariance := c.left_covariance
  module_operator := c.module_operator

def BanachCycle.enlargeLength (x : BanachCycle.{w} α β L) : BanachCycle.{w} α β M where
  E := x.E
  cov := WeightedPairedCovariance.enlargeLength h x.cov
  dense_left := x.dense_left
  dense_right := x.dense_right
  grading := x.grading
  grading_module := x.grading_module
  grading_sq := x.grading_sq
  grading_source := x.grading_source
  grading_translate := x.grading_translate
  op := x.op
  op_module := x.op_module
  op_odd := x.op_odd
  defects :=
    { commutator := x.defects.commutator
      localizedConjugate := x.defects.localizedConjugate
      continuous_localizedConjugate := x.defects.continuous_localizedConjugate }
  square := x.square

def BanachCycle.Evaluation.enlargeLength {z : BanachCycle.{w} α (sectionAction (J:=I) β) L} {t : I}
    {x : BanachCycle.{w} α β L} (e : z.Evaluation t x) :
    (z.enlargeLength h).Evaluation t (x.enlargeLength h) where
  left := e.left
  right := e.right
  left_surjective := e.left_surjective
  right_surjective := e.right_surjective
  left_ker := e.left_ker
  right_ker := e.right_ker
  left_coeff := e.left_coeff
  right_coeff := e.right_coeff
  pairing := e.pairing
  left_group := e.left_group
  right_group := e.right_group
  left_source := e.left_source
  right_source := e.right_source
  left_grading := e.left_grading
  right_grading := e.right_grading
  left_op := e.left_op
  right_op := e.right_op

def BanachHomotopy.enlargeLength {x y : BanachCycle.{w} α β L} (e : BanachHomotopy x y) :
    BanachHomotopy (x.enlargeLength h) (y.enlargeLength h) where
  path := e.path.enlargeLength h
  start := e.start.enlargeLength h
  finish := e.finish.enlargeLength h

def BanachCycle.Iso.enlargeLength {x : BanachCycle.{w₁} α β L} {y : BanachCycle.{w₂} α β L} (e : x.Iso y) :
    (x.enlargeLength h).Iso (y.enlargeLength h) where
  left := e.left
  right := e.right
  left_coeff := e.left_coeff
  right_coeff := e.right_coeff
  pairing := e.pairing
  left_group := e.left_group
  right_group := e.right_group
  left_source := e.left_source
  right_source := e.right_source
  left_grading := e.left_grading
  right_grading := e.right_grading
  left_op := e.left_op
  right_op := e.right_op

def BanachKK.enlargeLength : BanachKK.{w} α β L→BanachKK.{w} α β M :=
  BanachKK.lift (fun x => (x.enlargeLength h).toKK)
    (fun _ _ e => BanachCycle.toKK_eq_of_homotopy (e.enlargeLength h))
    (fun _ _ e => BanachCycle.toKK_eq_of_iso (e.enlargeLength h))

@[simp] theorem BanachKK.enlargeLength_toKK (x : BanachCycle.{w} α β L) :
    BanachKK.enlargeLength h x.toKK=(x.enlargeLength h).toKK := rfl

def scalarBanachUnit_enlargeLengthIso :
    ((scalarBanachUnit L).enlargeLength h).Iso (scalarBanachUnit M) where
  left := ContinuousLinearEquiv.refl ℂ _
  right := ContinuousLinearEquiv.refl ℂ _
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

theorem scalarBanachUnit_enlargeLength :
    ((scalarBanachUnit L).enlargeLength h).toKK=(scalarBanachUnit M).toKK :=
  BanachCycle.toKK_eq_of_iso (scalarBanachUnit_enlargeLengthIso h)

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem isCompact_dividedOrbitLength (hQ : IsProperMap (fun g : Q => g • (0 : V))) (i : ℕ) (R : ℝ) :
    IsCompact {g : Q | dividedLength C.orbitLength i g≤R} := by
  have h := hQ.isCompact_preimage (isCompact_closedBall (0 : V) (R*((i:ℝ)+1)))
  convert h using 1
  ext g
  change dividedLength C.orbitLength i g≤R ↔ Dist.dist (g • (0:V)) 0≤R*((i:ℝ)+1)
  rw [dividedLength_apply,dist_zero_right]
  exact div_le_iff₀ (by positivity)

end Chart

end Bost.Lafforgue
