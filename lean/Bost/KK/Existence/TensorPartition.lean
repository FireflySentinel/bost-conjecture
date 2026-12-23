module

public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Existence.TensorDefectSet

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G A B C I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous]
  (c : KasparovCycle β γ) (d : KasparovCycle α β) [c.E.StronglyContinuous] [d.E.StronglyContinuous]

local notation "M" => d.E.hilbert
local notation "T" => c.tensorHilbert (M)
local notation "E" => c.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "amp" => c.tensorAmpHom (M)
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)
local notation "Γ" => c.tensorGrading (M) d.grading d.grading_star d.grading_square
set_option backward.isDefEq.respectTransparency false

open Bost.Analytic

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [c.E.StronglyContinuous] [d.E.StronglyContinuous] in
theorem tensorGrading_amp_shift (K : (M).adjointable) :
    (Γ)*(amp) K=(amp) (d.grading*K*d.grading)*(Γ) := by
  apply Subtype.ext
  apply c.tensor_ext (M)
  intro x y
  change (Γ).val (((amp) K).val (c.generalTensorCreation (M) x y))=
    ((amp) (d.grading*K*d.grading)).val ((Γ).val (c.generalTensorCreation (M) x y))
  rw [tensorAmpHom_creation,tensorGrading_creation,tensorGrading_creation,tensorAmpHom_creation]
  have he : d.grading.val (d.grading.val x)=x := congrArg (fun S : (M).adjointable => S.val x) d.grading_square
  change c.generalTensorCreation (M) (d.grading.val (K.val x)) (c.grading.val y)=
    c.generalTensorCreation (M) (d.grading.val (K.val (d.grading.val (d.grading.val x)))) (c.grading.val y)
  rw [he]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [c.E.StronglyContinuous] [d.E.StronglyContinuous] in
theorem tensorAmp_first_odd : (Γ)*(P)=-((P)*(Γ)) := by
  apply Subtype.ext
  apply c.tensor_ext (M)
  intro x y
  change (Γ).val (((P)).val (c.generalTensorCreation (M) x y)) = -((P).val ((Γ).val (c.generalTensorCreation (M) x y)))
  rw [tensorAmpHom_creation,tensorGrading_creation,tensorGrading_creation,tensorAmpHom_creation]
  have he := congrArg (fun S : (M).adjointable => S.val x) d.operator_odd
  change d.grading.val (d.operator.val x)=-(d.operator.val (d.grading.val x)) at he
  rw [he,map_neg,neg_apply]

end Bost.Analytic.KasparovCycle
