module

public import Bost.Criterion.Universal.MeyerCompactValue
public import Bost.Criterion.Universal.MeyerNormalization

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization KK.Group

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {D : Type w'} [Category.{w} D] [Preadditive D] {F : StarObj.{u} 𝕜 G ⥤ D}
  (hH : HomotopyInvariant F) (hM : MoritaStable F) (hE : SplitExact F)
  (X : Obj.{u} 𝕜 G)

local instance meyerIdentityCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

local notation "c" => selfCycle (EquivHom.id X)
local notation "d" => addEvenStandard c
local notation "s" => addedEvenStandard c

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem selfCycle_SA : Uniqueness.IsSA c := star_zero _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem selfCycle_added_grading : (d).grading=1 := by
  change diagAdj _ _ (1,1)=1
  exact map_one _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem selfCycle_added_rep_val (a : X.alg.carrier) :
    (repHom (d) a).val = ((Matrix2.corner X 0).toHom a).val.val := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · rfl
  · change (0 : X.alg.carrier)*(show X.alg.carrier from z.2)=0
    exact zero_mul _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem selfCycle_added_compact (a : X.alg.carrier) : (repHom (d) a).val∈(d).E.hilbert.compactOperators := by
  rw [selfCycle_added_rep_val X a]
  exact ((Matrix2.corner X 0).toHom a).property

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem selfCycle_added_repHom :
    compactRepHom (d) (selfCycle_added_compact X) = Matrix2.corner X 0 := by
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  exact selfCycle_added_rep_val X a

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem selfCycle_added_corner : (s).cornerData.corner=Matrix2.corner X 1 :=
  EquivHom.ext fun _ => rfl

include hH in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycleValue_identity :
    cycleValue hM hE (d) (addEvenStandard_SA _ (selfCycle_SA X)) (s)=𝟙 (F.obj X) := by
  have h := cycleValue_compact hH hM hE (d) (addEvenStandard_SA _ (selfCycle_SA X)) (s)
    (selfCycle_added_compact X) (selfCycle_added_grading X)
  have : IsIso (F.map (X:=X) (Y:=Matrix2.obj X) (s).cornerData.corner) := hM X (s).cornerData
  have hm : F.map (X:=X) (Y:=Matrix2.obj X) (s).cornerData.corner =
      F.map (X:=X) (Y:=Matrix2.obj X) (Matrix2.corner X 1) :=
    congrArg (fun a : EquivHom X (Matrix2.obj X) => F.map (X:=X) (Y:=Matrix2.obj X) a) (selfCycle_added_corner X)
  have hr : F.map (X:=X) (Y:=Matrix2.obj X) (compactRepHom (d) (selfCycle_added_compact X)) =
      F.map (X:=X) (Y:=Matrix2.obj X) (Matrix2.corner X 0) :=
    congrArg (fun a : EquivHom X (Matrix2.obj X) => F.map (X:=X) (Y:=Matrix2.obj X) a) (selfCycle_added_repHom X)
  change cycleValue hM hE (d) (addEvenStandard_SA _ (selfCycle_SA X)) (s) =
    F.map (X:=X) (Y:=Matrix2.obj X) (compactRepHom (d) (selfCycle_added_compact X))≫
      inv (F.map (X:=X) (Y:=Matrix2.obj X) (s).cornerData.corner) at h
  rw [h,hr,matrix2_corners_eq hH X,← hm,IsIso.hom_inv_id]

end Bost.Criterion.Universal
