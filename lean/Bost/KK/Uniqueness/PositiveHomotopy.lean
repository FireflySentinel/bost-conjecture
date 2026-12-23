module

public import Bost.KK.Uniqueness.EquivariantLocal
public import Bost.KK.Uniqueness.Normalization
public import Bost.KK.Uniqueness.LocalizedPositivity
public import Bost.KK.RealCStar.NormalizePath
public import Bost.KK.Uniqueness.Homotopy

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Uniqueness

open Analytic Statement RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)

local notation "HM" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "K" => c.E.hilbert.compactOperators
local notation "z" => c.toKasparovCycle
local notation "L" => pseudolocal z
local notation "N" => equivariantPseudolocal c
local notation "π" => repAdj z

local instance positiveHomotopyRealNormedAlgebra : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance positiveHomotopyRealStarModule : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]
local instance positiveHomotopyStar : Star D := (inferInstance : StarRing D).toStarMul.toInvolutiveStar.toStar
local instance positiveHomotopyAlgebra : Algebra ℝ D := (positiveHomotopyRealNormedAlgebra c).toAlgebra
local instance positiveHomotopyNorm : Norm N := (SubringClass.toNormedRing (equivariantPseudolocal c)).toNorm
local instance positiveHomotopySub : Sub L := subOfRing (pseudolocalRing z)
local instance positiveHomotopyPow : Pow L ℕ := by
  let := pseudolocalRing z
  infer_instance
local instance positiveHomotopyCalkinPow [Nontrivial L] : Pow (LocalCalkin z) ℕ := by
  let := localCalkinRing z
  infer_instance

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
private theorem op_mem (F : c.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
    (c.E.translateMap g F.val.val-F.val.val)*c.representation a) : F.val ∈ N :=
  ⟨F.property.2.1, fun a => ⟨fun g => F.property.2.2.2.2 g a,hF a⟩⟩

private theorem comp_sq_sub_eq {X Y Z : Type*} [Ring X] [Algebra ℝ X] [Ring Y] [Algebra ℝ Y]
    [Ring Z] [Algebra ℝ Z] (j : X →ₐ[ℝ] Y) (p : Y →ₐ[ℝ] Z) (b' f g : X) (b x y : Y)
    (hb : j b'=b) (hf : j f=x) (hg : j g=y) (h : p b=(p x-p y)^2) :
    (p.comp j) b'=((p.comp j) f-(p.comp j) g)^2 := by
  simp only [AlgHom.comp_apply, hb, hf, hg, h]

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
private theorem mem_of_sub_sq (b x y : L) (hx : x.val ∈ N) (hy : y.val ∈ N)
    (h : b-(x-y)^2 ∈ (locallyCompactIdeal z).ideal) : b.val ∈ N := by
  have hk := locallyCompact_mem_equivariantPseudolocal c (b-(x-y)^2) h
  have hd : ((x-y)^2).val ∈ N := by
    have e : ((x-y)^2).val=(x.val-y.val)^2 := SubmonoidClass.coe_pow (x-y) 2
    rw [e]
    exact pow_mem (sub_mem hx hy) 2
  have hh := add_mem hk hd
  change b.val-((x-y)^2).val+((x-y)^2).val ∈ N at hh
  rwa [sub_add_cancel] at hh

variable [hD : Nontrivial ↥(c.E.hilbert.adjointable)]
  [hL : Nontrivial ↥(pseudolocal c.toKasparovCycle)]
local notation "q" => localCalkinMap z
local notation "J" => locallyCompactIdeal z

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
omit hD in
private theorem normalized_admissible (H : N) (hS : IsSelfAdjoint H.val)
    (hOdd : c.grading*H.val = -(H.val*c.grading))
    (hSq : q (equivariantToPseudolocal c H)*q (equivariantToPseudolocal c H)=1) :
    c.toKasparovCycle.admissibleOperator H.val := by
  refine ⟨hOdd,H.property.1,?_,?_,fun g a => (H.property.2 a).1 g⟩
  · let T : L := (equivariantToPseudolocal c H)*(equivariantToPseudolocal c H)-1
    have hT : T ∈ (J).ideal := RealCStar.sq_sub_one_mem (J) _ hSq
    intro a
    exact ((mem_locallyCompactIdeal z T).mp hT a).1
  · intro a
    rw [hS.star_eq,sub_self,zero_mul]; exact Submodule.zero_mem _

private def goodStart : N := ⟨c.operator,operator_mem_equivariantPseudolocal c⟩
private def goodFinish (F : c.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
    (c.E.translateMap g F.val.val-F.val.val)*c.representation a) : N := ⟨F.val,op_mem c F hF⟩

private abbrev goodQuotient : N →ₐ[ℝ] LocalCalkin z := (q).toAlgHom.comp (equivariantToPseudolocal c)

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
omit hD in
private theorem goodQuotient_apply (T : N) : goodQuotient c T = q (equivariantToPseudolocal c T) := rfl

omit [CStarRing A] [IsTopologicalGroup G] in
include hD hL in
private theorem positive_local_anti (he : IsSA c) (F : c.toKasparovCycle.Operator)
    (hFs : star F.val=F.val) (hpos : ∀ a, ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := HM)
      ((π a).val*(c.operator.val*F.val.val+F.val.val*c.operator.val)*(π (star a)).val+k)) :
    Pos (q (opPseudolocal z c.toKasparovCycle.operatorPoint*opPseudolocal z F+
      opPseudolocal z F*opPseudolocal z c.toKasparovCycle.operatorPoint)) := by
  let fL := opPseudolocal z c.toKasparovCycle.operatorPoint
  let gL := opPseudolocal z F
  have hfs : star fL=fL := Subtype.ext he
  have hgs : star gL=gL := Subtype.ext hFs
  have haS : IsSelfAdjoint (fL*gL+gL*fL) := RealCStar.selfAdjoint_anticommutator hfs hgs
  have hanti : Pos (q (fL*gL+gL*fL)) := by
    apply local_pos_of_localized z _ haS
    intro a
    change ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := HM)
      ((π (star a)).val*(c.operator.val*F.val.val+F.val.val*c.operator.val)*(π a).val+k)
    simpa only [star_star] using hpos (star a)
  exact hanti

omit [CStarRing A] in
include hD hL in
private theorem exists_goodLift (he : IsSA c) (F : c.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
    (c.E.translateMap g F.val.val-F.val.val)*c.representation a)
    (hFs : star F.val=F.val) (hpos : ∀ a, ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := HM)
      ((π a).val*(c.operator.val*F.val.val+F.val.val*c.operator.val)*(π (star a)).val+k)) :
    ∃ b : N, IsSelfAdjoint b.val ∧ Commute c.grading b.val ∧ ‖b‖<3 ∧
      goodQuotient c b=(goodQuotient c (goodStart c)-goodQuotient c (goodFinish c F hF))^2 := by
  let fL := opPseudolocal z c.toKasparovCycle.operatorPoint
  let gL := opPseudolocal z F
  have hanti := positive_local_anti c he F hFs hpos
  obtain ⟨b,hbs,hbc,hbn,hbl⟩ := exists_evenLift z (hL := hL) c.toKasparovCycle.operatorPoint F he hFs hanti
  have hbGood : b.val ∈ N :=
    mem_of_sub_sq c b fL gL (goodStart c).property (goodFinish c F hF).property hbl
  exact ⟨⟨b.val,hbGood⟩,congrArg Subtype.val hbs.star_eq,congrArg Subtype.val hbc.eq,hbn,
    comp_sq_sub_eq (equivariantToPseudolocal c) (q).toAlgHom ⟨b.val,hbGood⟩ (goodStart c)
      (goodFinish c F hF) b fL gL rfl rfl rfl (RealCStar.quotient_pow_sub (J) b fL gL hbl)⟩

omit [CStarRing A] in
include hD hL in
private theorem exists_goodPath (he : IsSA c) (F : c.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
    (c.E.translateMap g F.val.val-F.val.val)*c.representation a)
    (hFs : star F.val=F.val) (hpos : ∀ a, ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := HM)
      ((π a).val*(c.operator.val*F.val.val+F.val.val*c.operator.val)*(π (star a)).val+k)) :
    ∃ H : C(I,N), H 0=goodStart c ∧ H 1=goodFinish c F hF ∧ ∀ t,
      IsSelfAdjoint (H t).val ∧ c.grading*(H t).val=-((H t).val*c.grading) ∧
      goodQuotient c (H t)*goodQuotient c (H t)=1 := by
  refine (exists_goodLift c he F hF hFs hpos).elim fun b' h => ?_
  have hqcont : Continuous (goodQuotient c) :=
    (J).quotientStarHom_continuous.comp (continuous_equivariantToPseudolocal c)
  have hφcont : Continuous (equivariantPseudolocal c).val := continuous_subtype_val
  have hqn (T : N) : ‖goodQuotient c T‖ ≤ ‖T‖ := (J).quotientMap_norm_le (equivariantToPseudolocal c T)
  have hφn (T : N) : ‖(equivariantPseudolocal c).val T‖ ≤ ‖T‖ := le_rfl
  have hFq : goodQuotient c (goodStart c)*goodQuotient c (goodStart c)=1 := by
    rw [goodQuotient_apply]
    exact operator_square_localCalkin z (hL := hL) c.toKasparovCycle.operatorPoint
  have hGq : goodQuotient c (goodFinish c F hF)*goodQuotient c (goodFinish c F hF)=1 := by
    rw [goodQuotient_apply]
    exact operator_square_localCalkin z (hL := hL) F
  exact exists_normalizedPath («N» := ↥(equivariantPseudolocal c)) («D» := ↥(c.E.hilbert.adjointable))
    («Q» := LocalCalkin z) (equivariantPseudolocal c).val (goodQuotient c) hφcont hqcont hφn hqn
    (goodStart c) (goodFinish c F hF) b' c.grading h.2.2.1 h.1 h.2.1 he hFs c.operator_odd
    F.property.1 hFq hGq h.2.2.2

omit [CStarRing A] in
omit hD in
private theorem homotopy_of_goodPath (F : c.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
    (c.E.translateMap g F.val.val-F.val.val)*c.representation a)
    (H : C(I,N)) (hH0 : H 0=goodStart c) (hH1 : H 1=goodFinish c F hF)
    (hH : ∀ t, IsSelfAdjoint (H t).val ∧ c.grading*(H t).val=-((H t).val*c.grading) ∧
      goodQuotient c (H t)*goodQuotient c (H t)=1) :
    Nonempty (ContinuousKasparovHomotopy c (withOperator c F hF)) := by
  have hadm (t : I) : c.toKasparovCycle.admissibleOperator (H t).val := normalized_admissible c (H t) (hH t).1 (hH t).2.1 (hH t).2.2
  let P : Path c.toKasparovCycle.operatorPoint F := ⟨⟨fun t => ⟨(H t).val,hadm t⟩,
    (continuous_subtype_val.comp H.continuous).subtype_mk _⟩,
    Subtype.ext (congrArg (fun T : N => T.val) hH0),Subtype.ext (congrArg (fun T : N => T.val) hH1)⟩
  have hJoint (a : A) : Continuous fun p : G × I =>
      (c.E.translateMap p.1 (P p.2).val.val-(P p.2).val.val)*c.representation a := continuous_defect_path c H a
  refine ⟨⟨Group.realizeContinuousOperatorPath c P hJoint,?_,?_⟩⟩
  · have h := Group.realizeOperatorEvaluation z P 0
    change KasparovFiberEvaluation (Group.realizeOperatorHomotopy z P) 0 z
    simpa only [P.source,KasparovCycle.ofOperator_operatorPoint] using h
  · have h := Group.realizeOperatorEvaluation z P 1
    change KasparovFiberEvaluation (Group.realizeOperatorHomotopy z P) 1 (c.toKasparovCycle.ofOperator F)
    simpa only [P.target] using h

omit [CStarRing A] in
omit hD hL in
theorem exists_positiveOperatorHomotopy (he : IsSA c) (F : c.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
    (c.E.translateMap g F.val.val-F.val.val)*c.representation a)
    (hFs : star F.val=F.val) (hpos : ∀ a, ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := HM)
      ((π a).val*(c.operator.val*F.val.val+F.val.val*c.operator.val)*(π (star a)).val+k)) :
    Nonempty (ContinuousKasparovHomotopy c (withOperator c F hF)) := by
  rcases subsingleton_or_nontrivial ↥(c.E.hilbert.adjointable) with hd | hd
  · rw [withOperator_self c F hF (Subsingleton.elim _ _)]
    exact ⟨Group.constantHomotopy c⟩
  let : Nontrivial ↥(c.E.hilbert.adjointable) := hd
  let : Nontrivial ↥(pseudolocal c.toKasparovCycle) := ⟨⟨0,1,fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  obtain ⟨H,hH0,hH1,hH⟩ := exists_goodPath c he F hF hFs hpos
  exact homotopy_of_goodPath c F hF H hH0 hH1 hH

end Bost.KK.Uniqueness
