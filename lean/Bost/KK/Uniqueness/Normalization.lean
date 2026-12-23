module

public import Bost.KK.Uniqueness.LocalQuotient
public import Bost.KK.RealCStar.EvenLift

@[expose] public noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Uniqueness

open Analytic Statement RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

local notation "HM" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "K" => c.E.hilbert.compactOperators
local notation "π" => repAdj c
local notation "L" => pseudolocal c

local instance normalizationRealNormedAlgebra : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance normalizationRealStarModule : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]


abbrev opPseudolocal (F : c.Operator) : L := ⟨F.val,F.property.2.1⟩

abbrev gradingPseudolocal : L := ⟨c.grading,fun a => by
  change c.grading.val*c.representation a-c.representation a*c.grading.val ∈ K
  rw [c.representation_even,sub_self]; exact Submodule.zero_mem _⟩

variable [hL : Nontrivial ↥(pseudolocal c)] [hD : Nontrivial ↥(c.E.hilbert.adjointable)]
include hL hD
local notation "q" => localCalkinMap c
local notation "J" => locallyCompactIdeal c
local notation "Γ" => gradingPseudolocal c

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
omit hD in
theorem operator_square_localCalkin (F : c.Operator) : q (opPseudolocal c F) * q (opPseudolocal c F) = 1 := by
  let T : L := opPseudolocal c F * opPseudolocal c F - 1
  have hr (a : A) : (T.val*π a).val ∈ K := F.property.2.2.1 a
  have hT : T ∈ (J).ideal := by
    apply (mem_locallyCompactIdeal c T).2
    intro a
    refine ⟨hr a,?_⟩
    have he : π a*T.val = T.val*π a - (T.val*π a-π a*T.val) := by abel
    rw [he]
    exact Submodule.sub_mem _ (hr a) (T.property a)
  have hz := (RealCStar.ClosedStarIdeal.quotientStarHom_eq_zero (J)).2 hT
  change q (opPseudolocal c F * opPseudolocal c F - 1) = 0 at hz
  rw [map_sub,map_mul,map_one] at hz
  exact sub_eq_zero.mp hz

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] hL hD in
private theorem gradingNorm : ‖Γ‖ ≤ 1 := by
  change ‖c.grading‖ ≤ 1
  have h := CStarRing.norm_star_mul_self (x := c.grading)
  rw [c.grading_star,c.grading_square] at h
  have h1 : ‖(1 : D)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg c.grading]

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] hL hD in
private theorem gradingSquare : Γ*Γ=1 := Subtype.ext c.grading_square
omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] hL hD in
private theorem gradingStar : star Γ=Γ := Subtype.ext c.grading_star

omit [CStarRing A] hD in
theorem exists_evenLift (F G : c.Operator) (hF : star F.val=F.val) (hG : star G.val=G.val)
    (hanti : Pos (q (opPseudolocal c F*opPseudolocal c G+opPseudolocal c G*opPseudolocal c F))) :
    ∃ b : L, IsSelfAdjoint b ∧ Commute Γ b ∧ ‖b‖ < 3 ∧
      b - (opPseudolocal c F-opPseudolocal c G)^2 ∈ (J).ideal := by
  exact RealCStar.exists_evenLift_of_positive (J) (opPseudolocal c F) (opPseudolocal c G) Γ
    (Subtype.ext hF) (Subtype.ext hG) (gradingStar c) (gradingSquare c) (gradingNorm c)
    (Subtype.ext F.property.1) (Subtype.ext G.property.1)
    (operator_square_localCalkin c F) (operator_square_localCalkin c G) hanti

end Bost.KK.Uniqueness
