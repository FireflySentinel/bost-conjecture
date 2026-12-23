module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingConnectionDefects

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B C D : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D] [SeparableSpace D]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [Fact (IsCStar 𝕜 D)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]

universe w

namespace SkandalisLinkingInput

variable {c : Bost.KK.Uniqueness.Cyc.{w} α β} {d : Bost.KK.Uniqueness.Cyc.{w} β γ} {b : Bost.KK.Uniqueness.Cyc.{w} γ δ}
    {v : Bost.KK.Uniqueness.Cyc.{w} α γ} {w : Bost.KK.Uniqueness.Cyc.{w} β δ} {f : Bost.KK.Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)

local notation "M" => f.E.hilbert
local notation "N" => w.E.hilbert
local notation "P" => b.E.hilbert
local notation "H" => sumModule (sumModule M N) P
local notation "diag" => diag3 M N P

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "MC" => complexHilbert (H)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => realCalkinHom I.E

private theorem right_mul_square_of_gram {R : Type*} [CStarAlgebra R] (z t : R)
    (hz : IsSelfAdjoint z) (h : (star t*t)*(z*z-1)=0) : t*(z*z-1)=0 := by
  apply star_mul_self_eq_zero.mp
  rw [star_mul,star_sub,star_mul,hz.star_eq,star_one]
  calc _ = (z*z-1)*((star t*t)*(z*z-1)) := by noncomm_ring
    _ = 0 := by rw [h,mul_zero]

private theorem map_gram_defect_zero {R S : Type*} [Ring R] [StarRing R] [Algebra ℝ R]
    [Ring S] [StarRing S] [Algebra ℝ S] (p : R →⋆ₐ[ℝ] S) (z t k : R)
    (h : star t*t=k) (h₀ : p (k*(z*z-1))=0) :
    (star (p t)*p t)*(p z*p z-1)=0 := by
  rw [← map_star,← map_mul,h,← map_mul,← map_one p,← map_sub,← map_mul]
  exact h₀

private theorem square_creation_eq {R : Type*} [CStarAlgebra R] (z t t' : R) (hz : IsSelfAdjoint z)
    (h : z*t=t'*z) (h' : z*t'=t*z) (hGram : (star t*t)*(z*z-1)=0) :
    (z*z)*t=t := by
  have ht := right_mul_square_of_gram z t hz hGram
  have ht' : t*(z*z)=t := by
    exact sub_eq_zero.mp (by simpa only [mul_sub,mul_one] using ht)
  calc
    (z*z)*t = z*(z*t) := mul_assoc _ _ _
    _ = z*(t'*z) := congrArg (z*·) h
    _ = (z*t')*z := (mul_assoc _ _ _).symm
    _ = (t*z)*z := congrArg (·*z) h'
    _ = t*(z*z) := mul_assoc _ _ _
    _ = t := ht'

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_sq_T₁ (hf : IsSA f) (hw : IsSA w) (hb : IsSA b) (x : v.E.hilbert.V) :
    ((q) I.Z*(q) I.Z)*(q) (I.T₁ x)=(q) (I.T₁ x) := by
  have hg : v.grading.val (v.grading.val x)=x := congrArg (fun a : v.E.hilbert.adjointable => a.val x) v.grading_square
  let a := v.E.hilbert.inner x x
  let B := diag 0 0 (repAdj b.toKasparovCycle a)
  have hB : (((b.operator*b.operator-1)*repAdj b.toKasparovCycle a).val) ∈ (P).compactOperators :=
    b.compact_square a
  have hB' := star_val_mem_compact P (T := (b.operator*b.operator-1)*repAdj b.toKasparovCycle a) hB
  have ha : star a=a := v.E.hilbert.inner_star _ _
  have hbs : star b.operator=b.operator := hb
  rw [star_mul,star_sub,star_mul,star_one,repAdj_star,ha,hbs] at hB'
  have hEq : B*(I.Z*I.Z-1)=diag 0 0 (repAdj b.toKasparovCycle a*(b.operator*b.operator-1)) := by
    unfold B Z
    rw [← diag3_one M N P]
    simp only [diag3_mul,diag3_sub,zero_mul]
  have hGram : (q) (B*(I.Z*I.Z-1))=0 := by
    rw [hEq]
    exact (realCalkin_eq_zero I.E _).mpr
      (diag3_compact M N P (M).compactOperators.zero_mem (N).compactOperators.zero_mem hB')
  have h₁ := I.Z_T₁_quotient x
  have h₂ := I.Z_T₁_quotient (v.grading.val x)
  rw [hg] at h₂
  exact square_creation_eq ((q) I.Z) ((q) (I.T₁ x)) ((q) (I.T₁ (v.grading.val x)))
    ((I.Z_sa hf hw hb).map (q)) h₁ h₂
    (map_gram_defect_zero (q) I.Z (I.T₁ x) B (I.T₁_gram x x) hGram)

end SkandalisLinkingInput

end Bost.KK.Associativity
