module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingGrading
public import Bost.KK.Associativity.LinkingOperatorLift
public import Bost.KK.Associativity.NormalizationCompatibility
public import Bost.KK.Associativity.SkandalisFormula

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

variable {c : Uniqueness.Cyc.{w} α β} {d : Uniqueness.Cyc.{w} β γ} {b : Uniqueness.Cyc.{w} γ δ}
    {v : Uniqueness.Cyc.{w} α γ} {w : Uniqueness.Cyc.{w} β δ} {f : Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)

local notation "MF" => f.E.hilbert
local notation "N" => w.E.hilbert
local notation "P" => b.E.hilbert
local notation "H" => sumModule (sumModule MF N) P
local notation "diag" => diag3 MF N P

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "MC" => complexHilbert (H)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => realCalkinHom I.E

local instance coreCandidateHRealStar : StarModule ℝ (H).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance coreCandidateMRealStar : StarModule ℝ (MF).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def skandalisCandidate (m u : (H).adjointable) : (MF).adjointable :=
  let Hraw := (m*u)*I.X+(m*(1-u))*I.Y+(1-m)*I.Z
  let H₀ := (1/2 : ℝ) • (Hraw+star Hraw)
  let S := realNormalizeCutoff (H) H₀ (1/3)
  let F₀ := compress3 MF N P S
  (1/2 : ℝ) • (F₀-f.grading*F₀*f.grading)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem candidate_core (m u : (H).adjointable)
    (hHsa : IsSelfAdjoint (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)))
    (hHE : Commute ((q) I.e₀) (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)))
    (hHodd : (q) I.Γ*(skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z))=
      -((skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z))*(q) I.Γ))
    (hPComm : ∀ x, Commute ((q) (I.π x)) (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)))
    (hPos : ∀ x, (q) (I.π x)*(normalizeCutoff (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)) (1/3)*
      normalizeCutoff (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)) (1/3))=(q) (I.π x)) :
    let F := I.skandalisCandidate m u
    star F=F ∧ f.grading*F=-(F*f.grading) ∧
    (q) (diag F 0 0)=(q) I.e₀*normalizeCutoff (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)) (1/3) ∧
    (∀ a, (F.val*f.representation a-f.representation a*F.val) ∈ (MF).compactOperators) ∧
    (∀ a, ((F.val*F.val-1)*f.representation a) ∈ (MF).compactOperators) ∧
    (∀ a, ((F.val-(star F).val)*f.representation a) ∈ (MF).compactOperators) := by
  have qm (x y : (H).adjointable) : (q) (x*y)=(q) x*(q) y := (q).toAlgHom.toRingHom.map_mul x y
  have qa (x y : (H).adjointable) : (q) (x+y)=(q) x+(q) y := (q).toAlgHom.toRingHom.map_add x y
  have qs (x y : (H).adjointable) : (q) (x-y)=(q) x-(q) y := RingHom.map_sub (q).toAlgHom.toRingHom x y
  have q1 : (q) 1=1 := (q).toAlgHom.toRingHom.map_one
  have qr (r : ℝ) (x : (H).adjointable) : (q) (r • x)=r • (q) x := (q).toAlgHom.toLinearMap.map_smul r x
  have qst (x : (H).adjointable) : (q) (star x)=star ((q) x) := (q).map_star' x
  let Mq := (q) m
  let Uq := (q) u
  let Xq := (q) I.X
  let Yq := (q) I.Y
  let Zq := (q) I.Z
  let Gq := (q) I.Γ
  let Eq := (q) I.e₀
  let Pq := fun a => (q) (I.π a)
  let a := Mq*Uq
  let b' := Mq*(1-Uq)
  let c' := 1-Mq
  let Hq := a*Xq+b'*Yq+c'*Zq
  have hEqSq : Eq*Eq=Eq := (qm _ _).symm.trans (congrArg (q) I.e₀_square)
  have hGqSq : Gq*Gq=1 := (qm _ _).symm.trans ((congrArg (q) I.Γ_square).trans q1)
  let Hraw := (m*u)*I.X+(m*(1-u))*I.Y+(1-m)*I.Z
  let H₀ := (1/2 : ℝ) • (Hraw+star Hraw)
  have h₁ : (q) (1-u)=1-(q) u := (qs _ _).trans (congrArg (fun z => z-(q) u) q1)
  have h₂ : (q) (1-m)=1-(q) m := (qs _ _).trans (congrArg (fun z => z-(q) m) q1)
  have hX : (q) ((m*u)*I.X)=a*Xq := (qm _ _).trans (congrArg (fun z => z*Xq) (qm _ _))
  have hY : (q) ((m*(1-u))*I.Y)=b'*Yq :=
    (qm _ _).trans (congrArg (fun z => z*Yq) ((qm _ _).trans (congrArg (fun z => Mq*z) h₁)))
  have hZ : (q) ((1-m)*I.Z)=c'*Zq := (qm _ _).trans (congrArg (fun z => z*Zq) h₂)
  have hHR : (q) Hraw=Hq :=
    (qa _ _).trans (congrArg₂ (fun z w => z+w) ((qa _ _).trans (congrArg₂ (fun z w => z+w) hX hY)) hZ)
  have hHsa' : IsSelfAdjoint Hq := hHsa
  have hst : (q) (star Hraw)=Hq := (qst _).trans ((congrArg star hHR).trans hHsa'.star_eq)
  have hH₀ : (q) H₀=Hq :=
    (qr _ _).trans ((congrArg (fun z => (1/2 : ℝ) • z)
      ((qa _ _).trans (congrArg₂ (fun z w => z+w) hHR hst))).trans (half_add_self_real Hq))
  have hH₀Sa : IsSelfAdjoint H₀ := half_symmetrized_selfAdjoint Hraw
  let S := realNormalizeCutoff (H) H₀ (1/3)
  let Sq := normalizeCutoff Hq (1/3)
  have hS : (q) S=Sq := by
    change (J).quotientStarHom (complexifyAdjointableHom (H) S)=_
    rw [map_realNormalizeCutoff (H) _ H₀ hH₀Sa (1/3) (by norm_num)]
    exact congrArg (fun x => normalizeCutoff x (1/3)) hH₀
  have hSSa := realNormalizeCutoff_selfAdjoint (H) H₀ hH₀Sa (1/3)
  have hSqE : Commute Eq Sq := normalizeCutoff_commute Hq hHsa _ (by norm_num) hHE
  have hSqP (a : A) : Commute (Pq a) Sq := normalizeCutoff_commute Hq hHsa _ (by norm_num) (hPComm a)
  have hSqOdd : Gq*Sq=-(Sq*Gq) := normalizeCutoff_anticommute Hq Gq hHsa _ (by norm_num) hHodd
  let F₀ := compress3 MF N P S
  let F := (1/2 : ℝ) • (F₀-f.grading*F₀*f.grading)
  have hF₀Sa : star F₀=F₀ := by dsimp only [F₀]; rw [compress3_star,hSSa.star_eq]
  have hFSa : star F=F := odd_part_selfAdjoint f.grading F₀ f.grading_star hF₀Sa
  have hFOdd : f.grading*F=-(F*f.grading) := odd_part_odd f.grading F₀ f.grading_square
  have hFq₀ : (q) (diag F₀ 0 0)=Eq*Sq*Eq :=
    (congrArg (q) (diag3_compress MF N P S)).trans
      ((qm _ _).trans (congrArg (fun z => z*Eq) ((qm _ _).trans (congrArg (fun z => Eq*z) hS))))
  have hFq : (q) (diag F 0 0)=Eq*Sq := by
    have hD : diag (F₀-f.grading*F₀*f.grading) 0 0=
        diag F₀ 0 0-(diag f.grading 0 0)*(diag F₀ 0 0)*(diag f.grading 0 0) := by
      simp only [diag3_mul,diag3_sub,zero_mul,sub_self]
    have hΓF : diag f.grading 0 0=I.e₀*I.Γ := by unfold e₀ Γ; simp only [diag3_mul,one_mul,zero_mul]
    have hds : diag F 0 0=(1/2 : ℝ) • (diag F₀ 0 0-(diag f.grading 0 0)*(diag F₀ 0 0)*(diag f.grading 0 0)) :=
      (diag3_smul_real (f := f) (w := w) (b := b) (1/2) _).trans (congrArg (fun z => (1/2 : ℝ) • z) hD)
    have hGE : (q) (diag f.grading 0 0)=Eq*Gq := (congrArg (q) hΓF).trans (qm _ _)
    have hprod : (q) ((diag f.grading 0 0)*(diag F₀ 0 0)*(diag f.grading 0 0))=
        (Eq*Gq)*(Eq*Sq*Eq)*(Eq*Gq) :=
      (qm _ _).trans (congrArg₂ (fun z w => z*w)
        ((qm _ _).trans (congrArg₂ (fun z w => z*w) hGE hFq₀)) hGE)
    exact (congrArg (q) hds).trans ((qr _ _).trans ((congrArg (fun z => (1/2 : ℝ) • z)
      ((qs _ _).trans (congrArg₂ (fun z w => z-w) hFq₀ hprod))).trans
      (corner_symm_odd hEqSq hGqSq (I.e₀_Γ_commute.map (q)) hSqE hSqOdd)))
  have hPqE (a : A) : Pq a*Eq=Pq a ∧ Eq*Pq a=Pq a := by
    constructor
    · exact (qm _ _).symm.trans (congrArg (q) (I.e₀_π_mul a).2)
    · exact (qm _ _).symm.trans (congrArg (q) (I.e₀_π_mul a).1)
  have hFcomm (a : A) : (F.val*f.representation a-f.representation a*F.val) ∈ (MF).compactOperators := by
    apply I.compact_first_of_q_zero (F*repAdj f.toKasparovCycle a-repAdj f.toKasparovCycle a*F)
    have he : diag (F*repAdj f.toKasparovCycle a-repAdj f.toKasparovCycle a*F) 0 0=
        diag F 0 0*I.π a-I.π a*diag F 0 0 := by
      unfold π
      simp only [diag3_mul,diag3_sub,zero_mul,sub_self]
    exact (congrArg (q) he).trans ((qs _ _).trans ((congrArg₂ (fun z w => z-w)
      ((qm _ _).trans (congrArg (fun z => z*Pq a) hFq))
      ((qm _ _).trans (congrArg (fun z => Pq a*z) hFq))).trans
      (corner_commute_local (hSqP a) (hPqE a).1 (hPqE a).2)))
  have hFsquare (a : A) : ((F.val*F.val-1)*f.representation a) ∈ (MF).compactOperators := by
    apply I.compact_first_of_q_zero ((F*F-1)*repAdj f.toKasparovCycle a)
    have he : diag ((F*F-1)*repAdj f.toKasparovCycle a) 0 0=
        (diag F 0 0*diag F 0 0-I.e₀)*I.π a := by
      unfold e₀ π
      simp only [diag3_mul,diag3_sub,zero_mul,sub_self]
    exact (congrArg (q) he).trans ((qm _ _).trans ((congrArg (fun z => z*Pq a)
      ((qs _ _).trans (congrArg (fun z => z-Eq)
        ((qm _ _).trans (congrArg₂ (fun z w => z*w) hFq hFq))))).trans
      (corner_square_local hEqSq hSqE (hSqP a) (hPqE a).2 (hPos a))))
  have hFstar (a : A) : ((F.val-(star F).val)*f.representation a) ∈ (MF).compactOperators := by
    rw [hFSa,sub_self,zero_mul]
    exact (MF).compactOperators.zero_mem
  exact ⟨hFSa,hFOdd,hFq,hFcomm,hFsquare,hFstar⟩

end SkandalisLinkingInput

end Bost.KK.Associativity
