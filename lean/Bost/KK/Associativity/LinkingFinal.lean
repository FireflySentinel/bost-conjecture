module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingRelations
public import Bost.KK.Associativity.LinkingIdeals
public import Bost.KK.Associativity.LinkingCandidateCore
public import Bost.KK.Associativity.LinkingCandidateProduct
public import Bost.KK.Associativity.LinkingCandidateOrbit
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

local instance finalAssemHRealStar : StarModule ℝ (H).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance finalAssemMRealStar : StarModule ℝ (MF).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem exists_from_weights (hc : IsSA c) (hd : IsSA d) (hb : IsSA b) (hv : IsSA v) (hw : IsSA w) (hf : IsSA f)
    (hXNC : Continuous fun g : G => I.E.translate g I.X)
    (hYNC : Continuous fun g : G => I.E.translate g I.Y)
    (hZNC : Continuous fun g : G => I.E.translate g I.Z)
    (m u : (H).adjointable)
    (hm : IsPos m) (hm₁ : IsPos (1-m)) (hu : IsPos u) (hu₁ : IsPos (1-u))
    (hmC : Continuous fun g : G => I.E.translate g m)
    (huC : Continuous fun g : G => I.E.translate g u)
    (hEq : ∀ g, (I.E.translate g m-m).val ∈ (H).compactOperators ∧ (I.E.translate g u-u).val ∈ (H).compactOperators)
    (hmK : ∀ x ∈ I.K₁.submodule, (q) m*x=0)
    (huK : ∀ x ∈ I.K₀.submodule, (q) u*x=0)
    (hmX : Commute ((q) m) ((q) I.X)) (huX : Commute ((q) u) ((q) I.X))
    (hmY : Commute ((q) m) ((q) I.Y)) (huY : Commute ((q) u) ((q) I.Y))
    (hmZ : Commute ((q) m) ((q) I.Z)) (huZ : Commute ((q) u) ((q) I.Z))
    (hmΓ : Commute ((q) m) ((q) I.Γ)) (huΓ : Commute ((q) u) ((q) I.Γ))
    (hmE : Commute ((q) m) ((q) I.e₀)) (huE : Commute ((q) u) ((q) I.e₀))
    (hmP : ∀ a, Commute ((q) m) ((q) (I.π a))) (huP : ∀ a, Commute ((q) u) ((q) (I.π a)))
    (hmu : Commute ((q) m) ((q) u))
    (hAnti : (1-(q) m)*((q) I.Y*(q) I.Z+(q) I.Z*(q) I.Y)=0)
    (hNeg : ∀ a, (1-(q) u)*((q) (I.π a)*((q) m*((q) I.Y*(q) I.Z+(q) I.Z*(q) I.Y))*star ((q) (I.π a)))⁻=0) :
    ∃ F' : f.toKasparovCycle.Operator, ∃ _hF' : ∀ a, Continuous fun g : G =>
      (f.E.translateMap g F'.val.val-F'.val.val)*f.representation a,
      star F'.val=F'.val ∧ PositiveAnticommutator f f.operator.val F'.val.val ∧
        ProductWith v.toKasparovCycle b.toKasparovCycle (f.toKasparovCycle.ofOperator F') I.T := by
  let Mq := (q) m
  let Uq := (q) u
  let Xq := (q) I.X
  let Yq := (q) I.Y
  let Zq := (q) I.Z
  let Gq := (q) I.Γ
  let Eq := (q) I.e₀
  let Pq := fun a => (q) (I.π a)
  have hm₀ : 0 ≤ Mq := realCalkin_nonneg I.E m hm
  have hu₀ : 0 ≤ Uq := realCalkin_nonneg I.E u hu
  have hmle : Mq ≤ 1 := sub_nonneg.mp (by simpa only [map_sub,map_one] using realCalkin_nonneg I.E _ hm₁)
  have hule : Uq ≤ 1 := sub_nonneg.mp (by simpa only [map_sub,map_one] using realCalkin_nonneg I.E _ hu₁)
  have hXS := (I.X_sa hc).map (q)
  have hYS := (I.Y_sa hv hd).map (q)
  have hZS := (I.Z_sa hf hw hb).map (q)
  let a := Mq*Uq
  let b' := Mq*(1-Uq)
  let Hq := skandalisRaw Mq Uq Xq Yq Zq
  have hHsa : IsSelfAdjoint Hq := skandalisRaw_sa hm₀.isSelfAdjoint hu₀.isSelfAdjoint hXS hYS hZS
    hmu hmX huX hmY huY hmZ
  have hPComm (x : A) : Commute (Pq x) Hq := by
    have hX : a*(Xq*Pq x-Pq x*Xq)=0 := by
      dsimp only [a]
      rw [mul_assoc,huK _ (I.X_comm_mem x),mul_zero]
    have hY : b'*(Yq*Pq x-Pq x*Yq)=0 := by
      dsimp only [b']
      rw [((Commute.one_right Mq).sub_right hmu).eq,mul_assoc,hmK _ (I.Y_comm_mem x),mul_zero]
    have hZ : Zq*Pq x=Pq x*Zq := (I.Z_comm_eq x).eq
    exact skandalisRaw_commute (hmP x) (huP x) hX hY (by rw [hZ,sub_self,mul_zero])
  have hPos (x : A) :
      Pq x*(normalizeCutoff Hq (1/3)*normalizeCutoff Hq (1/3))=Pq x ∧
      0 ≤ Pq x*(Yq*normalizeCutoff Hq (1/3)+normalizeCutoff Hq (1/3)*Yq)*star (Pq x) ∧
      0 ≤ Pq x*(Zq*normalizeCutoff Hq (1/3)+normalizeCutoff Hq (1/3)*Zq)*star (Pq x) := by
    have hStarP : star (Pq x)=Pq (star x) := by
      change star ((q) (I.π x))=(q) (I.π (star x))
      rw [← map_star,I.π_star]
    apply skandalisCombination_local hm₀ hmle hu₀ hule hmu hXS hYS hZS
      hmX.symm huX.symm hmY.symm huY.symm hmZ.symm huZ.symm (hmP x).symm (huP x).symm (hPComm x)
    · rw [hStarP,mul_assoc]
      exact huK _ (I.X_square_mem (star x))
    · rw [hStarP,mul_assoc]
      exact hmK _ (I.Y_square_mem (star x))
    · rw [hStarP]
      exact I.Z_square_eq (star x)
    · exact I.XY_weighted_positive hc hv Mq hm₀ hmX hmY hmP hmK x
    · exact I.Z_X_positive hc hf x
    · exact hNeg x
    · exact hAnti
  have hHodd : Gq*Hq=-(Hq*Gq) := by
    have hX : Gq*Xq=-(Xq*Gq) := by
      simpa only [map_mul,map_neg] using congrArg (q) I.X_odd
    have hY : Gq*Yq=-(Yq*Gq) := by
      simpa only [map_mul,map_neg] using congrArg (q) I.Y_odd
    have hZ : Gq*Zq=-(Zq*Gq) := by
      simpa only [map_mul,map_neg] using congrArg (q) I.Z_odd
    exact skandalisRaw_odd hmΓ huΓ hX hY hZ
  have hHE : Commute Eq Hq := by
    have hX : Xq*Eq=Eq*Xq := (I.e₀_X_commute.map (q)).symm.eq
    have hY : Yq*Eq=Eq*Yq := (I.e₀_Y_commute.map (q)).symm.eq
    have hZ : Zq*Eq=Eq*Zq := (I.e₀_Z_commute.map (q)).symm.eq
    exact skandalisRaw_commute hmE huE (by rw [hX,sub_self,mul_zero])
      (by rw [hY,sub_self,mul_zero]) (by rw [hZ,sub_self,mul_zero])
  have hH_T (x : v.E.hilbert.V) : Hq*(q) (I.T₁ x)=Zq*(q) (I.T₁ x) := by
    have h₁ : Xq*(q) (I.T₁ x) ∈ I.K₁.submodule := (I.X_normalizer hc).1.1 _ (I.q_T₁_mem x)
    have h₂ : Yq*(q) (I.T₁ x) ∈ I.K₁.submodule := (I.Y_normalizer hv hd).1.1 _ (I.q_T₁_mem x)
    have h₃ : Zq*(q) (I.T₁ x) ∈ I.K₁.submodule := (I.Z_normalizer hf hw hb).1.1 _ (I.q_T₁_mem x)
    exact skandalisRaw_col hmu (hmK _ h₁) (hmK _ h₂) (hmK _ h₃)
  have hH₂_T (x : v.E.hilbert.V) : (Hq*Hq)*(q) (I.T₁ x)=(q) (I.T₁ x) := by
    let y := v.grading.val x
    calc
      _ = Hq*(Hq*(q) (I.T₁ x)) := mul_assoc _ _ _
      _ = Hq*(Zq*(q) (I.T₁ x)) := by rw [hH_T]
      _ = Hq*((q) (I.T₁ y)*Zq) := by rw [I.Z_T₁_quotient]
      _ = (Hq*(q) (I.T₁ y))*Zq := (mul_assoc _ _ _).symm
      _ = (Zq*(q) (I.T₁ y))*Zq := by rw [hH_T]
      _ = Zq*((q) (I.T₁ y)*Zq) := mul_assoc _ _ _
      _ = Zq*(Zq*(q) (I.T₁ x)) := by rw [← I.Z_T₁_quotient x]
      _ = _ := by rw [← mul_assoc]; exact I.Z_sq_T₁ hf hw hb x
  let Sq := normalizeCutoff Hq (1/3)
  have hSqT (x : v.E.hilbert.V) : Sq*(q) (I.T₁ x)=Zq*(q) (I.T₁ x) :=
    (normalizeCutoff_eq_on_column Hq _ hHsa (by norm_num) (by norm_num) (hH₂_T x)).trans (hH_T x)
  let F := I.skandalisCandidate m u
  obtain ⟨hFSa,hFOdd,hFq,hFcomm,hFsquare,hFstar⟩ :=
    I.candidate_core m u hHsa hHE hHodd hPComm (fun x => (hPos x).1)
  have hFequiv := I.candidate_equivariance m u F hEq hmK huK hmu hHsa hPComm hFq
  have hFC : Continuous (fun g : G => f.E.translate g F) :=
    I.candidate_orbit m u hXNC hYNC hZNC hmC huC
  have hConn := I.candidate_connection F Sq hFq hSqT
  have hPosV := I.candidate_positiveV F Sq hFq (fun x => (hPos x).2.1)
  have hPosF := I.candidate_positiveF F Sq hFq (fun x => (hPos x).2.2)
  let F' : f.toKasparovCycle.Operator :=
    ⟨F,⟨hFOdd,hFcomm,hFsquare,hFstar,hFequiv⟩⟩
  have hF' (a : A) : Continuous fun g : G => (f.E.translateMap g F'.val.val-F'.val.val)*f.representation a :=
    ((continuous_subtype_val.comp hFC).sub continuous_const).mul continuous_const
  refine ⟨F',hF',hFSa,hPosF,I.hI,I.hD,I.hR,I.hΓ,I.hG,hConn, I.ampV v.operator,?_,hPosV⟩
  exact ampHom_apply I.hI I.hD v.operator

end SkandalisLinkingInput

end Bost.KK.Associativity
