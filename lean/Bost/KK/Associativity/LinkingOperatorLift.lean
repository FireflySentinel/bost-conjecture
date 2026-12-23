module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingData
public import Bost.KK.Associativity.LinkingCompression
public import Bost.KK.Associativity.RealCalkin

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

local instance operatorLiftHRealStar : StarModule ℝ (H).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance operatorLiftMRealStar : StarModule ℝ (MF).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] [SeparableSpace B] [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C]
    [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D]
    [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar]
    [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem diag3_smul_real (r : ℝ) (a : (MF).adjointable) :
    diag (r • a) 0 0 = r • diag a 0 0 := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · rfl
    · change 0=(r:𝕜) • (0 : (N).V); simp
  · change 0=(r:𝕜) • (0 : (P).V); simp

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem realNormalizeCutoff_translate (T : (H).adjointable) (hT : IsSelfAdjoint T) (g : G) (d : ℝ) (hd : 0<d) :
    I.E.translate g (realNormalizeCutoff (H) T d)=realNormalizeCutoff (H) (I.E.translate g T) d := by
  change I.E.translate g (realNormalizeCutoff I.E.hilbert T d)=realNormalizeCutoff I.E.hilbert (I.E.translate g T) d
  unfold realNormalizeCutoff
  rw [← reComplexAdjointable_translate,complexifyAdjointableHom_translate]
  apply congrArg (reComplexAdjointable I.E.hilbert)
  exact map_normalizeCutoff ((complexEquivariant I.E).conjugationStarAlgHom g) _
    (hT.map (complexifyAdjointableHom I.E.hilbert)) d hd

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem compress3_translate (T : (H).adjointable) (g : G) :
    f.E.translate g (compress3 MF N P T)=compress3 MF N P (I.E.translate g T) := by
  apply Subtype.ext
  ext z
  change f.E.act g (T.val (sumMk (sumModule MF N) P (sumMk MF N (f.E.act g⁻¹ z) 0) 0)).1.1 =
    f.E.act g (T.val (sumMk (sumModule MF N) P (sumMk MF N (f.E.act g⁻¹ z) (w.E.act g⁻¹ 0)) (b.E.act g⁻¹ 0))).1.1
  rw [map_zero,map_zero]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem q_translate (g : G) (T : (H).adjointable) :
    (q) (I.E.translate g T)=calkinConjugation (complexEquivariant I.E) g ((q) T) := by
  calc
    (q) (I.E.translate g T) = (J).quotientStarHom (complexifyAdjointableHom (H) (I.E.translate g T)) :=
      realCalkinHom_apply I.E (I.E.translate g T)
    _ = (J).quotientStarHom ((complexEquivariant I.E).translate g (complexifyAdjointableHom (H) T)) :=
      congrArg (J).quotientStarHom (complexifyAdjointableHom_translate I.E g T)
    _ = calkinConjugation (complexEquivariant I.E) g ((J).quotientStarHom (complexifyAdjointableHom (H) T)) :=
      (calkinConjugation_apply (complexEquivariant I.E) g (complexifyAdjointableHom (H) T)).symm
    _ = calkinConjugation (complexEquivariant I.E) g ((q) T) :=
      congrArg (calkinConjugation (complexEquivariant I.E) g) (realCalkinHom_apply I.E T).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem positive_first_lift (T : (MF).adjointable) (hT : 0 ≤ (q) (diag T 0 0)) :
    ∃ k ∈ (MF).compactOperators, KasparovCycle.IsPositiveOperator (M := MF) (T.val+k) := by
  obtain ⟨k,hk,hp⟩ := complexQuotient_positive_lift (H) (diag T 0 0) hT
  let k' := firstCompression MF N (firstCompression (sumModule MF N) P k)
  refine ⟨k',compress3CLM_mem_compact MF N P hk,?_⟩
  have h := compress3CLM_positive MF N P hp
  rw [map_add,map_add] at h
  change KasparovCycle.IsPositiveOperator (M := MF)
    ((compress3 MF N P (diag T 0 0)).val+k') at h
  rwa [compress3_diag] at h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem compact_first_of_q_zero (T : (MF).adjointable) (hT : (q) (diag T 0 0)=0) :
    T.val ∈ (MF).compactOperators := by
  have h := compress3_mem_compact MF N P ((realCalkin_eq_zero I.E _).mp hT)
  rwa [compress3_diag] at h

end SkandalisLinkingInput

end Bost.KK.Associativity
