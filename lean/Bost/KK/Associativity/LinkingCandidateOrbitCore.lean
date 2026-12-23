module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingIdealMembership
public import Bost.KK.Associativity.LinkingRepresentation
public import Bost.KK.Associativity.LinkingContinuity
public import Bost.KK.Associativity.LinkingOperatorLift
public import Bost.KK.Associativity.NormalizationCompatibility
public import Bost.KK.Associativity.SkandalisFormula

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

private theorem continuous_weighted_orbit {R G : Type*} [NormedRing R] [StarRing R]
    [NormedAlgebra ℝ R] [TopologicalSpace G] (σ : G → R →⋆ₐ[ℝ] R) (m u X Y Z : R)
    (hm : Continuous fun g => σ g m) (hu : Continuous fun g => σ g u)
    (hX : Continuous fun g => σ g X) (hY : Continuous fun g => σ g Y)
    (hZ : Continuous fun g => σ g Z) :
    Continuous fun g => σ g ((m*u)*X+(m*(1-u))*Y+(1-m)*Z) := by
  have hone : Continuous fun _ : G => (1 : R) := continuous_const
  have h : Continuous fun g => (σ g m*σ g u)*σ g X+(σ g m*(1-σ g u))*σ g Y+(1-σ g m)*σ g Z :=
    (((hm.mul hu).mul hX).add ((hm.mul (hone.sub hu)).mul hY)).add ((hone.sub hm).mul hZ)
  exact h.congr (fun g => by simp only [map_add,map_mul,map_sub,map_one])

private theorem continuous_symmetrized_orbit {R G : Type*} [NormedRing R] [StarRing R]
    [NormedAlgebra ℝ R] [ContinuousStar R] [TopologicalSpace G] (σ : G → R →⋆ₐ[ℝ] R)
    (x : R) (hx : Continuous fun g => σ g x) :
    Continuous fun g => σ g ((1/2 : ℝ) • (x+star x)) := by
  have h : Continuous fun g => (1/2 : ℝ) • (σ g x+star (σ g x)) := (hx.add hx.star).const_smul _
  exact h.congr (fun g => by rw [map_smul,map_add,map_star])

private theorem continuous_odd_orbit {R G : Type*} [NormedRing R] [StarRing R]
    [NormedAlgebra ℝ R] [TopologicalSpace G] (σ : G → R →⋆ₐ[ℝ] R)
    (x Γ : R) (hx : Continuous fun g => σ g x) (hΓ : ∀ g, σ g Γ=Γ) :
    Continuous fun g => σ g ((1/2 : ℝ) • (x-Γ*x*Γ)) := by
  have hΓC : Continuous fun _ : G => Γ := continuous_const
  have h : Continuous fun g => (1/2 : ℝ) • (σ g x-Γ*σ g x*Γ) :=
    ((hx.sub ((hΓC.mul hx).mul hΓC)).const_smul _)
  exact h.congr (fun g => by rw [map_smul,map_sub,map_mul,map_mul,hΓ])

private theorem weightedCutoff_covariance {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (τ : R →⋆ₐ[ℂ] R) (m u X Y Z e p : R)
    (hτm : τ m=m) (hτu : τ u=u) (hτe : τ e=e) (hmu : Commute m u)
    (hx : u*((τ X-X)*p)=0) (hy : m*((τ Y-Y)*p)=0) (hz : (τ Z-Z)*p=0)
    (hSA : IsSelfAdjoint (skandalisRaw m u X Y Z))
    (hComm : Commute p (skandalisRaw m u X Y Z))
    (hCommτ : Commute p (τ (skandalisRaw m u X Y Z))) :
    (τ (e*normalizeCutoff (skandalisRaw m u X Y Z) (1/3))-
      e*normalizeCutoff (skandalisRaw m u X Y Z) (1/3))*p=0 := by
  let h := skandalisRaw m u X Y Z
  let S := normalizeCutoff h (1/3)
  have hτH : τ h=skandalisRaw m u (τ X) (τ Y) (τ Z) := by
    simp only [h,skandalisRaw,map_add,map_mul,map_sub,map_one,hτm,hτu]
  have hδ : (τ h-h)*p=0 := by
    rw [hτH]
    exact skandalisRaw_local_delta hmu hx hy hz
  have hδ' : p*(τ h)=p*h := by
    rw [hCommτ.eq,hComm.eq]
    exact sub_eq_zero.mp (by rwa [← sub_mul])
  have hMap : τ S=normalizeCutoff (τ h) (1/3) := map_normalizeCutoff τ h hSA _ (by norm_num)
  have hFτ : p*(τ S)=p*S := by
    rw [hMap]
    exact normalizeCutoff_local_eq (hSA.map τ) hSA _ (by norm_num) hCommτ hComm hδ'
  have hc : Commute p S := normalizeCutoff_commute h hSA _ (by norm_num) hComm
  have hcτ : Commute p (τ S) := by
    rw [hMap]
    exact normalizeCutoff_commute _ (hSA.map τ) _ (by norm_num) hCommτ
  have hFτ' : (τ S)*p=S*p := by rw [← hcτ.eq,← hc.eq,hFτ]
  change (τ (e*S)-e*S)*p=0
  rw [map_mul,hτe,sub_mul,mul_assoc,mul_assoc,hFτ',sub_self]

private theorem weightedCutoff_defect_zero {R U F : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [Ring U] [FunLike F U R] [RingHomClass F U R] (q : F) (τ : R →⋆ₐ[ℂ] R) (T : U → U)
    (K₀ K₁ : Submodule ℂ R) (m u X Y Z e p p' s t : U) (hTq : ∀ x, q (T x)=τ (q x))
    (hm : q (T m-m)=0) (hu : q (T u-u)=0) (he : T e=e) (hp : T p'=p) (hs : T s=t)
    (hmK : ∀ x ∈ K₁, q m*x=0) (huK : ∀ x ∈ K₀, q u*x=0) (hmu : Commute (q m) (q u))
    (hx : (q (T X)-q X)*q p ∈ K₀) (hy : (q (T Y)-q Y)*q p ∈ K₁) (hz : (q (T Z)-q Z)*q p=0)
    (hSA : IsSelfAdjoint (skandalisRaw (q m) (q u) (q X) (q Y) (q Z)))
    (hComm : Commute (q p) (skandalisRaw (q m) (q u) (q X) (q Y) (q Z)))
    (hComm' : Commute (q p') (skandalisRaw (q m) (q u) (q X) (q Y) (q Z)))
    (hFq : q s=q e*normalizeCutoff (skandalisRaw (q m) (q u) (q X) (q Y) (q Z)) (1/3)) :
    q ((t-s)*p)=0 := by
  have hτm : τ (q m)=q m := by
    rw [← hTq]; exact sub_eq_zero.mp (by rw [← map_sub]; exact hm)
  have hτu : τ (q u)=q u := by
    rw [← hTq]; exact sub_eq_zero.mp (by rw [← map_sub]; exact hu)
  have hτe : τ (q e)=q e := by rw [← hTq,he]
  have hτp : τ (q p')=q p := by rw [← hTq,hp]
  have hτComm : Commute (q p) (τ (skandalisRaw (q m) (q u) (q X) (q Y) (q Z))) := by
    rw [← hτp]; exact hComm'.map τ
  rw [hTq] at hx hy hz
  rw [map_mul,map_sub,← hs,hTq,hFq]
  exact weightedCutoff_covariance τ (q m) (q u) (q X) (q Y) (q Z) (q e) (q p) hτm hτu hτe hmu
    (huK _ hx) (hmK _ hy) hz hSA hComm hτComm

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

local instance candidateOrbitHRealStar : StarModule ℝ (H).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance candidateOrbitMRealStar : StarModule ℝ (MF).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem candidate_orbit (m u : (H).adjointable)
    (hXNC : Continuous fun g : G => I.E.translate g I.X)
    (hYNC : Continuous fun g : G => I.E.translate g I.Y)
    (hZNC : Continuous fun g : G => I.E.translate g I.Z)
    (hmC : Continuous fun g : G => I.E.translate g m)
    (huC : Continuous fun g : G => I.E.translate g u) :
    let Hraw := (m*u)*I.X+(m*(1-u))*I.Y+(1-m)*I.Z
    let H₀ := (1/2 : ℝ) • (Hraw+star Hraw)
    let S := realNormalizeCutoff (H) H₀ (1/3)
    let F₀ := compress3 MF N P S
    let F := (1/2 : ℝ) • (F₀-f.grading*F₀*f.grading)
    Continuous fun g : G => f.E.translate g F := by
  let Hraw := (m*u)*I.X+(m*(1-u))*I.Y+(1-m)*I.Z
  let H₀ := (1/2 : ℝ) • (Hraw+star Hraw)
  let S := realNormalizeCutoff (H) H₀ (1/3)
  let F₀ := compress3 MF N P S
  let F := (1/2 : ℝ) • (F₀-f.grading*F₀*f.grading)
  have hH₀Sa : IsSelfAdjoint H₀ := by
    change star ((1/2 : ℝ) • (Hraw+star Hraw))=_
    rw [star_smul,star_trivial,star_add,star_star,add_comm]
  change Continuous fun g : G => f.E.translate g F
  have hHrawC : Continuous fun g : G => I.E.translate g Hraw :=
    continuous_weighted_orbit I.E.realConjugation m u I.X I.Y I.Z hmC huC hXNC hYNC hZNC
  have hH₀C : Continuous fun g : G => I.E.translate g H₀ :=
    continuous_symmetrized_orbit I.E.realConjugation Hraw hHrawC
  have hSC : Continuous fun g : G => I.E.translate g S := by
    apply (continuous_realNormalizeCutoff (H) (fun g => I.E.translate g H₀) hH₀C
      (fun g => hH₀Sa.map (I.E.realConjugation g)) (1/3) (by norm_num)).congr
    intro g
    exact (I.realNormalizeCutoff_translate H₀ hH₀Sa g _ (by norm_num)).symm
  have hF₀C : Continuous fun g : G => f.E.translate g F₀ :=
    ((compress3_continuous MF N P).comp hSC).congr (fun g => (I.compress3_translate S g).symm)
  exact continuous_odd_orbit f.E.realConjugation F₀ f.grading hF₀C (fun g => f.grading_equivariant g)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem candidate_equivariance_of_defects (m u : (H).adjointable) (F : (MF).adjointable)
    (hEq : ∀ g, (I.E.translate g m-m).val ∈ (H).compactOperators ∧
      (I.E.translate g u-u).val ∈ (H).compactOperators)
    (hmK : ∀ x ∈ I.K₁.submodule, (q) m*x=0)
    (huK : ∀ x ∈ I.K₀.submodule, (q) u*x=0)
    (hmu : Commute ((q) m) ((q) u))
    (hHsa₀ : IsSelfAdjoint (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)))
    (hPComm₀ : ∀ x, Commute ((q) (I.π x)) (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)))
    (hFq₀ : (q) (diag F 0 0)=(q) I.e₀*normalizeCutoff (skandalisRaw ((q) m) ((q) u) ((q) I.X) ((q) I.Y) ((q) I.Z)) (1/3))
    (hXdef : ∀ (g : G) (x : A), ((q) (I.E.translate g I.X)-(q) I.X)*(q) (I.π x) ∈ I.K₀.submodule)
    (hYdef : ∀ (g : G) (x : A), ((q) (I.E.translate g I.Y)-(q) I.Y)*(q) (I.π x) ∈ I.K₁.submodule)
    (hZdef : ∀ (g : G) (x : A), ((q) (I.E.translate g I.Z)-(q) I.Z)*(q) (I.π x)=0)
    (g : G) (x : A) : ((f.E.translateMap g F.val-F.val)*f.representation x) ∈ (MF).compactOperators := by
  apply I.compact_first_of_q_zero ((f.E.translate g F-F)*repAdj f.toKasparovCycle x)
  have he : diag ((f.E.translate g F-F)*repAdj f.toKasparovCycle x) 0 0=
      (diag (f.E.translate g F) 0 0-diag F 0 0)*I.π x := by
    unfold π
    simp only [diag3_mul,diag3_sub,zero_mul,sub_self]
  have htr : I.E.translate g (diag F 0 0)=diag (f.E.translate g F) 0 0 := by
    rw [I.translate_diag,show w.E.translate g 0=0 from Subtype.ext (map_zero _),
      show b.E.translate g 0=0 from Subtype.ext (map_zero _)]
  have hE : I.E.translate g I.e₀=I.e₀ := by
    unfold e₀
    rw [I.translate_diag,f.E.translate_one_generic,
      show w.E.translate g 0=0 from Subtype.ext (map_zero _),show b.E.translate g 0=0 from Subtype.ext (map_zero _)]
  have hP : I.E.translate g (I.π (α g⁻¹ x))=I.π x := by
    rw [I.π_translate,← α.mul_apply,mul_inv_cancel,α.one_apply]
  rw [he]
  exact weightedCutoff_defect_zero (q) (calkinConjugation (complexEquivariant I.E) g) (I.E.translate g)
    I.K₀.submodule I.K₁.submodule m u I.X I.Y I.Z I.e₀ (I.π x) (I.π (α g⁻¹ x)) (diag F 0 0)
    (diag (f.E.translate g F) 0 0) (I.q_translate g) ((realCalkin_eq_zero I.E _).mpr (hEq g).1)
    ((realCalkin_eq_zero I.E _).mpr (hEq g).2) hE hP htr hmK huK hmu (hXdef g x) (hYdef g x) (hZdef g x)
    hHsa₀ (hPComm₀ x) (hPComm₀ (α g⁻¹ x)) hFq₀

end SkandalisLinkingInput

end Bost.KK.Associativity
