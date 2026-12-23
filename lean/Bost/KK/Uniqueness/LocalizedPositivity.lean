module

public import Bost.KK.Uniqueness.LocalQuotient
public import Bost.KK.RealCStar.LocalizedPositive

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

local instance localizedPositivityRealNormedAlgebra : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance localizedPositivityRealStarModule : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]


omit [CStarRing A] in
theorem symm_positive_of_inner (T : D) (h : ∀ x : (HM).V, IsPos ((HM).inner x (T.val x))) :
    IsPos ((1/2 : ℝ) • (T+star T)) := by
  let S : D := (1/2 : ℝ) • (T+star T)
  have hs : IsSelfAdjoint S := by rw [IsSelfAdjoint,show S = (1/2 : ℝ) • (T+star T) from rfl,
    star_smul,star_trivial,star_add,star_star,add_comm]
  apply (adjointable_isPos_iff_inner HM S hs).2
  intro x
  have hk := h x
  have hk' : star ((HM).inner x (T.val x)) = (HM).inner x (T.val x) := by
    obtain ⟨u,hu⟩ := hk
    rw [hu,star_mul,star_star]
  have hstar := (HM).isAdjoint_star T x x
  rw [← (HM).inner_star] at hstar
  have he : (HM).inner x (S.val x) = (HM).inner x (T.val x) := by
    change (HM).inner x (((1/2 : ℝ) : 𝕜) • (T.val x+(star T).val x)) = _
    rw [(HM).inner_smul,(HM).inner_add,← hstar,hk', ← two_smul 𝕜,smul_smul]
    have hscalar : ((1/2 : ℝ) : 𝕜)*2=1 := calc
      _ = ((1/2*2 : ℝ) : 𝕜) := by rw [RCLike.ofReal_mul,RCLike.ofReal_ofNat]
      _ = 1 := by norm_num
    rw [hscalar,one_smul]
  rwa [he]

variable [hL : Nontrivial ↥(pseudolocal c)] [hD : Nontrivial ↥(c.E.hilbert.adjointable)]
include hL hD

local notation "q₀" => calkinMap c
local notation "q" => localCalkinMap c
local notation "J" => locallyCompactIdeal c

omit [CStarRing A] in
omit hL in
private theorem calkin_pos_star_mul (T : Calkin c) : Pos (star T*T) :=
  pos_of_isUnit (IsSelfAdjoint.star_mul_self T) (fun r hr => (compactIdealReal HM).quotientUnitPositive T r hr)

omit [CStarRing A] in
omit hD in
private theorem local_pos_star_mul (T : LocalCalkin c) : Pos (star T*T) :=
  pos_of_isUnit (IsSelfAdjoint.star_mul_self T) (fun r hr => (J).quotientUnitPositive T r hr)

omit hL [CStarRing A] in
private theorem calkin_localized (H : L) (hH : IsSelfAdjoint H) (a : A)
    (ha : ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := HM)
      ((π (star a)).val*H.val.val*(π a).val+k)) :
    Pos (star (q₀ (π a))*q₀ H.val*q₀ (π a)) := by
  obtain ⟨k,hk,hp⟩ := ha
  let kA : D := ⟨k,(HM).compactOperators_le_adjointable hk⟩
  let W : D := star (π a)*H.val*π a+kA
  have hW : ∀ x : (HM).V, IsPos ((HM).inner x (W.val x)) := by
    intro x
    have hh : W.val = (π (star a)).val*H.val.val*(π a).val+k := by
      dsimp only [W]
      rw [repAdj_star]
      rfl
    rw [hh]; exact hp x
  have hSym := symm_positive_of_inner c W hW
  have hku : q₀ kA=0 := (RealCStar.ClosedStarIdeal.quotientStarHom_eq_zero (compactIdealReal HM)).2
    ((mem_compactIdealReal c _).2 hk)
  exact RealCStar.pos_of_symm_image (q₀) (calkin_pos_star_mul c) H.val (π a) kA
    (congrArg Subtype.val hH.star_eq) hku hSym

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
private theorem local_zero_of_global (R : L) (hr : ∀ a : A, q₀ R.val*q₀ (π a)=0) : q R=0 := by
  apply (RealCStar.ClosedStarIdeal.quotientStarHom_eq_zero (J)).2
  apply (mem_locallyCompactIdeal c R).2
  intro a
  have hz : q₀ (R.val*π a)=0 := (map_mul (q₀) _ _).trans (hr a)
  have hr' : (R.val*π a).val ∈ K := (mem_compactIdealReal c _).1
    ((RealCStar.ClosedStarIdeal.quotientStarHom_eq_zero (compactIdealReal HM)).1 hz)
  refine ⟨hr',?_⟩
  have he : π a*R.val = R.val*π a - (R.val*π a-π a*R.val) := by abel
  rw [he]
  exact Submodule.sub_mem _ hr' (R.property a)

omit [CStarRing A] in
theorem local_pos_of_localized (H : L) (hH : IsSelfAdjoint H)
    (hpos : ∀ a, ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := HM)
      ((π (star a)).val*H.val.val*(π a).val+k)) : Pos (q H) := by
  let f : L →⋆ₐ[ℝ] Calkin c := (q₀).comp (pseudolocal c).subtype
  have hP : SpecReal L := RealCStar.ClosedStarIdeal.specReal
  have hC [Nontrivial (Calkin c)] : SpecReal (Calkin c) := by
    let : Fact (∀ s : Calkin c, ∀ a : ℝ, 0<a → IsUnit (algebraMap ℝ (Calkin c) a+star s*s)) :=
      ⟨(compactIdealReal HM).quotientUnitPositive⟩
    exact RealCStar.ClosedStarIdeal.specReal
  let q' : L →⋆ₐ[ℝ] LocalCalkin c := q
  have hz (p : L) (hp : ∀ a : A, f p*q₀ (π a)=0) : q' p=0 := by
    apply local_zero_of_global c p
    intro a
    exact hp a
  exact RealCStar.pos_of_localized hP f q' (fun a : A => q₀ (π a)) hC
    (calkin_pos_star_mul c) (local_pos_star_mul c) (fun p a => calkin_commute c p a)
    hz H hH (fun a => calkin_localized c H hH a (hpos a))

end Bost.KK.Uniqueness
