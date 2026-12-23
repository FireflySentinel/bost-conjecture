module

public import Bost.KK.Associativity.MixedAmplification
public import Bost.KK.Associativity.CarrierCreationAdjoint

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.Analytic.KasparovCycle Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C D : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D] [Fact (IsCStar 𝕜 D)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  {c : KasparovCycle α β} {d : KasparovCycle β γ} {b : KasparovCycle γ δ}
  {v : KasparovCycle α γ} {f : KasparovCycle α δ} {w : KasparovCycle β δ}
  {Tv : c.E.hilbert.V →L[𝕜] d.E.hilbert.V →L[𝕜] v.E.hilbert.V}
  {Tw : d.E.hilbert.V →L[𝕜] b.E.hilbert.V →L[𝕜] w.E.hilbert.V}
  {Tf : c.E.hilbert.V →L[𝕜] w.E.hilbert.V →L[𝕜] f.E.hilbert.V}
  {T : v.E.hilbert.V →L[𝕜] b.E.hilbert.V →L[𝕜] f.E.hilbert.V}
  (hv : ProductWith c d v Tv) (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
  (hT : ∀ x x' η η', f.E.hilbert.inner (T x η) (T x' η') =
    b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η'))
  (hTd : Dense (Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V => T p.1 p.2) : Set f.E.hilbert.V))
  (hT₀ : ∀ e₁ e₂ e₃, T (Tv e₁ e₂) e₃=Tf e₁ (Tw e₂ e₃))

local notation "P" => ampHom hT hTd v.operator
local notation "S" => ampHom (And.left hw) (And.left (And.right hw)) d.operator
local notation "Γ" => c.grading.val


def amplifiedConnectionDefect (x : c.E.hilbert.V) : w.E.hilbert.V →L[𝕜] f.E.hilbert.V :=
  (P).val.comp (Tf x)-(Tf ((Γ) x)).comp (S).val

def amplifiedConnectionDefectAdjoint (x : c.E.hilbert.V) : f.E.hilbert.V →L[𝕜] w.E.hilbert.V :=
  mixedConnectionAdjoint (P) (S) (carrierCreationAdjoint c w f Tf hf x)
    (carrierCreationAdjoint c w f Tf hf ((Γ) x))

omit [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [CStarRing A] [StarModule 𝕜 A] in
theorem amplifiedConnectionDefect_isAdjoint (x : c.E.hilbert.V) (u : w.E.hilbert.V) (z : f.E.hilbert.V) :
    f.E.hilbert.inner (amplifiedConnectionDefect (Tf := Tf) hw hT hTd x u) z=
      w.E.hilbert.inner u (amplifiedConnectionDefectAdjoint hw hf hT hTd x z) :=
  mixedConnection_isAdjoint _ _ _ _ _ _ (carrierCreation_isAdjoint c w f Tf hf x)
    (carrierCreation_isAdjoint c w f Tf hf ((Γ) x)) u z

include hv hT₀ in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem amplifiedConnectionDefect_square_compact (x : c.E.hilbert.V) :
    ∃ K : v.E.hilbert.adjointable, K.val ∈ v.E.hilbert.compactOperators ∧
      mixedSquare (amplifiedConnectionDefect (Tf := Tf) hw hT hTd x) (amplifiedConnectionDefectAdjoint hw hf hT hTd x)
        (amplifiedConnectionDefect_isAdjoint hw hf hT hTd x)=ampHom hT hTd K := by
  let R := v.operator.val.comp (Tv x)-(Tv ((Γ) x)).comp d.operator.val
  let R' := mixedConnectionAdjoint v.operator d.operator (carrierCreationAdjoint c d v Tv hv x)
    (carrierCreationAdjoint c d v Tv hv ((Γ) x))
  have hr := mixedConnection_isAdjoint v.operator d.operator (Tv x) (Tv ((Γ) x)) _ _
    (carrierCreation_isAdjoint c d v Tv hv x) (carrierCreation_isAdjoint c d v Tv hv ((Γ) x))
  have hR : R ∈ d.E.hilbert.mixedCompactOperators v.E.hilbert := by
    have hh := hv.2.2.2.2.2.1 ((Γ) x)
    have hx : (Γ) ((Γ) x)=x := congrArg (fun A : c.E.hilbert.adjointable => A.val x) c.grading_square
    rw [hx] at hh
    change v.operator.val.comp (Tv x)-(Tv ((Γ) x)).comp d.operator.val ∈ _
    rw [← neg_sub]
    exact (d.E.hilbert.mixedCompactOperators v.E.hilbert).neg_mem hh
  refine ⟨mixedSquare R R' hr,mixedSquare_compact R R' hr hR,?_⟩
  apply mixedAmp_square hT hw.1 hTd hw.2.1 R R' hr
  intro y η
  change (P).val (Tf x (Tw y η))-Tf ((Γ) x) ((S).val (Tw y η))=T (R y) η
  rw [← hT₀ x y η,ampHom_apply,ampHom_apply,← hT₀ ((Γ) x) (d.operator.val y) η]
  change T (v.operator.val (Tv x y)) η-T (Tv ((Γ) x) (d.operator.val y)) η=
    T (v.operator.val (Tv x y)-Tv ((Γ) x) (d.operator.val y)) η
  rw [map_sub,sub_apply]

end Bost.KK.Associativity
