module

public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Uniqueness.SelfAdjoint

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Uniqueness Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {G A B C I : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (c : KasparovCycle β γ) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "T" => c.tensorHilbert (M)
local notation "E" => c.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "amp" => c.tensorAmpHom (M)
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)

variable (Q : I → (c.tensorHilbert d.E.hilbert).adjointable)

def tensorConnectionDefectSet : Set D :=
  (⋃ i, ({Q i*Q i-1,P*Q i+Q i*P} : Set D) ∪ Set.range (fun g : G => (E).translate g (Q i)-Q i) ∪
    Set.range (fun a : A => Q i*(π) a-(π) a*Q i)) ∪ Set.range (fun p : I × I => Q p.1-Q p.2)

end Bost.Analytic.KasparovCycle
