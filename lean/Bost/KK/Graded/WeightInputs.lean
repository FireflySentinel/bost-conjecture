module

public import Bost.KK.Graded.ConnectionTransport
public import Bost.KK.Graded.ConnectionNormalizer
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public noncomputable section

namespace Bost.KK.Graded

open Bost.Analytic

variable {G A C D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
    {γ : IsometricAction ℂ G C} (E : EquivariantHilbertModule γ)
    (φ : D →⋆ₐ[ℝ] E.hilbert.adjointable) (Γ : D →⋆ₐ[ℝ] D)
    (Q : E.hilbert.adjointable)

local notation "T" => E.hilbert
local notation "L" => E.hilbert.adjointable
local notation "J" => E.hilbert.compactClosedStarIdeal
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "τ" => E.conjugationStarAlgHom
local notation "ψ" => familyConnectionMap E φ

local instance weightInputsLReal : NormedAlgebra ℝ L := NormedAlgebra.restrictScalars ℝ ℂ _
local instance weightInputsLOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance weightInputsLStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _
local instance weightInputsRReal : NormedAlgebra ℝ (J).Quotient := NormedAlgebra.restrictScalars ℝ ℂ _
local instance weightInputsRTower : IsScalarTower ℝ ℂ (J).Quotient :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

omit [TopologicalSpace G] [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem mem_familyCalkinIdeal_of_generalDefects {I : Type*} (H : I → L) (S : D)
    (hSq : ∀ g i U, (((τ) g (H i)*(τ) g (H i)-1)*φ (U*S)).val ∈ (T).compactOperators)
    (hDiff : ∀ g h i j U, (((τ) g (H i)-(τ) h (H j))*φ (U*S)).val ∈ (T).compactOperators)
    (hComm : ∀ g i o V U, Γ V=gradedSign o V →
      (gradedConnectionCommutator o ((τ) g (H i)) (φ V)*φ (U*S)).val ∈ (T).compactOperators) :
    (q) (φ S) ∈ (familyCalkinIdeal E φ Γ H).submodule := by
  let f := (q).restrictScalars ℝ
  let Q₀ (p : G × I) := (τ) p.1 (H p.2)
  change f (φ S) ∈ connectionAnnihilator (f.comp φ) Γ (fun p => f (Q₀ p))
  apply mapped_connection_annihilator f φ Γ Q₀ S
  · intro p U
    exact (J).quotientStarHom_eq_zero.mpr (((T).mem_compactIdeal _).mpr (hSq p.1 p.2 U))
  · intro p r U
    exact (J).quotientStarHom_eq_zero.mpr (((T).mem_compactIdeal _).mpr (hDiff p.1 r.1 p.2 r.2 U))
  · intro p o V U hV
    exact (J).quotientStarHom_eq_zero.mpr (((T).mem_compactIdeal _).mpr (hComm p.1 p.2 o V U hV))

variable (F : D) (ρ : A → D)

def productDefects : Set L :=
  ({Q*Q-1,φ F*Q+Q*φ F} : Set L) ∪ Set.range (fun g : G => (τ) g Q-Q) ∪
    Set.range (fun a : A => Q*φ (ρ a)-φ (ρ a)*Q)

section Algebra

variable {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] [StarRing R₁] [StarRing R₂]
     [Algebra ℂ R₁] [Algebra ℂ R₂] (p : R₁ →⋆ₐ[ℂ] R₂)

private theorem starDefect_sq {U : R₁} (hU : star U=U) (x : R₂)
    (h : (p U*p U-1)*x=0) : p (star (U*U-1))*x=0 := by
  rw [star_sub,star_mul,hU,star_one,map_sub,map_mul,map_one]
  exact h

private theorem starDefect_sub {U V : R₁} (hU : star U=U) (hV : star V=V) (x : R₂)
    (h : (p U-p V)*x=0) : p (star (U-V))*x=0 := by
  rw [star_sub,hU,hV,map_sub]
  exact h

private theorem starDefect_mixed {U V : R₁} (hU : star U=U) (hV : star V=V) (x : R₂)
    (h : (p U*p V+p V*p U)*x=0) : p (star (V*U+U*V))*x=0 := by
  rw [star_add,star_mul,star_mul,hU,hV,map_add,map_mul,map_mul]
  exact h

private theorem starDefect_commutator {U V W : R₁} (hU : star U=U) (hV : star V=W)
    (x : R₂) (h : (p U*p W-p W*p U)*x=0) : p (star (U*V-V*U))*x=0 := by
  rw [star_sub,star_mul,star_mul,hU,hV,map_sub,map_mul,map_mul,← neg_sub,neg_mul,h,neg_zero]

omit [StarRing R₂] [Algebra ℂ R₂] in
private theorem oddDefect_transport {Q Q' F F' x : R₂} (hQ : Q=Q') (hF : F=F')
    (h : gradedConnectionCommutator true Q F*x=0) : (Q'*F'+F'*Q')*x=0 := by
  subst Q' F'
  change (Q*F- -(F*Q))*x=0 at h
  rwa [sub_neg_eq_add] at h

omit [StarRing R₂] [Algebra ℂ R₂] in
private theorem evenDefect_transport {Q Q' F F' x : R₂} (hQ : Q=Q') (hF : F=F')
    (h : gradedConnectionCommutator false Q F*x=0) : (Q'*F'-F'*Q')*x=0 := by
  subst Q' F'
  exact h

end Algebra

omit [TopologicalSpace G] [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem productDefect_annihilator_family {I : Type*} (H : I → L) (i : I)
    (hQ : star (H i)=H i) (hF : star F=F)
    (hFodd : Γ F=-F) (hρ : ∀ a, Γ (ρ a)=ρ a)
    (hρstar : ∀ a, ∃ b, star (ρ a)=ρ b)
    (z : L) (hz : z ∈ productDefects E φ (H i) F ρ)
    (x : (J).Quotient) (hx : x∈(familyCalkinIdeal E φ Γ H).submodule) : (q) (star z)*x=0 := by
  have h := connectionAnn_defects (ψ) Γ (familyConnection E H) x hx
  have hAt (g : G) : familyConnection E H (g, i)=(q) ((τ) g (H i)) := rfl
  have hOne : familyConnection E H (1, i)=(q) (H i) :=
    congrArg (q) (E.adjointableTranslate_one (H i))
  have hψ (V : D) : (ψ) V=(q) (φ V) := rfl
  rcases hz with (hz|hz)|hz
  · rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact starDefect_sq (q) hQ x (by simpa only [hOne] using h.1 (1,i))
    · obtain rfl := Set.mem_singleton_iff.mp hz
      apply starDefect_mixed (q) hQ ((map_star φ F).symm.trans (congrArg φ hF)) x
      exact oddDefect_transport hOne (hψ F) (h.2.2 (1,i) true F hFodd)
  · obtain ⟨g,rfl⟩ := hz
    apply starDefect_sub (q) ((map_star ((τ) g) (H i)).symm.trans (congrArg ((τ) g) hQ)) hQ x
    simpa only [hOne,hAt] using h.2.1 (g,i) (1,i)
  · obtain ⟨a,rfl⟩ := hz
    obtain ⟨b,hb⟩ := hρstar a
    apply starDefect_commutator (q) hQ ((map_star φ (ρ a)).symm.trans (congrArg φ hb)) x
    exact evenDefect_transport hOne (hψ (ρ b)) (h.2.2 (1,i) false (ρ b) (hρ b))


end Bost.KK.Graded
