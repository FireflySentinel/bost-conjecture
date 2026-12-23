module

public import Bost.KK.Graded.ConnectionAnnihilator
public import Bost.Analytic.KasparovAnnihilatorIdeal
public import Bost.Analytic.ClosedStarIdealQuotientMap
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Bost.LocallyCompact.InvariantStarSubalgebraAction

@[expose] public noncomputable section

namespace Bost.KK.Graded

open Bost.Analytic

variable {G C D I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  {γ : IsometricAction ℂ G C} (E : EquivariantHilbertModule γ)

local notation "T" => E.hilbert
local notation "L" => HilbertModule.adjointable (T)
local notation "N" => EquivariantHilbertModule.NormContinuousEndomorphismAlgebra E
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "τ" => E.conjugationStarAlgHom
local notation "η" => E.normContinuousEndomorphismAction
local notation "ι" => E.normContinuousEndomorphismsInclusion

local instance gradedNormalizerLReal : NormedAlgebra ℝ L := NormedAlgebra.restrictScalars ℝ ℂ _
abbrev familyCalkinRealAlgebra (E : EquivariantHilbertModule γ) :
    NormedAlgebra ℝ E.hilbert.compactClosedStarIdeal.Quotient := NormedAlgebra.restrictScalars ℝ ℂ _

local instance gradedNormalizerJReal : NormedAlgebra ℝ (J).Quotient := familyCalkinRealAlgebra E

local instance gradedNormalizerLTower : IsScalarTower ℝ ℂ L := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance gradedNormalizerJTower : IsScalarTower ℝ ℂ (J).Quotient := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance gradedNormalizerLOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance gradedNormalizerLStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _


def realHomComp {X Y Z : Type*} [Ring X] [Ring Y] [Ring Z]
    [StarRing X] [StarRing Y] [StarRing Z]
    [Algebra ℝ X] [Algebra ℝ Y] [Algebra ℝ Z]
    [Algebra ℂ Y] [Algebra ℂ Z] [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ Z]
    (f : Y →⋆ₐ[ℂ] Z) (g : X →⋆ₐ[ℝ] Y) : X →⋆ₐ[ℝ] Z :=
  (f.restrictScalars ℝ).comp g

def familyConnectionMap (φ : D →⋆ₐ[ℝ] L) : D →⋆ₐ[ℝ] (J).Quotient :=
  realHomComp (q) φ

def familyConnection (Q : I → L) (z : G × I) : (J).Quotient := (q) ((τ) z.1 (Q z.2))

variable (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L)


def familyCalkinIdeal (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) : ClosedRightIdeal (J).Quotient := by
  exact connectionClosedRightIdeal (familyConnectionMap E φ) Γ (familyConnection E Q)

omit [TopologicalSpace G] in
omit [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem mem_familyCalkinIdeal (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (x : (J).Quotient) :
    x ∈ (familyCalkinIdeal E φ Γ Q).submodule ↔
      (∀ p : G × I, ∀ U : D, (familyConnection E Q p*familyConnection E Q p-1)*(familyConnectionMap E φ U*x)=0) ∧
      (∀ p r : G × I, ∀ U : D, (familyConnection E Q p-familyConnection E Q r)*(familyConnectionMap E φ U*x)=0) ∧
      (∀ p : G × I, ∀ o : Bool, ∀ S U : D, Γ S=gradedSign o S →
        gradedConnectionCommutator o (familyConnection E Q p) (familyConnectionMap E φ S)*(familyConnectionMap E φ U*x)=0) :=
  mem_connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q) x


def familyRightIdeal (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) : ClosedRightIdeal N := by
  exact (familyCalkinIdeal E φ Γ Q).comap ((q).comp (ι))


def familyCalkinTranslate (g : G) : (J).Quotient →⋆ₐ[ℂ] (J).Quotient :=
  (J).mapQuotient (J) ((τ) g) (fun _ hx => ((T).mem_compactIdeal _).mpr
    (E.translate_mem_compact g (((T).mem_compactIdeal _).mp hx)))

structure FamilyActionData (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) where
  sigma : G → D →⋆ₐ[ℝ] D
  inv (g : G) (d : D) : sigma g (sigma g⁻¹ d)=d
  grade (g : G) (x : D) : sigma g (Γ x)=Γ (sigma g x)
  equiv (g : G) (d : D) : (τ) g (φ d)=φ (sigma g d)

omit [PartialOrder C] [StarOrderedRing C] in
theorem familyRightIdeal_invariant (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (h : FamilyActionData E φ Γ) (g : G) (x : N) (hx : x ∈ (familyRightIdeal E φ Γ Q).submodule) :
    (η) g x ∈ (familyRightIdeal E φ Γ Q).submodule := by
  let τ' := familyCalkinTranslate E g
  change (q) ((τ) g ((ι) x)) ∈ connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q)
  change (q) ((ι) x) ∈ connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q) at hx
  have hφ' (d : D) : τ' ((familyConnectionMap E φ) d)=(familyConnectionMap E φ) (h.sigma g d) := congrArg (q) (h.equiv g d)
  have hQ (z : G × I) : τ' ((familyConnection E Q) (g⁻¹*z.1,z.2))=(familyConnection E Q) z := by
    change (q) (E.translate g (E.translate (g⁻¹*z.1) (Q z.2)))=(q) (E.translate z.1 (Q z.2))
    rw [← E.adjointableTranslate_assoc,mul_inv_cancel_left]
  exact map_connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q) (h.sigma g) (h.sigma g⁻¹) τ' (fun z => (g⁻¹*z.1,z.2))
    (h.inv g) (h.grade g⁻¹) hφ' hQ hx

omit [PartialOrder C] [StarOrderedRing C] in
theorem familyNormalizer_invariant (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (h : FamilyActionData E φ Γ) (g : G) (x : N) (hx : x ∈ (familyRightIdeal E φ Γ Q).normalizer) :
    (η) g x ∈ (familyRightIdeal E φ Γ Q).normalizer := by
  have hp (u : N) (hu : (familyRightIdeal E φ Γ Q).Normalizes u) : (familyRightIdeal E φ Γ Q).Normalizes ((η) g u) := by
    intro y hy
    have hy' := familyRightIdeal_invariant E φ Γ Q h g⁻¹ y hy
    have hh := familyRightIdeal_invariant E φ Γ Q h g _ (hu _ hy')
    rw [map_mul,← (η).mul_apply,mul_inv_cancel,(η).one_apply] at hh
    exact hh
  exact ⟨hp x hx.1,by rw [← IsometricAction.PreservesStar.map_star (α := (η))]; exact hp _ hx.2⟩

def familyNormalizerAction (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (h : FamilyActionData E φ Γ) : IsometricAction ℂ G (familyRightIdeal E φ Γ Q).normalizer := by
  exact (η).onStarSubalgebra _ (familyNormalizer_invariant E φ Γ Q h)


instance (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (h : FamilyActionData E φ Γ) : (familyNormalizerAction E φ Γ Q h).PreservesStar := by unfold familyNormalizerAction; infer_instance
instance (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (h : FamilyActionData E φ Γ) : (familyNormalizerAction E φ Γ Q h).StronglyContinuous := by unfold familyNormalizerAction; infer_instance

omit [PartialOrder C] [StarOrderedRing C] in
theorem familyNormalizerIdeal_invariant (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (h : FamilyActionData E φ Γ) (g : G) (x : (familyRightIdeal E φ Γ Q).normalizer) (hx : x ∈ (familyRightIdeal E φ Γ Q).normalizerIdeal.ideal) :
    (familyNormalizerAction E φ Γ Q h) g x ∈ (familyRightIdeal E φ Γ Q).normalizerIdeal.ideal := by
  rw [(familyRightIdeal E φ Γ Q).mem_normalizerIdeal] at hx ⊢
  exact ⟨familyRightIdeal_invariant E φ Γ Q h g _ hx.1,by
    change star ((η) g x.val) ∈ (familyRightIdeal E φ Γ Q).submodule
    rw [← IsometricAction.PreservesStar.map_star (α := (η))]
    exact familyRightIdeal_invariant E φ Γ Q h g _ hx.2⟩

omit [IsTopologicalGroup G] [PartialOrder C] [StarOrderedRing C] in
theorem familyNormalizer_amplified (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (S : D) (hS : φ S ∈ E.normContinuousEndomorphisms) :
    E.mkNormContinuousEndomorphism (φ S) hS ∈ (familyRightIdeal E φ Γ Q).normalizer := by
  refine ⟨fun y hy => ?_,fun y hy => ?_⟩
  · change (q) (φ S*((ι) y)) ∈ connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q)
    rw [map_mul]
    exact connectionAnnihilator_amplified_mul (familyConnectionMap E φ) Γ (familyConnection E Q) hy S
  · change (q) (star (φ S)*((ι) y)) ∈ connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q)
    rw [← map_star,map_mul]
    exact connectionAnnihilator_amplified_mul (familyConnectionMap E φ) Γ (familyConnection E Q) hy (star S)

omit [IsTopologicalGroup G] in
omit [PartialOrder C] [StarOrderedRing C] in
theorem familyNormalizer_connection (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (hΓ₂ : Function.Involutive Γ) (i : I) (hi : IsSelfAdjoint (Q i)) (hCi : Q i ∈ E.normContinuousEndomorphisms) :
    E.mkNormContinuousEndomorphism (Q i) hCi ∈ (familyRightIdeal E φ Γ Q).normalizer := by
  have h (y : N) (hy : y ∈ (familyRightIdeal E φ Γ Q).submodule) : (q) (Q i*((ι) y)) ∈ connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q) := by
    rw [map_mul,← show (familyConnection E Q) (1,i)=(q) (Q i) from congrArg (q) (E.adjointableTranslate_one (Q i))]
    exact connectionAnnihilator_connection_mul (familyConnectionMap E φ) Γ (familyConnection E Q) hΓ₂ hy (1,i)
  exact ⟨h,fun y hy => by
    change (q) (star (Q i)*((ι) y)) ∈ connectionAnnihilator (familyConnectionMap E φ) Γ (familyConnection E Q)
    rw [hi.star_eq]; exact h y hy⟩

def familyNormalizerInclusion (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) : (familyRightIdeal E φ Γ Q).normalizer →⋆ₐ[ℂ] L :=
  (ι).comp (IsometricAction.starSubalgebraInclusion (familyRightIdeal E φ Γ Q).normalizer)

end Bost.KK.Graded
