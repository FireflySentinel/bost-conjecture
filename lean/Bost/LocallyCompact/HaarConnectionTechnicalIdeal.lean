module

public import Bost.Analytic.KasparovConnectionAnnihilator
public import Bost.Analytic.KasparovAnnihilatorIdeal
public import Bost.Analytic.ClosedStarIdealQuotientMap
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Bost.LocallyCompact.InvariantStarSubalgebraAction
public import Bost.Analytic.InternalTensorAction

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)

local notation "M" => d.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "R" => EquivariantHilbertModule.NormContinuousEndomorphismAlgebra (ET)
local notation "D" => HilbertModule.adjointable (T)
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "amp" => c.completedAmplificationHom hunit (M)
local notation "σ" => EquivariantHilbertModule.conjugationStarAlgHom d.E
local notation "η" => EquivariantHilbertModule.normContinuousEndomorphismAction (ET)

local instance tensorTechnicalAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorTechnicalAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _

abbrev tensorNormContinuousInclusion : R →⋆ₐ[ℂ] D := (ET).normContinuousEndomorphismsInclusion

abbrev tensorConjugation (g : G) : D →⋆ₐ[ℂ] D := (ET).conjugationStarAlgHom g

local notation "ι" => c.tensorNormContinuousInclusion hunit d
local notation "τ" => c.tensorConjugation hunit d

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem tensorConjugation_mul_apply (g h : G) (x : D) : (τ) (g*h) x=(τ) g ((τ) h x) :=
  (ET).adjointableTranslate_assoc g h x

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem tensorConjugation_one_apply (x : D) : (τ) 1 x=x :=
  (ET).adjointableTranslate_one x


def tensorConnectionCalkinRightIdeal (Q : D) : ClosedRightIdeal (J).Quotient where
  submodule := connectionAnnihilator ((q).comp (amp)) d.grading (fun g : G => (q) ((τ) g Q))
  isClosed := isClosed_connectionAnnihilator ((q).comp (amp)) d.grading _
  mul_mem_right hX Y := connectionAnnihilator_mul_right ((q).comp (amp)) d.grading _ hX Y

def tensorConnectionRightIdeal (Q : D) : ClosedRightIdeal R :=
  (c.tensorConnectionCalkinRightIdeal hunit d Q).comap ((q).comp (ι))

def tensorConnectionCalkinTranslate (g : G) : (J).Quotient →⋆ₐ[ℂ] (J).Quotient :=
  (J).mapQuotient (J) ((τ) g) (fun x hx => ((T).mem_compactIdeal _).mpr
    ((ET).translate_mem_compact g (((T).mem_compactIdeal _).mp hx)))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp] theorem tensorConnectionCalkinTranslate_apply (g : G) (x : D) :
    c.tensorConnectionCalkinTranslate hunit d g ((q) x) = (q) ((τ) g x) := rfl

theorem tensorConnectionRightIdeal_invariant (Q : D) (g : G) (x : R)
    (hx : x ∈ (c.tensorConnectionRightIdeal hunit d Q).submodule) :
    (η) g x ∈ (c.tensorConnectionRightIdeal hunit d Q).submodule := by
  let φ := (q).comp (amp)
  let Q' (g : G) := (q) ((τ) g Q)
  let τ' := c.tensorConnectionCalkinTranslate hunit d g
  change (q) ((τ) g ((ι) x)) ∈ connectionAnnihilator φ d.grading Q'
  change (q) ((ι) x) ∈ connectionAnnihilator φ d.grading Q' at hx
  have hσ (y : (M).adjointable) : (σ) g ((σ) g⁻¹ y)=y := by
    change d.E.translate g (d.E.translate g⁻¹ y)=y
    rw [← d.E.adjointableTranslate_assoc,mul_inv_cancel,d.E.adjointableTranslate_one]
  have hφ (y : (M).adjointable) : τ' (φ y)=φ ((σ) g y) :=
    congrArg (q) (c.completedAmplification_translate_adjointable hunit d.E g y)
  have hQ (h : G) : τ' (Q' (g⁻¹*h))=Q' h := by
    change (q) ((τ) g ((τ) (g⁻¹*h) Q)) = (q) ((τ) h Q)
    rw [← c.tensorConjugation_mul_apply,mul_inv_cancel_left]
  exact map_connectionAnnihilator φ d.grading Q' ((σ) g) ((σ) g⁻¹) τ' (fun h => g⁻¹*h)
    hσ (d.grading_equivariant g⁻¹) hφ hQ hx

theorem tensorConnectionNormalizer_invariant (Q : D) (g : G) (x : R)
    (hx : x ∈ (c.tensorConnectionRightIdeal hunit d Q).normalizer) :
    (η) g x ∈ (c.tensorConnectionRightIdeal hunit d Q).normalizer := by
  let H := c.tensorConnectionRightIdeal hunit d Q
  have h (x : R) (hx : H.Normalizes x) : H.Normalizes ((η) g x) := by
    intro y hy
    have hy' := c.tensorConnectionRightIdeal_invariant hunit d Q g⁻¹ y hy
    have h' := c.tensorConnectionRightIdeal_invariant hunit d Q g _ (hx _ hy')
    rw [map_mul,← (η).mul_apply,mul_inv_cancel,(η).one_apply] at h'
    exact h'
  exact ⟨h x hx.1, by
    rw [← IsometricAction.PreservesStar.map_star (α := (η))]
    exact h _ hx.2⟩

def tensorConnectionNormalizerAction (Q : D) :
    IsometricAction ℂ G (c.tensorConnectionRightIdeal hunit d Q).normalizer :=
  (η).onStarSubalgebra _ (c.tensorConnectionNormalizer_invariant hunit d Q)

theorem tensorConnectionNormalizerIdeal_invariant (Q : D) (g : G)
    (x : (c.tensorConnectionRightIdeal hunit d Q).normalizer)
    (hx : x ∈ (c.tensorConnectionRightIdeal hunit d Q).normalizerIdeal.ideal) :
    c.tensorConnectionNormalizerAction hunit d Q g x ∈ (c.tensorConnectionRightIdeal hunit d Q).normalizerIdeal.ideal := by
  let H := c.tensorConnectionRightIdeal hunit d Q
  rw [H.mem_normalizerIdeal] at hx ⊢
  exact ⟨c.tensorConnectionRightIdeal_invariant hunit d Q g _ hx.1, by
    change star ((η) g x.val) ∈ H.submodule
    rw [← IsometricAction.PreservesStar.map_star (α := (η))]
    exact c.tensorConnectionRightIdeal_invariant hunit d Q g _ hx.2⟩

omit [IsTopologicalGroup G] in
theorem tensorConnectionNormalizer_amplification (Q : D) (S : (M).adjointable)
    (hS : (amp) S ∈ (ET).normContinuousEndomorphisms) :
    (ET).mkNormContinuousEndomorphism ((amp) S) hS ∈ (c.tensorConnectionRightIdeal hunit d Q).normalizer := by
  let φ := (q).comp (amp)
  let Q' (g : G) := (q) ((τ) g Q)
  refine ⟨fun y hy => ?_,fun y hy => ?_⟩
  · change (q) ((amp) S*((ι) y)) ∈ connectionAnnihilator φ d.grading Q'
    rw [map_mul]
    exact connectionAnnihilator_amplified_mul φ d.grading Q' hy S
  · change (q) (star ((amp) S)*((ι) y)) ∈ connectionAnnihilator φ d.grading Q'
    rw [← map_star,map_mul]
    exact connectionAnnihilator_amplified_mul φ d.grading Q' hy (star S)

theorem tensorConnectionNormalizer_connection (Q : D) (hQ : IsSelfAdjoint Q)
    (hQ' : Q ∈ (ET).normContinuousEndomorphisms) :
    (ET).mkNormContinuousEndomorphism Q hQ' ∈ (c.tensorConnectionRightIdeal hunit d Q).normalizer := by
  let φ := (q).comp (amp)
  let Q' (g : G) := (q) ((τ) g Q)
  have h (y : R) (hy : y ∈ (c.tensorConnectionRightIdeal hunit d Q).submodule) :
      (q) (Q*((ι) y)) ∈ connectionAnnihilator φ d.grading Q' := by
    rw [map_mul,← show Q' 1=(q) Q by
      exact congrArg (q) (c.tensorConjugation_one_apply hunit d Q)]
    exact connectionAnnihilator_connection_mul φ d.grading Q' d.grading_square hy 1
  exact ⟨h,fun y hy => by
    change (q) (star Q*((ι) y)) ∈ connectionAnnihilator φ d.grading Q'
    rw [hQ.star_eq]; exact h y hy⟩

end Bost.Analytic.KasparovCycle
