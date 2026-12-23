module

public import Bost.LocallyCompact.HaarConnectionDifference

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {G A B C I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
local notation "ι" => c.tensorNormContinuousInclusion hunit d
local notation "τ" => c.tensorConjugation hunit d

local instance tensorFamilyAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorFamilyAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _

variable (Q : I → HilbertModule.adjointable (c.internalTensorHilbertModule hunit d.E.hilbert))

def tensorConnectionFamilyCalkinConnection (Q : I → D) (z : G × I) : (J).Quotient :=
  (q) ((τ) z.1 (Q z.2))

local notation "φ" => StarAlgHom.comp (q) (amp)

def tensorConnectionFamilyCalkinSubmodule (Q : I → D) : Submodule ℂ (J).Quotient :=
  connectionAnnihilator (StarAlgHom.comp (q) (amp)) d.grading
    (c.tensorConnectionFamilyCalkinConnection hunit d Q)

local notation "F" => c.tensorConnectionFamilyCalkinConnection hunit d Q

def tensorConnectionFamilyCalkinRightIdeal (Q : I → D) : ClosedRightIdeal (J).Quotient where
  submodule := c.tensorConnectionFamilyCalkinSubmodule hunit d Q
  isClosed := isClosed_connectionAnnihilator _ _ _
  mul_mem_right hx y := connectionAnnihilator_mul_right _ _ _ hx y

def tensorConnectionFamilyRightIdeal (Q : I → D) : ClosedRightIdeal R :=
  (c.tensorConnectionFamilyCalkinRightIdeal hunit d Q).comap ((q).comp (ι))


local notation "H" => c.tensorConnectionFamilyRightIdeal hunit d Q


theorem tensorConnectionFamilyRightIdeal_invariant (g : G) (x : R) (hx : x ∈ (H).submodule) :
    (η) g x ∈ (H).submodule := by
  let τ' := c.tensorConnectionCalkinTranslate hunit d g
  change (q) ((τ) g ((ι) x)) ∈ connectionAnnihilator (φ) d.grading (F)
  change (q) ((ι) x) ∈ connectionAnnihilator (φ) d.grading (F) at hx
  have hσ (y : (M).adjointable) : (σ) g ((σ) g⁻¹ y)=y := by
    change d.E.translate g (d.E.translate g⁻¹ y)=y
    rw [← d.E.adjointableTranslate_assoc,mul_inv_cancel,d.E.adjointableTranslate_one]
  have hφ (y : (M).adjointable) : τ' ((φ) y)=(φ) ((σ) g y) :=
    congrArg (q) (c.completedAmplification_translate_adjointable hunit d.E g y)
  have hQ (z : G × I) : τ' ((F) (g⁻¹*z.1,z.2))=(F) z := by
    change (q) ((τ) g ((τ) (g⁻¹*z.1) (Q z.2)))=(q) ((τ) z.1 (Q z.2))
    rw [← c.tensorConjugation_mul_apply,mul_inv_cancel_left]
  exact map_connectionAnnihilator (φ) d.grading (F) ((σ) g) ((σ) g⁻¹) τ'
    (fun z => (g⁻¹*z.1,z.2)) hσ (d.grading_equivariant g⁻¹) hφ hQ hx

theorem tensorConnectionFamilyNormalizer_invariant (g : G) (x : R) (hx : x ∈ (H).normalizer) :
    (η) g x ∈ (H).normalizer := by
  have hp (u : R) (hu : (H).Normalizes u) : (H).Normalizes ((η) g u) := by
    intro y hy
    have hy' := c.tensorConnectionFamilyRightIdeal_invariant hunit d Q g⁻¹ y hy
    have h := c.tensorConnectionFamilyRightIdeal_invariant hunit d Q g _ (hu _ hy')
    rw [map_mul,← (η).mul_apply,mul_inv_cancel,(η).one_apply] at h
    exact h
  exact ⟨hp x hx.1,by
    rw [← IsometricAction.PreservesStar.map_star (α := (η))]
    exact hp _ hx.2⟩

def tensorConnectionFamilyNormalizerAction : IsometricAction ℂ G (H).normalizer :=
  (η).onStarSubalgebra _ (c.tensorConnectionFamilyNormalizer_invariant hunit d Q)

theorem tensorConnectionFamilyNormalizerIdeal_invariant (g : G) (x : (H).normalizer)
    (hx : x ∈ (H).normalizerIdeal.ideal) :
    c.tensorConnectionFamilyNormalizerAction hunit d Q g x ∈ (H).normalizerIdeal.ideal := by
  rw [(H).mem_normalizerIdeal] at hx ⊢
  refine ⟨c.tensorConnectionFamilyRightIdeal_invariant hunit d Q g _ hx.1,?_⟩
  change star ((η) g x.val) ∈ (H).submodule
  rw [← IsometricAction.PreservesStar.map_star (α := (η))]
  exact c.tensorConnectionFamilyRightIdeal_invariant hunit d Q g _ hx.2

omit [IsTopologicalGroup G] in
theorem tensorConnectionFamilyNormalizer_amplification (S : (M).adjointable)
    (hS : (amp) S ∈ (ET).normContinuousEndomorphisms) :
    (ET).mkNormContinuousEndomorphism ((amp) S) hS ∈ (H).normalizer := by
  refine ⟨fun y hy => ?_,fun y hy => ?_⟩
  · change (q) ((amp) S*((ι) y)) ∈ connectionAnnihilator (φ) d.grading (F)
    rw [map_mul]
    exact connectionAnnihilator_amplified_mul (φ) d.grading (F) hy S
  · change (q) (star ((amp) S)*((ι) y)) ∈ connectionAnnihilator (φ) d.grading (F)
    rw [← map_star,map_mul]
    exact connectionAnnihilator_amplified_mul (φ) d.grading (F) hy (star S)

theorem tensorConnectionFamilyNormalizer_connection (i : I) (hi : IsSelfAdjoint (Q i))
    (hCi : Q i ∈ (ET).normContinuousEndomorphisms) :
    (ET).mkNormContinuousEndomorphism (Q i) hCi ∈ (H).normalizer := by
  have h (y : R) (hy : y ∈ (H).submodule) :
      (q) (Q i*((ι) y)) ∈ connectionAnnihilator (φ) d.grading (F) := by
    rw [map_mul,← show (F) (1,i)=(q) (Q i) from
      congrArg (q) (c.tensorConjugation_one_apply hunit d (Q i))]
    exact connectionAnnihilator_connection_mul (φ) d.grading (F) d.grading_square hy (1,i)
  exact ⟨h,fun y hy => by
    change (q) (star (Q i)*((ι) y)) ∈ connectionAnnihilator (φ) d.grading (F)
    rw [hi.star_eq]
    exact h y hy⟩

theorem amplifiedCompact_mem_tensorConnectionFamilyCalkinRightIdeal
    (hQ : ∀ i, c.IsTensorConnection hunit d (Q i)) (S : (M).adjointable)
    (hS : S.val ∈ (M).compactOperators) :
    (q) ((amp) S) ∈ (c.tensorConnectionFamilyCalkinRightIdeal hunit d Q).submodule := by
  change (φ) S ∈ connectionAnnihilator (φ) d.grading (F)
  rw [mem_connectionAnnihilator]
  have hU (U : (M).adjointable) : (U*S).val ∈ (M).compactOperators :=
    ((M).mem_compactIdeal _).mp ((M).compactIdeal.mul_mem_left _ _ (((M).mem_compactIdeal _).mpr hS))
  refine ⟨fun z U => ?_,fun z w U => ?_,fun z o V U hV => ?_⟩
  · rw [← map_mul]
    simpa only [tensorConnectionFamilyCalkinConnection,StarAlgHom.comp_apply,map_mul,map_sub,map_one] using (J).quotientStarHom_eq_zero.mpr
      (c.translated_amplification_positive_defect_compact hunit d (Q z.2) (hQ z.2) z.1 (U*S) (hU U))
  · rw [← map_mul]
    simpa only [tensorConnectionFamilyCalkinConnection,StarAlgHom.comp_apply,map_mul,map_sub] using (J).quotientStarHom_eq_zero.mpr
      (c.compact_translatedConnectionDifference_after_amplification hunit d (Q z.2) (Q w.2)
        (hQ z.2) (hQ w.2) z.1 w.1 (U*S) (hU U))
  · rw [← map_mul]
    have h := (J).quotientStarHom_eq_zero.mpr
      (c.translated_amplification_commutator_compact hunit d (Q z.2) (hQ z.2) z.1 o V hV (U*S) (hU U))
    cases o <;> simpa only [tensorConnectionFamilyCalkinConnection,StarAlgHom.comp_apply,gradedConnectionCommutator,gradedSign,ite_true,ite_false,
      Bool.false_eq_true,map_mul,map_sub,map_neg] using h

theorem amplifiedCompact_mem_tensorConnectionFamilyNormalizerIdeal
    (hQ : ∀ i, c.IsTensorConnection hunit d (Q i)) (S : (M).adjointable)
    (hS : S.val ∈ (M).compactOperators) (hC : (amp) S ∈ (ET).normContinuousEndomorphisms) :
    (⟨(ET).mkNormContinuousEndomorphism ((amp) S) hC,
      c.tensorConnectionFamilyNormalizer_amplification hunit d Q S hC⟩ : (H).normalizer) ∈
      (H).normalizerIdeal.ideal := by
  rw [(H).mem_normalizerIdeal]
  refine ⟨c.amplifiedCompact_mem_tensorConnectionFamilyCalkinRightIdeal hunit d Q hQ S hS,?_⟩
  change (q) (star ((amp) S)) ∈ (c.tensorConnectionFamilyCalkinRightIdeal hunit d Q).submodule
  rw [← map_star]
  exact c.amplifiedCompact_mem_tensorConnectionFamilyCalkinRightIdeal hunit d Q hQ (star S)
    (((M).mem_compactIdeal _).mp ((M).compactClosedStarIdeal.star_mem (((M).mem_compactIdeal _).mpr hS)))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_tensorConnectionCalkinRightIdeal_of_family (i : I) {x : (J).Quotient}
    (hx : x ∈ (c.tensorConnectionFamilyCalkinRightIdeal hunit d Q).submodule) :
    x ∈ (c.tensorConnectionCalkinRightIdeal hunit d (Q i)).submodule := by
  change x ∈ connectionAnnihilator (φ) d.grading (F) at hx
  change x ∈ connectionAnnihilator (φ) d.grading (fun g : G => (q) ((τ) g (Q i)))
  rw [mem_connectionAnnihilator] at hx ⊢
  exact ⟨fun g U => hx.1 (g,i) U,fun g h U => hx.2.1 (g,i) (h,i) U,
    fun g o S U hS => hx.2.2 (g,i) o S U hS⟩

theorem tensorConnectionFamilyCalkinRightIdeal_annihilated (i j : I) {x : (J).Quotient}
    (hx : x ∈ (c.tensorConnectionFamilyCalkinRightIdeal hunit d Q).submodule) :
    (q) (Q i-Q j)*x=0 := by
  change x ∈ connectionAnnihilator (φ) d.grading (F) at hx
  have h := ((mem_connectionAnnihilator (φ) d.grading (F) x).mp hx).2.1 (1,i) (1,j) 1
  have he (j : I) : (F) (1,j)=(q) (Q j) := congrArg (q) (c.tensorConjugation_one_apply hunit d (Q j))
  rw [he,he,map_one,one_mul] at h
  simpa only [map_sub] using h

end Bost.Analytic.KasparovCycle
