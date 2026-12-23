module

public import Definitions.Analytic.HilbertModuleMixedCompact
public import Definitions.Analytic.KasparovCycle

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G A B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

def IsHomomorphismCycle (φ : B →⋆ₙₐ[𝕜] C) (c : KasparovCycle β γ) : Prop :=
  ∃ U : c.E.hilbert.V →L[𝕜] C, Function.Surjective U ∧
    (∀ v w, star (U v) * U w = c.E.hilbert.inner v w) ∧
    (∀ g v, U (c.E.act g v) = γ g (U v)) ∧
    (∀ b v, U (c.representation b v) = φ b * U v) ∧
    c.grading = 1 ∧ c.operator = 0

def IsPositiveOperator {M : HilbertModule 𝕜 C} (S : M.V →L[𝕜] M.V) : Prop :=
  ∀ v, ∃ c : C, M.inner v (S v) = star c * c

def IsKasparovProduct (x : KasparovCycle α β) (y : KasparovCycle β γ) (z : KasparovCycle α γ) :
    Prop :=
  star x.operator = x.operator ∧ star y.operator = y.operator ∧ star z.operator = z.operator ∧
  ∃ T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V),
    (∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η')) ∧
    Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) :
      Set z.E.hilbert.V) ∧
    (∀ a e η, z.representation a (T e η) = T (x.representation a e) η) ∧
    (∀ e η, z.grading.val (T e η) = T (x.grading.val e) (y.grading.val η)) ∧
    (∀ g e η, z.E.act g (T e η) = T (x.E.act g e) (y.E.act g η)) ∧
    (∀ e, (T e).comp y.operator.val - z.operator.val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert) ∧
    ∃ P : z.E.hilbert.adjointable, (∀ e η, P.val (T e η) = T (x.operator.val e) η) ∧
      ∀ a, ∃ k ∈ z.E.hilbert.compactOperators,
        IsPositiveOperator (M := z.E.hilbert)
          (z.representation a * (P.val * z.operator.val + z.operator.val * P.val) *
            z.representation (star a) + k)

end Bost.Analytic.KasparovCycle
