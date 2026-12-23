module

public import Bost.KK.Associativity.Amplification
public import Bost.KK.Associativity.Module
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C D : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  {v : KasparovCycle α γ} {d : KasparovCycle β γ} {b : KasparovCycle γ δ}
  {f : KasparovCycle α δ} {w : KasparovCycle β δ}
  {T : v.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] f.E.hilbert.V)}
  {Tw : d.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] w.E.hilbert.V)}

def mixedSquare {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
    [StarModule 𝕜 B] {M N : HilbertModule 𝕜 B} (R : N.V →L[𝕜] M.V) (R' : M.V →L[𝕜] N.V)
    (h : ∀ x y, M.inner (R x) y=N.inner x (R' y)) : M.adjointable :=
  ⟨R.comp R',R.comp R',by
    intro x y
    change M.inner (R (R' x)) y=M.inner x (R (R' y))
    rw [h,← M.inner_star,h,← N.inner_star]⟩

theorem mixedSquare_compact {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
    [StarModule 𝕜 B] {M N : HilbertModule 𝕜 B} (R : N.V →L[𝕜] M.V) (R' : M.V →L[𝕜] N.V)
    (h : ∀ x y, M.inner (R x) y=N.inner x (R' y)) (hR : R ∈ N.mixedCompactOperators M) :
    (mixedSquare R R' h).val ∈ M.compactOperators := by
  change R.comp R' ∈ M.mixedCompactOperators M
  refine M.precomp_mixedCompact N M R' R ?_ hR
  intro x y
  simpa only [N.inner_star,M.inner_star] using congrArg star (h y x).symm

omit [CStarRing A] [CStarRing B] [StarModule 𝕜 B] in
theorem mixedAmp_adjoint_apply
    (hT : ∀ x x' η η', f.E.hilbert.inner (T x η) (T x' η') =
      b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η'))
    (hTw : ∀ x x' η η', w.E.hilbert.inner (Tw x η) (Tw x' η') =
      b.E.hilbert.inner η (b.representation (d.E.hilbert.inner x x') η'))
    (hw : Dense (Submodule.span 𝕜 (Set.range fun p : d.E.hilbert.V × b.E.hilbert.V => Tw p.1 p.2) : Set w.E.hilbert.V))
    (R : d.E.hilbert.V →L[𝕜] v.E.hilbert.V) (R' : v.E.hilbert.V →L[𝕜] d.E.hilbert.V)
    (hR : ∀ x y, v.E.hilbert.inner (R x) y=d.E.hilbert.inner x (R' y))
    (X : w.E.hilbert.V →L[𝕜] f.E.hilbert.V) (X' : f.E.hilbert.V →L[𝕜] w.E.hilbert.V)
    (hX : ∀ x y, f.E.hilbert.inner (X x) y=w.E.hilbert.inner x (X' y))
    (hXR : ∀ x η, X (Tw x η)=T (R x) η) (x : v.E.hilbert.V) (η : b.E.hilbert.V) :
    X' (T x η)=Tw (R' x) η := by
  apply eq_of_inner_eq_on hw
  rintro _ ⟨⟨u,ζ⟩,rfl⟩
  rw [← hX,hXR,hT,hTw,hR]

omit [CStarRing A] [CStarRing B] [StarModule 𝕜 B] in
theorem mixedAmp_square
    (hT : ∀ x x' η η', f.E.hilbert.inner (T x η) (T x' η') =
      b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η'))
    (hTw : ∀ x x' η η', w.E.hilbert.inner (Tw x η) (Tw x' η') =
      b.E.hilbert.inner η (b.representation (d.E.hilbert.inner x x') η'))
    (hf : Dense (Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V => T p.1 p.2) : Set f.E.hilbert.V))
    (hw : Dense (Submodule.span 𝕜 (Set.range fun p : d.E.hilbert.V × b.E.hilbert.V => Tw p.1 p.2) : Set w.E.hilbert.V))
    (R : d.E.hilbert.V →L[𝕜] v.E.hilbert.V) (R' : v.E.hilbert.V →L[𝕜] d.E.hilbert.V)
    (hR : ∀ x y, v.E.hilbert.inner (R x) y=d.E.hilbert.inner x (R' y))
    (X : w.E.hilbert.V →L[𝕜] f.E.hilbert.V) (X' : f.E.hilbert.V →L[𝕜] w.E.hilbert.V)
    (hX : ∀ x y, f.E.hilbert.inner (X x) y=w.E.hilbert.inner x (X' y))
    (hXR : ∀ x η, X (Tw x η)=T (R x) η) :
    mixedSquare X X' hX=ampHom hT hf (mixedSquare R R' hR) := by
  apply Subtype.ext
  apply amp_ext hf
  intro x η
  change X (X' (T x η))=(ampHom hT hf (mixedSquare R R' hR)).val (T x η)
  rw [mixedAmp_adjoint_apply hT hTw hw R R' hR X X' hX hXR,hXR,ampHom_apply]
  rfl

end Bost.KK.Associativity
