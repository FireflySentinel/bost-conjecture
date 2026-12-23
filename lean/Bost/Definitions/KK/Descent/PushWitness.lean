module

public import Definitions.Analytic.KasparovCycle

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G A B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

structure PushWitness (x : KasparovCycle α β) (η : B →⋆ₙₐ[𝕜] C) (z : KasparovCycle α γ) where
  T : x.E.hilbert.V →L[𝕜] (C →L[𝕜] z.E.hilbert.V)
  inner (e e' : x.E.hilbert.V) (c c' : C) :
    z.E.hilbert.inner (T e c) (T e' c') = star c * (η (x.E.hilbert.inner e e') * c')
  right (e : x.E.hilbert.V) (c c' : C) : T e (c * c') = z.E.hilbert.right c' (T e c)
  dense : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × C => T p.1 p.2) :
    Set z.E.hilbert.V)
  rep (a : A) (e : x.E.hilbert.V) (c : C) : z.representation a (T e c) = T (x.representation a e) c
  grading (e : x.E.hilbert.V) (c : C) : z.grading.val (T e c) = T (x.grading.val e) c
  act (g : G) (e : x.E.hilbert.V) (c : C) : z.E.act g (T e c) = T (x.E.act g e) (γ g c)
  operator (e : x.E.hilbert.V) (c : C) : z.operator.val (T e c) = T (x.operator.val e) c

end Bost.Analytic.KasparovCycle
