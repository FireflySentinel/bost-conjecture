module

public import Bost.CoefficientAssembly.Positions
public import Bost.IdemFix

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator

namespace Bost.CoefficientAssembly
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
variable {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
variable {D : Type*} [NormedRing D] [NormedAlgebra 𝕜 D]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X Y : Type*} [MulAction G X] [MulAction G Y]

def embedMatrix (e : D →ₐ[𝕜] Ell1 G R) :
    Matrix ι ι D →ₐ[𝕜] Matrix ι ι (Ell1 G R) :=
  e.mapMatrix

def endomorphisms (e : D →ₐ[𝕜] Ell1 G R) (z : ι → X) :
    Subalgebra 𝕜 (Matrix ι ι D) :=
  (ctrlSubalgebra 𝕜 z).comap (embedMatrix e)

theorem mem_endomorphisms (e : D →ₐ[𝕜] Ell1 G R) (z : ι → X)
    (p : Matrix ι ι D) :
    p ∈ endomorphisms e z ↔ ∀ i j g, e (p i j) g ≠ 0 → z i = g • z j :=
  Iff.rfl

theorem isClosed_endomorphisms (e : D →ₐ[𝕜] Ell1 G R) (he : Continuous e) (z : ι → X) :
    IsClosed (endomorphisms e z : Set (Matrix ι ι D)) :=
  (isClosed_ctrl z).preimage (continuous_matrix fun i j =>
    he.comp ((continuous_apply j).comp (continuous_apply i)))

def renameEndomorphisms (e : D →ₐ[𝕜] Ell1 G R) (z : ι → X)
    (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    endomorphisms e z →ₐ[𝕜] endomorphisms e (f ∘ z) :=
  Subalgebra.inclusion fun _ hp i j g h =>
    (congrArg f (hp i j g h)).trans (hf g (z j))

theorem continuous_renameEndomorphisms (e : D →ₐ[𝕜] Ell1 G R) (z : ι → X)
    (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Continuous (renameEndomorphisms e z f hf) :=
  continuous_subtype_val.subtype_mk _

theorem endomorphisms_atPoint (e : D →ₐ[𝕜] Ell1 G R) (z : ι → Pt) :
    endomorphisms e z = ⊤ := by
  apply top_unique
  intro p _
  exact (mem_endomorphisms e z p).2 fun _ _ _ _ => Subsingleton.elim _ _

end Bost.CoefficientAssembly
