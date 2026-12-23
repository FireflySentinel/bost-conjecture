module

public import Bost.KK.Descent.SourceClass
public import Bost.KK.Descent.Factorization.PushProduct

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open KK.Uniqueness

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} 𝕜 G} {x : X.Cycle Y} {z : X.Cycle Z} {f : EquivHom Y Z}
  (h : KasparovCycle.PushWitness x.toKasparovCycle f.toHom z.toKasparovCycle)


theorem push_star (e : x.E.hilbert.V) (b : Z.alg.carrier) :
    (star z.operator).val (h.T e b) = h.T ((star x.operator).val e) b := by
  apply Amplify.eq_of_inner_T h.dense
  intro e' b'
  rw [← (z.E.hilbert.isAdjoint_star z.operator) (h.T e' b') (h.T e b),h.operator,
    h.inner,h.inner,x.E.hilbert.isAdjoint_star x.operator]

variable [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]

def push_sa : KasparovCycle.PushWitness (saCycle x).toKasparovCycle f.toHom
    (saCycle z).toKasparovCycle where
  T := h.T
  inner := h.inner
  right := h.right
  dense := h.dense
  rep := h.rep
  grading := h.grading
  act := h.act
  operator e b := by
    change (saPoint z.toKasparovCycle).val.val (h.T e b) =
      h.T ((saPoint x.toKasparovCycle).val.val e) b
    rw [saPoint_val,saPoint_val]
    change (2⁻¹ : 𝕜) • (z.operator.val (h.T e b) + (star z.operator).val (h.T e b)) =
      h.T ((2⁻¹ : 𝕜) • (x.operator.val e + (star x.operator).val e)) b
    erw [h.operator e b,push_star h e b, map_smul h.T, map_add h.T]
    rfl

include h in
theorem push_cls : cls x ≫ ofHom f = cls z := by
  have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
  have hx : cls (X := X) (Y := Y) (saCycle x) = cls x := cl_saCycle x
  have hz : cls (X := X) (Y := Z) (saCycle z) = cls z := cl_saCycle z
  rw [← hx,← hz,ofHom_eq_cls_selfHomCycle]
  exact comp_eq_of_isKasparovProduct _ _ _
    (Factorization.pushWitnessProduct _ f.toHom f.norm_le f.equivariant
      (RealCStar.mem_closure_span_mul_star_rclike Z.admissible.2.1) _
      (saCycle_isSA x) (saCycle_isSA z) (push_sa h))

end Bost.Criterion.Haar
