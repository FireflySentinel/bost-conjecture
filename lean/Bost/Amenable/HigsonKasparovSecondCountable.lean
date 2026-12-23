module

public import Bost.Amenable.HigsonKasparovCenter
public import Mathlib.Topology.Sequences

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]

def centerCoordinates (z : Center H) : ((ℕ → ℝ) × (ℕ → ℝ)) × ℝ :=
  ((fun n => z.val.1.1 (denseSeq H n),fun n => z.val.1.2 (denseSeq H n)),height H z)

theorem continuous_centerCoordinates : Continuous (centerCoordinates H) := by
  have h₁ : Continuous (fun z : Center H => z.val.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have h₂ : Continuous (fun z : Center H => z.val.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  exact ((continuous_pi fun n => (WeakDual.eval_continuous (denseSeq H n)).comp h₁).prodMk
    (continuous_pi fun n => (WeakDual.eval_continuous (denseSeq H n)).comp h₂)).prodMk
    (continuous_height H)

theorem weakVectors_eq_of_dense {p q : WeakVectors H} (h : ∀ n, p (denseSeq H n) = q (denseSeq H n)) :
    p = q := by
  apply (WeakDual.toStrongDual (𝕜:=ℝ) (E:=H)).injective
  ext x
  exact (denseRange_denseSeq H).induction_on
    (p := fun x => WeakDual.toStrongDual p x = WeakDual.toStrongDual q x) x
    (isClosed_eq (WeakDual.toStrongDual p).continuous (WeakDual.toStrongDual q).continuous) h

theorem injective_centerCoordinates : Function.Injective (centerCoordinates H) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · exact weakVectors_eq_of_dense H fun n =>
        congrArg (fun z : ((ℕ → ℝ) × (ℕ → ℝ)) × ℝ => z.1.1 n) h
    · exact weakVectors_eq_of_dense H fun n =>
        congrArg (fun z : ((ℕ → ℝ) × (ℕ → ℝ)) × ℝ => z.1.2 n) h
  · exact congrArg (fun z : ((ℕ → ℝ) × (ℕ → ℝ)) × ℝ => z.2) h

theorem proper_centerCoordinates : IsProperMap (centerCoordinates H) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_centerCoordinates H,fun {K} hK => ?_⟩
  obtain ⟨r,hr⟩ := hK.bddAbove_image continuous_snd.continuousOn
  apply (isCompact_height_sublevel H r).of_isClosed_subset
    (hK.isClosed.preimage (continuous_centerCoordinates H))
  intro x hx
  exact hr ⟨centerCoordinates H x,hx,rfl⟩

instance : SecondCountableTopology (Center H) := by
  have h : Topology.IsClosedEmbedding (centerCoordinates H) :=
    Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨continuous_centerCoordinates H,injective_centerCoordinates H,(proper_centerCoordinates H).isClosedMap⟩
  exact h.isEmbedding.secondCountableTopology

end Bost.Amenable.HigsonKasparov
