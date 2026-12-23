module

public import Bost.Analytic.HilbertModuleRestriction
public import Bost.Analytic.HilbertModuleCountableGeneration

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [CStarRing B] [StarModule 𝕜 B] [ContinuousStar B]
  (M : HilbertModule 𝕜 B) (D : NonUnitalStarSubalgebra 𝕜 B) (V : Submodule 𝕜 M.V)

local instance : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

variable [StarModule 𝕜 D]
  (hRight : ∀ (d : D) (v : V), M.right d.val v.val ∈ V)
  (hInner : ∀ (v w : V), M.inner v.val w.val ∈ D)
  (hV : IsClosed (V : Set M.V))
  (hPos : ∀ v : V, ∃ d : D, M.inner v.val v.val = star d.val * d.val)

omit [StarModule 𝕜 B] [ContinuousStar B] [StarModule 𝕜 ↥D] in
theorem countablyGenerated_restrictCoefficients (W : Set M.V) (hW : W.Countable)
    (hVEq : V = M.closedVectorSpan (M.coefficientVectors D W))
    (hOrb : ∀ x : V, x ∈ closure (range fun b : D =>
      (M.restrictCoefficients D V hRight hInner hV hPos).right b x)) :
    (M.restrictCoefficients D V hRight hInner hV hPos).CountablyGenerated := by
  let N := M.restrictCoefficients D V hRight hInner hV hPos
  let W' : Set V := Subtype.val ⁻¹' W
  let S := W' ∪ range (fun z : W' × D => N.right z.2 z.1.val)
  have hWV : W ⊆ V := by
    rw [hVEq]
    exact (M.subset_coefficientVectors D W).trans (M.subset_closedVectorSpan _)
  have hW' : W'.Countable := hW.preimage Subtype.val_injective
  have him : Subtype.val '' S = M.coefficientVectors D W := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rcases hy with hy | ⟨⟨v,b⟩,rfl⟩
      · exact Or.inl hy
      · exact Or.inr ⟨(⟨v.val.val,v.property⟩,b),rfl⟩
    · intro hx
      rcases hx with hx | ⟨⟨v,b⟩,rfl⟩
      · exact ⟨⟨x,hWV hx⟩,Or.inl hx,rfl⟩
      · let w : W' := ⟨⟨v.val,hWV v.property⟩,v.property⟩
        exact ⟨N.right b w.val,Or.inr ⟨(w,b),rfl⟩,rfl⟩
  have him' : Subtype.val '' (Submodule.span 𝕜 S : Set V) =
      (Submodule.span 𝕜 (M.coefficientVectors D W) : Set M.V) := by
    change ((Submodule.span 𝕜 S).map V.subtype : Set M.V) = _
    rw [Submodule.map_span]
    exact congrArg (fun s => (Submodule.span 𝕜 s : Set M.V)) him
  have hd : Dense (Submodule.span 𝕜 S : Set V) := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,him']
    exact hVEq ▸ x.property
  exact N.countablyGenerated_of_countable_span hW' (fun x _ => hOrb x) hd

end Bost.Analytic.HilbertModule
