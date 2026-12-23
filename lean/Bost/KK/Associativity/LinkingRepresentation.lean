module

public import Bost.KK.Associativity.LinkingData

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A B C D : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}

universe w

namespace SkandalisLinkingInput

variable {c : Bost.KK.Uniqueness.Cyc.{w} α β} {d : Bost.KK.Uniqueness.Cyc.{w} β γ} {b : Bost.KK.Uniqueness.Cyc.{w} γ δ}
    {v : Bost.KK.Uniqueness.Cyc.{w} α γ} {w : Bost.KK.Uniqueness.Cyc.{w} β δ} {f : Bost.KK.Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)


omit [CStarRing A] in
theorem ampC_rep (a : A) : I.ampC (repAdj c.toKasparovCycle a)=repAdj f.toKasparovCycle a := by
  apply Subtype.ext
  apply amp_ext I.hf.2.1
  intro x y
  rw [show (I.ampC (repAdj c.toKasparovCycle a)).val (I.Tf x y)=I.Tf (c.representation a x) y from
    ampHom_apply I.hf.1 I.hf.2.1 _ _ _]
  exact (I.hf.2.2.1 a x y).symm

omit [CStarRing A] in
theorem ampV_rep (a : A) : I.ampV (repAdj v.toKasparovCycle a)=repAdj f.toKasparovCycle a := by
  apply Subtype.ext
  apply amp_ext I.hD
  intro x y
  rw [show (I.ampV (repAdj v.toKasparovCycle a)).val (I.T x y)=I.T (v.representation a x) y from
    ampHom_apply I.hI I.hD _ _ _]
  exact (I.hR a x y).symm


end SkandalisLinkingInput

end Bost.KK.Associativity
