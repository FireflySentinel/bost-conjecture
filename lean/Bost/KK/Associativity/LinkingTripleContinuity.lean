module

public import Bost.KK.Associativity.LinkingTriple

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M N P : HilbertModule 𝕜 B)

local notation "L" => sumModule M N
local notation "H" => sumModule (L) P


theorem continuous_link12 {I : Type*} [TopologicalSpace I] (T : I → N.V →L[𝕜] M.V)
    (T' : I → M.V →L[𝕜] N.V) (hT : ∀ i x y, M.inner (T i x) y=N.inner x (T' i y))
    (h : Continuous T) : Continuous (fun i => link12 M N P (T i) (T' i) (hT i)) := by
  have h₀ : Continuous (fun i : I => upperCorner M N (T i)) := by
    unfold upperCorner
    exact continuous_const.clm_comp (continuous_const.clm_comp (h.clm_comp continuous_const))
  let d : ((L).V →L[𝕜] (L).V) × (P.V →L[𝕜] P.V) →L[𝕜] ((H).V →L[𝕜] (H).V) :=
    diagOpCLM (L) P
  let F (i : I) : ((L).V →L[𝕜] (L).V) × (P.V →L[𝕜] P.V) := (upperCorner M N (T i),0)
  have h₁ : Continuous F := h₀.prodMk continuous_const
  have h₂ : Continuous (d ∘ F) := d.continuous.comp h₁
  have h₃ : Continuous (fun i => (link12 M N P (T i) (T' i) (hT i)).val) :=
    h₂.congr (fun i => rfl)
  exact h₃.subtype_mk _

theorem continuous_link13 {I : Type*} [TopologicalSpace I] (T : I → P.V →L[𝕜] M.V)
    (T' : I → M.V →L[𝕜] P.V) (hT : ∀ i x y, M.inner (T i x) y=P.inner x (T' i y))
    (h : Continuous T) : Continuous (fun i => link13 M N P (T i) (T' i) (hT i)) := by
  apply Continuous.subtype_mk
  unfold upperCorner linkInl
  exact continuous_const.clm_comp (continuous_const.clm_comp
    ((continuous_const.clm_comp (continuous_const.clm_comp h)).clm_comp continuous_const))

end Bost.KK.Associativity
