module

public import Bost.Corollaries.IdealExtension
public import Bost.Analytic.SplitCoefficientK

@[expose] public section

noncomputable section
open Filter Topology

namespace Bost.Corollaries

open Analytic

universe u

variable {𝕜 : Type} [RCLike 𝕜] {J B Q : Type u}
  [NonUnitalNormedRing J] [StarRing J] [NormedSpace 𝕜 J]
  [NonUnitalNormedRing B] [StarRing B] [NormedSpace 𝕜 B]
  [NonUnitalNormedRing Q] [StarRing Q] [NormedSpace 𝕜 Q]
  {i : J →⋆ₙₐ[𝕜] B} {q : B →⋆ₙₐ[𝕜] Q} {s : Q →⋆ₙₐ[𝕜] B}
  (hi : ∀ a, ‖i a‖ = ‖a‖) (hq : ∀ b, ‖q b‖ ≤ ‖b‖) (hs : ∀ z, ‖s z‖ ≤ ‖z‖)
  (hsplit : ∀ z, q (s z) = z) (hzero : ∀ a, q (i a) = 0)
  (hlift : ∀ b, q b = 0 → ∃ a, i a = b)

include hzero hlift in
theorem exists_ideal_mul (b : B) (a : J) : ∃ a', i a' = b * i a :=
  hlift _ (by rw [map_mul, hzero, mul_zero])

def idealMul (b : B) (a : J) : J := Classical.choose (exists_ideal_mul hzero hlift b a)

theorem idealMul_spec (b : B) (a : J) : i (idealMul hzero hlift b a) = b * i a :=
  Classical.choose_spec (exists_ideal_mul hzero hlift b a)

variable [IsScalarTower 𝕜 B B] (F : Filter J) [F.NeBot] (hF1 : ∀ᶠ e in F, ‖e‖ ≤ 1)
  (hF : ∀ a, Tendsto (fun e => e * a) F (𝓝 a))

include hi hzero hlift hF1 hF in
theorem norm_maxMap_ideal (x : MaxCStar 𝕜 J) : ‖maxMap i (fun a => (hi a).le) x‖ = ‖x‖ := by
  have h := (denseRange_toMax 𝕜 J).equalizer
    (continuous_norm.comp (continuous_maxMap i (fun a => (hi a).le))) continuous_norm
    (funext fun a => le_antisymm (norm_maxMap_le _ _ _)
      (norm_toEnvelope_le_of_ideal hi (idealMul_spec hzero hlift) F hF1 hF a))
  exact congrFun h x

omit [IsScalarTower 𝕜 B B] in
include hsplit in
theorem maxMap_split (z : MaxCStar 𝕜 Q) : maxMap q hq (maxMap s hs z) = z := by
  have h := (denseRange_toMax 𝕜 Q).equalizer
    ((continuous_maxMap q hq).comp (continuous_maxMap s hs)) continuous_id
    (funext fun a => congrArg (toMax 𝕜 Q) (hsplit a))
  exact congrFun h z

omit [IsScalarTower 𝕜 B B] in
include hzero in
theorem maxMap_zero (x : MaxCStar 𝕜 J) :
    maxMap q hq (maxMap i (fun a => (hi a).le) x) = 0 := by
  have h := (denseRange_toMax 𝕜 J).equalizer
    ((continuous_maxMap q hq).comp (continuous_maxMap i (fun a => (hi a).le))) continuous_const
    (funext fun a => (congrArg (toMax 𝕜 Q) (hzero a)).trans (map_zero _))
  exact congrFun h x

include hi hs hsplit hzero hlift hF1 hF in
theorem maxMap_lift (x : MaxCStar 𝕜 B) (hx : maxMap q hq x = 0) :
    ∃ y, maxMap i (fun a => (hi a).le) y = x := by
  let I := maxMap i (fun a => (hi a).le)
  have hiso : Isometry I := AddMonoidHomClass.isometry_of_norm I
    (norm_maxMap_ideal hi hzero hlift F hF1 hF)
  have hclosed : IsClosed (Set.range I) := hiso.isClosedEmbedding.isClosed_range
  let D : MaxCStar 𝕜 B → MaxCStar 𝕜 B := fun z => z - maxMap s hs (maxMap q hq z)
  have hD : Continuous D :=
    continuous_id.sub ((continuous_maxMap s hs).comp (continuous_maxMap q hq))
  have hDr : ∀ b, D (toMax 𝕜 B b) ∈ Set.range I := fun b => by
    obtain ⟨a, ha⟩ := hlift (b - s (q b)) (by rw [map_sub, hsplit, sub_self])
    refine ⟨toMax 𝕜 J a, ?_⟩
    change toMax 𝕜 B (i a) = toMax 𝕜 B b - toMax 𝕜 B (s (q b))
    rw [ha, map_sub]
  have hmem : D x ∈ Set.range I :=
    (denseRange_toMax 𝕜 B).induction_on (p := fun z => D z ∈ Set.range I) x
      (hclosed.preimage hD) hDr
  have hDx : D x = x := by
    change x - maxMap s hs (maxMap q hq x) = x
    rw [hx, map_zero, sub_zero]
  rw [hDx] at hmem
  exact hmem

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J] [SMulCommClass 𝕜 B B]
  [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]

def maxSplitK (j : ℤ) : NonUnitalK 𝕜 (I := MaxCStar 𝕜 B) j ≃+
    NonUnitalK 𝕜 (I := MaxCStar 𝕜 J) j × NonUnitalK 𝕜 (I := MaxCStar 𝕜 Q) j :=
  splitNonUnitalK (maxMap i (fun a => (hi a).le)).toNonUnitalAlgHom
    (maxMap q hq).toNonUnitalAlgHom (maxMap s hs).toNonUnitalAlgHom
    (AddMonoidHomClass.isometry_of_norm (maxMap i (fun a => (hi a).le))
      (norm_maxMap_ideal hi hzero hlift F hF1 hF)).isEmbedding
    (continuous_maxMap q hq) (continuous_maxMap s hs) (maxMap_split hq hs hsplit)
    (maxMap_zero hi hq hzero) (maxMap_lift hi hq hs hsplit hzero hlift F hF1 hF) j

end Bost.Corollaries
