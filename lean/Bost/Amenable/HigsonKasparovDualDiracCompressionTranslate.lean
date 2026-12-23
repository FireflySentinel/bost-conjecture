module

public import Bost.Amenable.HigsonKasparovDualDiracPaths

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

private theorem norm_map_compression_sub_le {K B : Type*} [CStarAlgebra B] (τ : K → B →⋆ₐ[ℂ] B)
    (hτn : ∀ (k : K) (b : B), ‖τ k b‖ = ‖b‖) (k : K) (v Q : B) (r : I)
    (ha : IsSelfAdjoint (((r:ℝ) : ℂ) • v)) (han : ‖((r:ℝ) : ℂ) • v‖ ≤ 1)
    (hSn : ‖cfc complementRoot (((r:ℝ) : ℂ) • v)‖ ≤ 2) (hQn : ‖Q‖ ≤ 2) {δ ε₁ ε₂ : ℝ}
    (hm : ∀ a b : B, IsSelfAdjoint a → IsSelfAdjoint b → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖a-b‖ ≤ δ → ‖cfc complementRoot a-cfc complementRoot b‖ ≤ ε₁)
    (hV : ‖τ k v-v‖ ≤ δ) (hQ : ‖τ k Q-Q‖ ≤ ε₂) :
    ‖τ k (1-cfc complementRoot (((r:ℝ) : ℂ) • v)*Q*cfc complementRoot (((r:ℝ) : ℂ) • v))-
      (1-cfc complementRoot (((r:ℝ) : ℂ) • v)*Q*cfc complementRoot (((r:ℝ) : ℂ) • v))‖ ≤ 8*ε₁+4*ε₂ := by
  let a := ((r:ℝ) : ℂ) • v
  let S := cfc complementRoot a
  have h₁ : τ k S = cfc complementRoot (τ k a) :=
    translate_cfc_star τ hτn k ha continuous_complementRoot
  have h₂ : ‖τ k S-S‖ ≤ ε₁ := by
    rw [h₁]
    refine hm _ _ (ha.map (τ k)) ha ((hτn k a).trans_le han) han ?_
    rw [map_smul,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg r.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) r.property.2).trans hV
  have h₃ : τ k (1-S*Q*S) = 1-τ k S*τ k Q*τ k S := by
    rw [map_sub,map_one,map_mul,map_mul]
  change ‖τ k (1-S*Q*S)-(1-S*Q*S)‖ ≤ _
  rw [h₃]
  refine (norm_compression_sub_le hSn ((hτn k _).trans_le hSn) hQn ((hτn k _).trans_le hQn)).trans ?_
  linarith

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Λ" => hilbertLeft A hlinear hcocycle
local notation "E" => dualDiracTarget A hlinear hcocycle

local instance factCompressionTranslate : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance CompressionTranslateCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance CompressionTranslatePreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [CompleteSpace H] in
theorem norm_translate_compressionElement_sub_le (V : Ici (1:ℝ) → (M).adjointable)
    (hVs : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1) (s : Ici (1:ℝ) → Ici (1:ℝ))
    (g : G) (r : I) (t : Ici (1:ℝ)) {δ ε₁ ε₂ : ℝ}
    (hm : ∀ a b : (M).adjointable, IsSelfAdjoint a → IsSelfAdjoint b → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖a-b‖ ≤ δ → ‖cfc complementRoot a-cfc complementRoot b‖ ≤ ε₁)
    (hV : ‖translateStar A g (V t)-V t‖ ≤ δ)
    (hQ : ‖translateStar A g (dilatedProjection A hlinear hcocycle (s t))-
      dilatedProjection A hlinear hcocycle (s t)‖ ≤ ε₂) :
    ‖translateStar A g (compressionElement A hlinear hcocycle V s r t)-
      compressionElement A hlinear hcocycle V s r t‖ ≤ 8*ε₁+4*ε₂ := by
  exact norm_map_compression_sub_le (translateStar A) (norm_translate A) g (V t)
    (dilatedProjection A hlinear hcocycle (s t)) r (isSelfAdjoint_scaledUnit hVs r t)
    (norm_scaledUnit_le hVn r t) (norm_compressionRoot_le hVs hVn r t)
    (norm_dilatedProjection_le A hlinear hcocycle (s t)) hm hV hQ

end Bost.Amenable.HigsonKasparov
