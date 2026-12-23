module

public import Bost.Amenable.HigsonKasparovDualDiracPaths


@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Λ" => hilbertLeft A hlinear hcocycle
local notation "E" => dualDiracTarget A hlinear hcocycle

local instance factCompressionLimit : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance CompressionLimitCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance CompressionLimitPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [CompleteSpace H] in
theorem tendsto_cfc_compressionElement_one (V : Ici (1:ℝ) → (M).adjointable)
    (hVs : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1)
    (hVl : ∀ x ∈ leftRange A hlinear hcocycle, Tendsto (fun t => V t*x) atTop (𝓝 x))
    (hVQ : Tendsto (fun t => V t*bottProjection (H:=H)-bottProjection (H:=H)*V t) atTop (𝓝 0))
    (hQm : bottProjection (H:=H)*bottProjection (H:=H)-bottProjection (H:=H) ∈
      leftRange A hlinear hcocycle)
    (s : Ici (1:ℝ) → Ici (1:ℝ))
    (hsd : Tendsto (fun t =>
      Λ (dualDiracMorphism H unitTime (bottDilationDefect (s t)))-
        V t*Λ (dualDiracMorphism H unitTime (bottDilationDefect (s t)))) atTop (𝓝 0))
    (f : C₀(openCube 1,ℂ)) :
    Tendsto (fun t => cfc (extendZero cubeCoordinate f)
        (compressionElement A hlinear hcocycle V s 1 t)-
      cfc (extendZero cubeCoordinate f) (V t)*bottProjection (H:=H)) atTop (𝓝 0) := by
  let Q := bottProjection (H:=H)
  have hQ : IsSelfAdjoint Q := bottProjection_selfAdjoint
  have hQn : ‖Q‖ ≤ 2 := norm_bottProjection_le A hlinear hcocycle
  let d : Ici (1:ℝ) → (M).adjointable := fun θ =>
    Λ (dualDiracMorphism H unitTime (bottDilationDefect θ))
  let Qs : Ici (1:ℝ) → (M).adjointable := dilatedProjection A hlinear hcocycle
  have hQs (θ) : IsSelfAdjoint (Qs θ) := dilatedProjection_selfAdjoint A hlinear hcocycle θ
  have hQsn (θ) : ‖Qs θ‖ ≤ 2 := norm_dilatedProjection_le A hlinear hcocycle θ
  let S := compressionRoot V
  have hS (r t) : IsSelfAdjoint (S r t) := isSelfAdjoint_cfc_complementRoot _
  have hSn (r t) : ‖S r t‖ ≤ 2 := norm_compressionRoot_le hVs hVn r t
  let W1 : I → Ici (1:ℝ) → (M).adjointable := compressionElement A hlinear hcocycle V s
  have hf := continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f
  have h01 : extendZero cubeCoordinate f 1 = 0 := by
    have h := extend_eq_zero cubeCoordinate f one_notMem_range_cubeCoordinate
    exact h
  have hds (θ) : IsSelfAdjoint (d θ) := by
    change star (d θ) = d θ
    change star (Λ (dualDiracMorphism H unitTime (bottDilationDefect θ))) = _
    rw [← map_star,← map_star,star_bottDilationDefect]
  have hdn (θ) : ‖d θ‖ ≤ 2 :=
    (NonUnitalStarAlgHom.norm_apply_le (Λ) _).trans
      ((norm_dualDiracMorphism_le H unitTime _).trans (norm_bottDilationDefect_le θ))
  have hX := tendsto_compression_zero hVs hVn (fun t => hds (s t)) (fun t => hdn (s t)) hsd
  have hdiff : Tendsto (fun t => (1-S 1 t*Qs (s t)*S 1 t)-(1-S 1 t*Q*S 1 t)) atTop (𝓝 0) := by
    have hS1 (t) : S 1 t = cfc complementRoot (V t) := by
      change cfc complementRoot ((((1:I):ℝ) : ℂ) • V t) = _
      rw [show ((((1:I):ℝ)) : ℂ) = 1 from Complex.ofReal_one,one_smul]
    have h := (hX.const_smul (1/2:ℂ)).neg
    rw [smul_zero,neg_zero] at h
    refine h.congr fun t => ?_
    have he : Qs (s t) = Q+(1/2:ℂ) • d (s t) := by
      have h := dilatedProjection_sub A hlinear hcocycle (s t)
      exact sub_eq_iff_eq_add'.mp h
    rw [hS1,he,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
    abel
  have hbn (t) (Y : (M).adjointable) (hY : ‖Y‖ ≤ 2) : ‖1-S 1 t*Y*S 1 t‖ ≤ 9 :=
    (norm_one_sub_compression_le (hSn 1 t) hY).trans_eq (by norm_num)
  have hsa (t) (Y : (M).adjointable) (hY : IsSelfAdjoint Y) :
      IsSelfAdjoint (1-S 1 t*Y*S 1 t) := by
    refine (IsSelfAdjoint.one _).sub ?_
    change star (S 1 t*Y*S 1 t) = _
    rw [star_mul,star_mul,(hS 1 t).star_eq,hY.star_eq,mul_assoc]
  have h₁ := tendsto_cfc_sub_cfc (R:=9) (by norm_num) (fun t => hsa t _ (hQs (s t)))
    (fun t => hsa t _ hQ) (fun t => hbn t _ (hQsn _)) (fun t => hbn t _ hQn) hdiff hf
  have h₂ : Tendsto (fun t => cfc (extendZero cubeCoordinate f) (1-S 1 t*Q*S 1 t)-
      cfc (extendZero cubeCoordinate f) (V t)*Q) atTop (𝓝 0) := by
    have h := tendsto_cfc_compression hVs hVn hQ hVQ (hVl _ hQm) hf
    refine h.congr fun t => ?_
    have hS1 : S 1 t = cfc complementRoot (V t) := by
      change cfc complementRoot ((((1:I):ℝ) : ℂ) • V t) = _
      rw [show ((((1:I):ℝ)) : ℂ) = 1 from Complex.ofReal_one,one_smul]
    rw [h01,zero_smul,add_zero,hS1]
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine h₃.congr fun t => ?_
  exact sub_add_sub_cancel _ _ _

end Bost.Amenable.HigsonKasparov
