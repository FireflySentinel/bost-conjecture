module
public import Bost.KK.BottScalarCycle
public import Bost.KK.RealCStar.Adjointable
public import Bost.KK.Relations
public import Mathlib.Analysis.InnerProductSpace.Positive
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap CategoryTheory TopologicalSpace
namespace Bost.KK.BottScalarCycle
open Analytic Statement Criterion Criterion.Universal BottTensor Factorization.Kernel
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G) (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
set_option backward.isDefEq.respectTransparency false

local notation "A" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩
local instance : Fact (IsCStar 𝕜 𝕜) := ⟨scalar_isCStar⟩
local instance : StarRing (scalarModule (𝕜:=𝕜) H).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (scalarModule H)
local instance : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

theorem positive_factor (T : H →L[𝕜] H) (hT : T.IsPositive) :
    ∃ S : H →L[𝕜] H, T = star S * S := by
  let U := scalarAdjHom H T
  have hu : IsSelfAdjoint U := by
    change star (scalarAdjHom H T) = scalarAdjHom H T
    rw [← map_star,hT.isSelfAdjoint.star_eq]
  have hinner (x : H) : RealCStar.IsPos ((scalarModule (𝕜:=𝕜) H).inner x (U.val x)) := by
    change RealCStar.IsPos ⟪x,T x⟫_𝕜
    rcases (RCLike.nonneg_iff_exists_ofReal.mp (hT.inner_nonneg_right x)) with ⟨r,hr,he⟩
    refine ⟨(Real.sqrt r : 𝕜),?_⟩
    rw [← he,RCLike.star_def,RCLike.conj_ofReal,← RCLike.ofReal_mul,Real.mul_self_sqrt hr]
  obtain ⟨S,hS⟩ := (RealCStar.adjointable_isPos_iff_inner (scalarModule (𝕜:=𝕜) H) U hu).2 hinner
  refine ⟨S.val,?_⟩
  have hstar : (star S).val = star S.val := by
    have hs : (scalarAdjHom H S.val) = S := Subtype.ext rfl
    rw [← hs,← map_star]
    rfl
  exact (congrArg Subtype.val hS).trans (by change (star S).val * S.val = _; rw [hstar])

theorem amp_positive_sandwich (T : H →L[𝕜] H) (hT : T.IsPositive) (a : A) :
    KasparovCycle.IsPositiveOperator («M» := (L))
      ((repBase X H a).val * (matrixAmp X H T).val * (repBase X H (star a)).val) := by
  obtain ⟨S,rfl⟩ := positive_factor H T hT
  let V : (L).adjointable := matrixAmp X H S * repBase X H (star a)
  have he : (repBase X H a).val * (matrixAmp X H (star S * S)).val * (repBase X H (star a)).val =
      (star V * V).val := by
    change (repBase X H a * ampHom X H (star S*S) * repBase X H (star a)).val = _
    congr 1
    rw [map_mul,map_star]
    change _ = star (ampHom X H S * repBase X H (star a)) * (ampHom X H S * repBase X H (star a))
    have hs : star (repBase X H (star a)) = repBase X H a := by
      rw [← map_star (repBase X H),star_star]
    rw [star_mul,hs]
    simp only [mul_assoc]
  rw [he]
  intro x
  rw [RealCStar.inner_mul_star_self L V x]
  exact (L).inner_positive _
  
theorem amp_compact_sandwich (T : H →L[𝕜] H) (hT : IsCompactOperator T) (a : A) :
    (repBase X H a).val * (matrixAmp X H T).val * (repBase X H (star a)).val ∈ (L).compactOperators := by
  rw [mul_assoc]
  apply (L).adjointable_mul_mem_compact (repBase X H a)
  change (scalarAmpCLM' H A M T).val * (coeffAmp H A M (fullLeftHom X (star a))).val ∈ _
  apply scalarCoeffAmpCompact H A M
  · exact compactOperator_mem_scalar H _ hT
  · exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 (star a))

set_option backward.isDefEq.respectTransparency true in
theorem amp_positive_mod_compact (P F K : H →L[𝕜] H) (hK : IsCompactOperator K)
    (hpos : (P*F+F*P+K).IsPositive) (a : A) :
    ∃ k ∈ (L).compactOperators, KasparovCycle.IsPositiveOperator («M» := (L))
      (representation X H a * ((matrixAmp X H P).val * (matrixAmp X H F).val +
        (matrixAmp X H F).val * (matrixAmp X H P).val) * representation X H (star a)+k) := by
  let U := repBase X H a
  let V := repBase X H (star a)
  let Φ := ampHom X H
  let k := U.val * (Φ K).val * V.val
  have hk : k ∈ (L).compactOperators := amp_compact_sandwich X H K hK a
  refine ⟨k,hk,?_⟩
  have he : U*(Φ P*Φ F+Φ F*Φ P)*V+U*Φ K*V=U*Φ (P*F+F*P+K)*V := by
    rw [map_add,map_add,map_mul,map_mul]
    simp only [mul_add,add_mul]
  have hv := congrArg Subtype.val he
  change KasparovCycle.IsPositiveOperator («M» := (L)) ((U*(Φ P*Φ F+Φ F*Φ P)*V+U*Φ K*V).val)
  rw [hv]
  exact amp_positive_sandwich X H _ hpos a
end Bost.KK.BottScalarCycle
