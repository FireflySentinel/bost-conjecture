module
public import Bost.Criterion.Haar.MatrixFamily
public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public noncomputable section
open Topology Set ContinuousLinearMap
namespace Bost.Criterion.Haar.MatrixFamily
variable {𝕜 : Type} [RCLike 𝕜] {A B C D ι : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [CompleteSpace C]
  [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [CompleteSpace D]
  (F : MatrixFamily 𝕜 A B ι)
  (e : A →ₙₐ[𝕜] C) (f : B →ₙₐ[𝕜] D) (he : DenseRange e) (hf : DenseRange f)
  (hI : ∀ i j, ∃ K : ℝ, ∀ a, ‖f (F.includeEntry i j a)‖ ≤ K * ‖e a‖)
  (hE : ∀ i j, ∃ K : ℝ, ∀ b, ‖e (F.extract i j b)‖ ≤ K * ‖f b‖)


def completionInclude (i j : ι) : C →L[𝕜] D :=
  ((f : B →ₗ[𝕜] D).comp (F.includeEntry i j).toLinearMap).extendOfNorm (e : A →ₗ[𝕜] C)

def completionExtract (i j : ι) : D →L[𝕜] C :=
  ((e : A →ₗ[𝕜] C).comp (F.extract i j).toLinearMap).extendOfNorm (f : B →ₗ[𝕜] D)

include he hI in
omit [CompleteSpace C] in
theorem completionInclude_apply (i j : ι) (a : A) :
    F.completionInclude e f i j (e a) = f (F.includeEntry i j a) :=
  LinearMap.extendOfNorm_eq he (hI i j) a

include hf hE in
omit [CompleteSpace D] in
theorem completionExtract_apply (i j : ι) (b : B) :
    F.completionExtract e f i j (f b) = e (F.extract i j b) :=
  LinearMap.extendOfNorm_eq hf (hE i j) b

def completionFamily : MatrixFamily 𝕜 C D ι where
  includeEntry := F.completionInclude e f
  extract := F.completionExtract e f
  mul i j l x y := by
    refine he.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq
        (Continuous.mul ((F.completionInclude e f i j).continuous.comp continuous_fst)
          ((F.completionInclude e f j l).continuous.comp continuous_snd))
        ((F.completionInclude e f i l).continuous.comp (continuous_fst.mul continuous_snd))
    · intro a b
      rw [F.completionInclude_apply e f he hI,F.completionInclude_apply e f he hI,
        ← map_mul,← map_mul e,F.completionInclude_apply e f he hI,F.mul]
  orthogonal i j k l x y h := by
    refine he.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq
        (Continuous.mul ((F.completionInclude e f i j).continuous.comp continuous_fst)
          ((F.completionInclude e f k l).continuous.comp continuous_snd)) continuous_const
    · intro a b
      rw [F.completionInclude_apply e f he hI,F.completionInclude_apply e f he hI,
        ← map_mul,F.orthogonal _ _ _ _ _ _ h,map_zero]
  extract_entry i j x := by
    refine he.induction_on x ?_ ?_
    · exact isClosed_eq ((F.completionExtract e f i j).continuous.comp
        (F.completionInclude e f i j).continuous) continuous_id
    · intro a
      rw [F.completionInclude_apply e f he hI,F.completionExtract_apply e f hf hE,F.extract_entry]
  extract_other i j k l x h := by
    refine he.induction_on x ?_ ?_
    · exact isClosed_eq ((F.completionExtract e f i j).continuous.comp
        (F.completionInclude e f k l).continuous) continuous_const
    · intro a
      rw [F.completionInclude_apply e f he hI,F.completionExtract_apply e f hf hE,F.extract_other _ _ _ _ _ h,map_zero]

include he hf hI hE in
theorem completionFamily_spans (hcont : Continuous f) (hF : F.Spans) :
    (F.completionFamily e f he hf hI hE).Spans := by
  let Q := F.completionFamily e f he hf hI hE
  let S := Submodule.span 𝕜 Q.coordinates
  have hmaps : Submodule.span 𝕜 F.coordinates ≤ S.topologicalClosure.comap (f : B →ₗ[𝕜] D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,a,rfl⟩
    apply S.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨i,j,e a,?_⟩
    exact F.completionInclude_apply e f he hI i j a
  have hmem (b : B) : f b ∈ S.topologicalClosure :=
    closure_minimal (fun _ h => hmaps h) (S.isClosed_topologicalClosure.preimage hcont) (hF b)
  intro d
  change d ∈ closure (S : Set D)
  rw [← Submodule.topologicalClosure_coe]
  exact closure_minimal (range_subset_iff.mpr hmem) S.isClosed_topologicalClosure (hf d)

end Bost.Criterion.Haar.MatrixFamily
