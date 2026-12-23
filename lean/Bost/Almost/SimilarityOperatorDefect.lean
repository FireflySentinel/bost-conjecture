module

public import Bost.Almost.SimilarityOperatorPath

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : G→* (E→L[ℂ] E)) (F A : E→L[ℂ] E) (hA : ‖A‖<1) (n : ℕ)

local notation "R" => (E→L[ℂ] E)
local notation "S" t => smallSimilarity A hA n t

variable (hK : ∀ g, IsCompactOperator (unitaryTranslateDefect U A g)) (hC : Continuous (unitaryTranslateDefect U A))
    (hFK : ∀ g, IsCompactOperator (unitaryTranslateDefect U F g)) (hFC : Continuous (unitaryTranslateDefect U F))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hK in
theorem similarity_conjugation_difference_compact (t : I) (g : G) :
    IsCompactOperator (conjugationOp U g (S t).val-(S t).val) := by
  rw [conjugationOp_similarity,smallSimilarity_val]
  let B := 1+t.val • conjugationOp U g A
  let C := 1+t.val • A
  have hbc : B-C= -(t.val • unitaryTranslateDefect U A g) := by
    unfold B C
    rw [conjugationOp_eq,smul_sub]
    abel
  have hc : IsCompactOperator (B-C) := hbc.symm ▸ ((hK g).smul (t.val:ℂ)).neg
  change IsCompactOperator (B^n-C^n)
  induction n with
  | zero => rw [pow_zero,pow_zero,sub_self]; exact isCompactOperator_zero
  | succ n ih =>
    rw [pow_succ,pow_succ,show B^n*B-C^n*C=(B^n-C^n)*B+C^n*(B-C) by noncomm_ring]
    exact (isCompactOperator_mul_right ih B).add (isCompactOperator_mul_left _ hc)

def conjugationUnit (g : G) (v : Rˣ) : Rˣ where
  val := conjugationOp U g v.val
  inv := conjugationOp U g v⁻¹.val
  val_inv := by rw [← conjugationOp_mul,v.mul_inv,conjugationOp_one]
  inv_val := by rw [← conjugationOp_mul,v.inv_mul,conjugationOp_one]

include hC in
omit [IsTopologicalGroup G] in
theorem continuous_conjugationSimilarityUnit : Continuous fun z : I×G => conjugationUnit U z.2 (S z.1) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact conjugationOp_similarity_continuous U A hA n hC

include hC in
omit [IsTopologicalGroup G] in
theorem continuous_conjugationSimilarityInv : Continuous fun z : I×G => conjugationOp U z.2 (S z.1)⁻¹.val :=
  Units.continuous_val.comp (continuous_conjugationSimilarityUnit U A hA n hC).inv

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hK in
theorem similarity_conjugation_inv_difference_compact (t : I) (g : G) :
    IsCompactOperator (conjugationOp U g (S t)⁻¹.val-(S t)⁻¹.val) := by
  let W := conjugationUnit U g (S t)
  let V := (S t)
  have h : (W⁻¹.val: R)-V⁻¹.val = -(W⁻¹.val*(W.val-V.val)*V⁻¹.val) := by
    rw [mul_sub,W.inv_mul,sub_mul,one_mul,mul_assoc W⁻¹.val _ V⁻¹.val,V.mul_inv,mul_one,neg_sub]
  change IsCompactOperator (W⁻¹.val-V⁻¹.val)
  rw [h]
  exact (isCompactOperator_mul_right (isCompactOperator_mul_left _ (similarity_conjugation_difference_compact U A hA n hK t g)) _).neg

def similarityUnitOp_translateDefect (z : I×G) : R := conjugationOp U z.2 (similarityUnitOp F A hA n z.1)-similarityUnitOp F A hA n z.1

include hC hFC in
omit [IsTopologicalGroup G] in
theorem similarityUnitOp_translateDefect_continuous : Continuous (similarityUnitOp_translateDefect U F A hA n) := by
  have h : Continuous fun z : I×G => conjugationOp U z.2 F := ((continuous_const.sub hFC).comp continuous_snd).congr fun z => (conjugationOp_eq U z.2 F).symm
  have h' := ((continuous_conjugationSimilarityInv U A hA n hC).mul h).mul (conjugationOp_similarity_continuous U A hA n hC)
  refine (h'.sub ((similarityUnitOp_continuous F A hA n).comp continuous_fst)).congr fun z => ?_
  rw [similarityUnitOp_translateDefect,similarityUnitOp,conjugationOp_mul,conjugationOp_mul]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hK hFK in
theorem similarityUnitOp_translateDefect_compact (t : I) (g : G) : IsCompactOperator (similarityUnitOp_translateDefect U F A hA n (t,g)) := by
  let W := (S t)
  let C := conjugationUnit U g W
  have hF : IsCompactOperator (conjugationOp U g F-F) := by rw [conjugationOp_eq,show F-unitaryTranslateDefect U F g-F= -unitaryTranslateDefect U F g by abel]; exact (hFK g).neg
  rw [similarityUnitOp_translateDefect,similarityUnitOp,conjugationOp_mul,conjugationOp_mul]
  change IsCompactOperator (C⁻¹.val*conjugationOp U g F*C.val-W⁻¹.val*F*W.val)
  have he : C⁻¹.val*conjugationOp U g F*C.val-W⁻¹.val*F*W.val =
      (C⁻¹.val-W⁻¹.val)*conjugationOp U g F*C.val+W⁻¹.val*(conjugationOp U g F-F)*C.val+W⁻¹.val*F*(C.val-W.val) := by noncomm_ring
  rw [he]
  exact ((isCompactOperator_mul_right (isCompactOperator_mul_right (similarity_conjugation_inv_difference_compact U A hA n hK t g) _) _).add
    (isCompactOperator_mul_right (isCompactOperator_mul_left _ hF) _)).add
    (isCompactOperator_mul_left _ (similarity_conjugation_difference_compact U A hA n hK t g))

end Bost.Lafforgue.Dirac
