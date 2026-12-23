module

public import Bost.Almost.SimilarityUnits
public import Bost.Almost.ScalarOperatorHomotopy
public import Bost.Almost.UnitaryCorrectionCompact
public import Bost.Almost.ScalarHilbertFredholm
public import Bost.Lafforgue.Banach.Iota

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : G→* (E→L[ℂ] E)) (F : E→L[ℂ] E) (A : E→L[ℂ] E) (hA : ‖A‖<1) (n : ℕ)

local notation "R" => (E→L[ℂ] E)
local notation "S" t => smallSimilarity A hA n t

def similarityUnitOp (t : I) : R := ((S t)⁻¹).val*F*(S t).val

theorem similarityUnitOp_continuous : Continuous (similarityUnitOp F A hA n) :=
  ((continuous_smallSimilarity_inv A hA n).mul continuous_const).mul (continuous_smallSimilarity_val A hA n)

theorem similarityUnitOp_zero : similarityUnitOp F A hA n 0=F := by
  rw [similarityUnitOp,smallSimilarity_zero,inv_one,Units.val_one,one_mul,mul_one]

theorem similarityUnitOp_square (t : I) : similarityUnitOp F A hA n t*similarityUnitOp F A hA n t-1 =
    ((S t)⁻¹).val*(F*F-1)*(S t).val := by
  let V := ((S t)⁻¹).val
  let W := (S t).val
  have h : W*V=1 := (S t).mul_inv
  have h' : V*W=1 := (S t).inv_mul
  change (V*F*W)*(V*F*W)-1=V*(F*F-1)*W
  calc
    _ = V*F*(W*V)*F*W-1 := by noncomm_ring
    _ = V*F*F*W-1 := by rw [h,mul_one]
    _ = V*(F*F-1)*W := by rw [mul_sub,mul_one,sub_mul,h']; noncomm_ring

theorem similarityUnitOp_square_compact (hF : IsCompactOperator (↑(F*F-1) : E→E)) (t : I) :
    IsCompactOperator (↑(similarityUnitOp F A hA n t*similarityUnitOp F A hA n t-1) : E→E) := by
  rw [similarityUnitOp_square]
  exact isCompactOperator_mul_right (isCompactOperator_mul_left _ hF) _

variable (hK : ∀ g, IsCompactOperator (unitaryTranslateDefect U A g)) (hC : Continuous (unitaryTranslateDefect U A))
    (hFK : ∀ g, IsCompactOperator (unitaryTranslateDefect U F g)) (hFC : Continuous (unitaryTranslateDefect U F))

def conjugationOp (g : G) (T : R) : R := U g*T*U g⁻¹

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugationOp_eq (g : G) (T : R) : conjugationOp U g T = T-unitaryTranslateDefect U T g := by
  unfold unitaryTranslateDefect conjugationOp
  abel

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugationOp_mul (g : G) (T V : R) : conjugationOp U g (T*V)=conjugationOp U g T*conjugationOp U g V := by
  have h : U g⁻¹*U g=1 := by rw [← map_mul,inv_mul_cancel,map_one]
  unfold conjugationOp
  calc
    _ = U g*T*(U g⁻¹*U g)*V*U g⁻¹ := by rw [h,mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugationOp_one (g : G) : conjugationOp U g 1=1 := by unfold conjugationOp; rw [mul_one,← map_mul,mul_inv_cancel,map_one]

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugationOp_add (g : G) (T V : R) : conjugationOp U g (T+V)=conjugationOp U g T+conjugationOp U g V := by
  unfold conjugationOp
  noncomm_ring

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugationOp_smul (g : G) (t : ℝ) (T : R) : conjugationOp U g (t • T)=t • conjugationOp U g T := by
  unfold conjugationOp
  rw [mul_smul_comm,smul_mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugationOp_similarity (t : I) (g : G) : conjugationOp U g (S t).val=(1+t.val • conjugationOp U g A)^n := by
  rw [smallSimilarity_val]
  induction n with
  | zero => rw [pow_zero,pow_zero,conjugationOp_one]
  | succ n ih => rw [pow_succ,pow_succ,conjugationOp_mul,ih,conjugationOp_add,conjugationOp_one,conjugationOp_smul]

include hC in
omit [IsTopologicalGroup G] in
theorem conjugationOp_similarity_continuous : Continuous fun z : I×G => conjugationOp U z.2 (S z.1).val := by
  have h : Continuous fun z : I×G => A-unitaryTranslateDefect U A z.2 := (continuous_const.sub hC).comp continuous_snd
  have he : Continuous fun z : I×G => (1+z.1.val • (A-unitaryTranslateDefect U A z.2))^n :=
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul h)).pow n
  exact he.congr fun z => by rw [conjugationOp_similarity,conjugationOp_eq]

end Bost.Lafforgue.Dirac
