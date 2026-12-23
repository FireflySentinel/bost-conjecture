module

public import Bost.Almost.NormalizedGraphDifferentialCycle
public import Bost.Almost.SimilarityFredholmHomotopy
public import Bost.Almost.CorrectedHodgeGrading

@[expose] public noncomputable section

open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval InnerProductSpace

namespace Bost.Lafforgue.Dirac

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
def scaleContinuousEquiv (c : ℂ) (hc : c≠0) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℂ E) (c⁻¹ • ContinuousLinearMap.id ℂ E)
    (fun x => by change c⁻¹ • (c • x)=x; rw [inv_smul_smul₀ hc])
    (fun x => by change c • (c⁻¹ • x)=x; rw [smul_inv_smul₀ hc])


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (DL DR : NormalizedGraphData (E:=E) (G:=G))

local notation "c" => ((hilbertPairWeightBound (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)))⁻¹ : ℝ)

def graphAmbientLeft (S : E≃L[ℂ] E) : Conj E≃L[ℂ] Conj E :=
  Conj.mapEquiv ((dualContinuousEquiv S).symm.trans (scaleContinuousEquiv (c:ℂ) (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hilbertPairWeightBound_pos (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K))).ne'))))

omit [IsTopologicalGroup G] in
theorem graphAmbientLeft_apply (S : E≃L[ℂ] E) (x : Conj E) :
    Conj.ofConj (graphAmbientLeft DL DR S x)=(c:ℂ) • (dualContinuousEquiv S).symm (Conj.ofConj x) := rfl

omit [IsTopologicalGroup G] in
theorem graphAmbientPairing (S : E≃L[ℂ] E) (x : Conj E) (y : E) :
    ⟪Conj.ofConj (graphAmbientLeft DL DR S x),S.symm y⟫_ℂ=normalizedPairing DL DR 1 x y := by
  rw [graphAmbientLeft_apply,inner_smul_left,Complex.conj_ofReal,← Complex.real_smul,normalizedPairing_formula]
  have hw (T : E→L[ℂ] E) : graphWeightInterp T 1=1 := by
    unfold graphWeightInterp
    simp
  simp only [hw,_root_.one_apply_eq_self]
  congr 1
  have h := dualContinuousEquiv_inner S (S.symm y) ((dualContinuousEquiv S).symm (Conj.ofConj x))
  rw [S.apply_symm_apply,(dualContinuousEquiv S).apply_symm_apply] at h
  have h' := congrArg (starRingEnd ℂ) h
  rw [inner_conj_symm,inner_conj_symm] at h'
  exact h'.symm

variable (U : G → E ≃ₗᵢ[ℂ] E) (hU₁ : ∀ x, U 1 x=x) (hU₂ : ∀ g h x, U (g*h) x=U g (U h x))
    (Γ F : E→L[ℂ] E)
    (hΓ : IsSelfAdjoint Γ) (hF : IsSelfAdjoint F) (hΓsq : Γ*Γ=1)
    (hodd : F*Γ= -(Γ*F)) (hΓG : ∀ g, scalarFredholmTranslate U g Γ=Γ)
    (hFsq : IsCompactOperator (↑(F*F-1) : E→E))
    (hFG : ∀ g, IsCompactOperator (↑(scalarFredholmTranslate U g F-F) : E→E))
    (hFC : Continuous fun g => scalarFredholmTranslate U g F)
    (hStrong : ∀ x, Continuous fun g => U g x) (hCount : (scalarFredholmModule (H:=E)).CountablyGenerated)
    (len : ContinuousLength G)

local instance : (IsometricAction.trivial : IsometricAction ℂ G ℂ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance : ContractiveApproxUnit ℂ := ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)

local notation "ρ" => scalarLinearRep U hU₁ hU₂
local notation "x" => iota len (continuousScalarFredholmCycle U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount)

variable (A : E→L[ℂ] E) (hA : ‖A‖<1) (n : ℕ)
    (hΓA : Commute A Γ)
    (hAK : ∀ g, IsCompactOperator (unitaryTranslateDefect (scalarLinearRep U hU₁ hU₂) A g))
    (hAC : Continuous (unitaryTranslateDefect (scalarLinearRep U hU₁ hU₂) A))

local notation "T" => similarityUnitOp F A hA n 1
local notation "P" => similarityFredholmPath U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC
local notation "y" => BanachCycle.OpPath.fiber P 1

variable (S : E≃L[ℂ] E)
    (hS : S.toContinuousLinearMap=(smallSimilarity A hA n 1).val)
    (hSinv : S.symm.toContinuousLinearMap=((smallSimilarity A hA n 1)⁻¹).val)

include hS hΓA in
theorem graphAmbientGrading : Commute S.toContinuousLinearMap Γ := by
  rw [hS]
  exact smallSimilarity_commute Γ A hA n hΓA 1

include hS hSinv in
theorem graphAmbientOp : T=S.symm.toContinuousLinearMap*F*S.toContinuousLinearMap := by
  rw [similarityUnitOp,hS,hSinv]

variable (hDL : DL.ambientAction=transportedLinearRep (dualContinuousEquiv S) (scalarLinearRep U hU₁ hU₂))
    (hDR : DR.ambientAction=transportedLinearRep S (scalarLinearRep U hU₁ hU₂))
    (hFL : DL.F=F) (hFR : DR.F=F)

include hDL in
omit [IsTopologicalGroup G] in
theorem graphAmbientLeftGroup (g : G) (z : Conj E) :
    graphAmbientLeft DL DR S (Conj.map (DL.interpolatedOp 1 g) z)=(y).cov.group.leftAction.action g (graphAmbientLeft DL DR S z) := by
  change graphAmbientLeft DL DR S (Conj.map (DL.interpolatedOp 1 g) z)=Conj.map (ρ g) (graphAmbientLeft DL DR S z)
  apply (show Function.Injective (Conj.ofConj : Conj E→E) from fun _ _ h => h)
  rw [graphAmbientLeft_apply,Conj.ofConj_map,DL.interpolatedOp_one,hDL,transportedLinearRep_apply,
    (dualContinuousEquiv S).symm_apply_apply,Conj.ofConj_map,graphAmbientLeft_apply,map_smul]

include hDR in
omit [IsTopologicalGroup G] in
theorem graphAmbientRightGroup (g : G) (w : E) :
    S.symm (DR.interpolatedOp 1 g w)=(y).cov.group.rightAction.action g (S.symm w) := by
  change S.symm (DR.interpolatedOp 1 g w)=ρ g (S.symm w)
  rw [DR.interpolatedOp_one,hDR,transportedLinearRep_apply,S.symm_apply_apply]

include hS in
omit [IsTopologicalGroup G] in
theorem graphAmbientLeftGrade (z : Conj E) :
    graphAmbientLeft DL DR S (Conj.map Γ z)=(y).grading.1 (graphAmbientLeft DL DR S z) := by
  change graphAmbientLeft DL DR S (Conj.map Γ z)=(scalarHilbertPairOp Γ).1 (graphAmbientLeft DL DR S z)
  rw [scalarHilbertPairOp_left,hΓ.star_eq]
  apply (show Function.Injective (Conj.ofConj : Conj E→E) from fun _ _ h => h)
  rw [graphAmbientLeft_apply,Conj.ofConj_map]
  refine Eq.trans ?_ (Conj.ofConj_map _ _).symm
  rw [graphAmbientLeft_apply,map_smul]
  congr 1
  have h := correctionInverse_commute_grading (dualContinuousEquiv S) Γ
    (dualCorrection_commute_grading S Γ (graphAmbientGrading Γ A hA n hΓA S hS) hΓ)
  exact congrArg (fun f : E→L[ℂ] E => f (Conj.ofConj z)) h.eq

include hS in
omit [IsTopologicalGroup G] in
theorem graphAmbientRightGrade (w : E) : S.symm (Γ w)=(y).grading.2 (S.symm w) :=
  congrArg (fun f : E→L[ℂ] E => f w) (correctionInverse_commute_grading S Γ (graphAmbientGrading Γ A hA n hΓA S hS)).eq

include hS hSinv hFL in
omit [IsTopologicalGroup G] in
theorem graphAmbientLeftOp (z : Conj E) :
    graphAmbientLeft DL DR S (Conj.map DL.F z)=(y).op.1 (graphAmbientLeft DL DR S z) := by
  change graphAmbientLeft DL DR S (Conj.map DL.F z)=(scalarHilbertPairOp T).1 (graphAmbientLeft DL DR S z)
  rw [scalarHilbertPairOp_left,hFL,graphAmbientOp F A hA n S hS hSinv]
  apply (show Function.Injective (Conj.ofConj : Conj E→E) from fun _ _ h => h)
  rw [graphAmbientLeft_apply,Conj.ofConj_map]
  refine Eq.trans ?_ (Conj.ofConj_map _ _).symm
  rw [graphAmbientLeft_apply,map_smul]
  congr 1
  change star S.toContinuousLinearMap (F (Conj.ofConj z))=
    star (S.symm.toContinuousLinearMap*F*S.toContinuousLinearMap) (star S.toContinuousLinearMap (Conj.ofConj z))
  rw [star_mul,star_mul,hF.star_eq]
  have he : star S.symm.toContinuousLinearMap*star S.toContinuousLinearMap=1 := by
    rw [← star_mul,show S.toContinuousLinearMap*S.symm.toContinuousLinearMap=1 from ContinuousLinearMap.ext S.apply_symm_apply,star_one]
  have hf : (star S.toContinuousLinearMap*(F*star S.symm.toContinuousLinearMap))*star S.toContinuousLinearMap=
      star S.toContinuousLinearMap*F := by
    rw [mul_assoc,mul_assoc F,he,mul_one]
  exact congrArg (fun f : E→L[ℂ] E => f (Conj.ofConj z)) hf.symm

include hS hSinv hFR in
omit [IsTopologicalGroup G] in
theorem graphAmbientRightOp (w : E) : S.symm (DR.F w)=(y).op.2 (S.symm w) := by
  change S.symm (DR.F w)=T (S.symm w)
  rw [hFR,graphAmbientOp F A hA n S hS hSinv]
  change S.symm (F w)=S.symm (F (S (S.symm w)))
  rw [S.apply_symm_apply]

variable (hproper : ∀ r : ℝ, IsCompact {g : G | len g≤r})
    (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)

variable (hΓpair : ∀ t : I, star Γ*(hilbertPairWeight ((DL.K+DL.W*(1-DL.K))) ((DR.K+DR.W*(1-DR.K))) t)=(hilbertPairWeight ((DL.K+DL.W*(1-DL.K))) ((DR.K+DR.W*(1-DR.K))) t)*Γ)
    (hΓgL : ∀ t g, DL.interpolatedOp t g*Γ*DL.interpolatedOp t g⁻¹=Γ)
    (hΓgR : ∀ t g, DR.interpolatedOp t g*Γ*DR.interpolatedOp t g⁻¹=Γ)
    (hoddL : DL.F*Γ= -(Γ*DL.F)) (hoddR : Γ*DR.F= -(DR.F*Γ))
    (hW : Commute ((DL.K+DL.W*(1-DL.K))) ((DR.K+DR.W*(1-DR.K)))) (hFpair : ∀ t : I, star DL.F*(hilbertPairWeight ((DL.K+DL.W*(1-DL.K))) ((DR.K+DR.W*(1-DR.K))) t)=(hilbertPairWeight ((DL.K+DL.W*(1-DL.K))) ((DR.K+DR.W*(1-DR.K))) t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E))

local notation "X" t => normalizedGraphFiberCycle DL DR len hproper hD Γ Γ hΓpair hΓsq hΓsq hΓgL hΓgR hoddL hoddR hW hFpair hKL hKR t

include hS hSinv hDL hDR hFL hFR in
def graphAmbientEndpointIso : (X 1).Iso y :=
  normalizedGraphFiberIso DL DR len hproper hD Γ Γ hΓpair hΓsq hΓsq hΓgL hΓgR hoddL hoddR hW hFpair hKL hKR 1 y
    (graphAmbientLeft DL DR S) S.symm
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (graphAmbientPairing DL DR S)
    (graphAmbientLeftGroup DL DR U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC S hDL)
    (graphAmbientRightGroup DR U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC S hDR)
    (graphAmbientLeftGrade DL DR U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC S hS)
    (graphAmbientRightGrade U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC S hS)
    (graphAmbientLeftOp DL DR U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC S hS hSinv hFL)
    (graphAmbientRightOp DR U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC S hS hSinv hFR)

include hΓA hAK hAC hS hSinv hDL hDR hFL hFR in
theorem graphAmbientEndpoint_toKK : (X 1).toKK=(x).toKK := by
  have hi := BanachCycle.toKK_eq_of_iso
    (graphAmbientEndpointIso DL DR U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC S hS hSinv hDL hDR hFL hFR hproper hD hΓpair hΓgL hΓgR hoddL hoddR hW hFpair hKL hKR)
  exact hi.trans (similarityFredholmPath_toKK U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC)

end Bost.Lafforgue.Dirac
