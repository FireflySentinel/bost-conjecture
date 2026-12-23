module

public import Bost.Almost.SimilarityOperatorDefect
public import Bost.Almost.ScalarHilbertPairOp
public import Bost.Criterion.Haar.Objects

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

set_option backward.isDefEq.respectTransparency false

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G]
    (U : G → E ≃ₗᵢ[ℂ] E) (hU₁ : ∀ x, U 1 x=x) (hU₂ : ∀ g h x, U (g*h) x=U g (U h x))

local instance : (IsometricAction.trivial : IsometricAction ℂ G ℂ).PreservesStar := ⟨fun _ _ => rfl⟩
local instance : ContractiveApproxUnit ℂ := ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)

def scalarLinearRep : G→* (E→L[ℂ] E) where
  toFun g := (U g).toLinearIsometry.toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext hU₁
  map_mul' g h := ContinuousLinearMap.ext (hU₂ g h)

variable (Γ F : E→L[ℂ] E)
    (hΓ : IsSelfAdjoint Γ) (hF : IsSelfAdjoint F) (hΓsq : Γ*Γ=1)
    (hodd : F*Γ= -(Γ*F)) (hΓG : ∀ g, scalarFredholmTranslate U g Γ=Γ)
    (hFsq : IsCompactOperator (↑(F*F-1) : E→E))
    (hFG : ∀ g, IsCompactOperator (↑(scalarFredholmTranslate U g F-F) : E→E))
    (hFC : Continuous fun g => scalarFredholmTranslate U g F)
    (hStrong : ∀ x, Continuous fun g => U g x) (hCount : (scalarFredholmModule (H:=E)).CountablyGenerated)
    (len : ContinuousLength G)

local notation "c" => continuousScalarFredholmCycle U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount
local notation "x" => iota len c
local notation "ρ" => scalarLinearRep U hU₁ hU₂

theorem scalarFredholm_source (a : ℂ) : (x).cov.sourceOperator a=a • operatorId (x).E := by
  rw [show (x).cov=hilbertCovariance c len from rfl,hilbertCovariance_source]
  have he : repAdj (c).toKasparovCycle a=scalarAdjointableOperator (a • (1:E→L[ℂ] E)) := Subtype.ext rfl
  rw [he]
  change scalarHilbertPairOp (a • (1:E→L[ℂ] E))=a • operatorId (x).E
  rw [map_smul,scalarHilbertPairOp_one]
  rfl

theorem scalarFredholm_leftCoeff (a : ℂ) (z : Conj E) : (x).E.left a z=a • z := rfl

theorem scalarFredholm_rightCoeff (a : ℂ) (z : E) : (x).E.right a z=a • z := rfl

theorem scalarFredholm_leftSource (a : ℂ) (z : Conj E) : (x).cov.left a z=a • z := rfl

theorem scalarFredholm_rightSource (a : ℂ) (z : E) : (x).cov.right.representation a z=a • z := rfl

theorem scalarFredholm_leftGroup (g : G) (z : Conj E) :
    (x).cov.group.leftAction.action g z=Conj.map (ρ g) z := rfl

theorem scalarFredholm_rightGroup (g : G) (z : E) : (x).cov.group.rightAction.action g z=ρ g z := rfl


theorem scalarFredholm_translate (g : G) (T : E→L[ℂ] E) :
    (x).cov.group.translate g (scalarHilbertPairOp T)=scalarHilbertPairOp (conjugationOp ρ g T) := by
  change (hilbertCovariance c len).group.translate g (hilbertOperator (c).E.hilbert (scalarAdjointableOperator T)) = _
  rw [hilbertCovariance_translate]
  apply congrArg (hilbertOperator (c).E.hilbert)
  exact Subtype.ext rfl

variable (A : E→L[ℂ] E) (hA : ‖A‖<1) (n : ℕ)
    (hΓA : Commute A Γ)

local notation "S" t => smallSimilarity A hA n t
local notation "T" t => similarityUnitOp F A hA n t

include hΓA in
theorem smallSimilarity_commute (t : I) : Commute (S t).val Γ := by
  rw [smallSimilarity_val]
  exact ((Commute.one_left Γ).add_left (hΓA.smul_left t.val)).pow_left n

include hΓA hodd in
theorem similarityUnitOp_odd (t : I) : Γ*(T t)= -((T t)*Γ) := by
  let V := ((S t)⁻¹).val
  let W := (S t).val
  have hW : W*Γ=Γ*W := (smallSimilarity_commute Γ A hA n hΓA t).eq
  have hV : V*Γ=Γ*V := (smallSimilarity_commute Γ A hA n hΓA t).units_inv_left.eq
  have hF' : Γ*F= -(F*Γ) := by rw [hodd,neg_neg]
  change Γ*(V*F*W)= -((V*F*W)*Γ)
  calc
    _ = (Γ*V)*F*W := by noncomm_ring
    _ = V*(Γ*F)*W := by rw [← hV]; noncomm_ring
    _ = -(V*F*(Γ*W)) := by rw [hF']; noncomm_ring
    _ = _ := by rw [← hW]; noncomm_ring

include hFG in
omit [CompleteSpace E] [TopologicalSpace G] in
theorem unitaryTranslateDefect_compact_of_scalar (g : G) : IsCompactOperator (unitaryTranslateDefect ρ F g) := by
  have h : IsCompactOperator ⇑(-(scalarFredholmTranslate U g F-F)) := (hFG g).neg
  rw [neg_sub] at h
  exact h

variable [IsTopologicalGroup G]
    (hAK : ∀ g, IsCompactOperator (unitaryTranslateDefect (scalarLinearRep U hU₁ hU₂) A g))
    (hAC : Continuous (unitaryTranslateDefect (scalarLinearRep U hU₁ hU₂) A))

local notation "hK" => (unitaryTranslateDefect_compact_of_scalar U hU₁ hU₂ F hFG)
local notation "hC" => (continuous_const.sub hFC : Continuous (unitaryTranslateDefect ρ F))

def similarityFredholmPath : (x).OpPath := by
  let p : C(I,(x).E.Operator) := ⟨fun t => scalarHilbertPairOp (T t),scalarHilbertPairOp.continuous.comp (similarityUnitOp_continuous F A hA n)⟩
  refine scalarOpPath x (scalarFredholm_source U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len) p ?_ ?_ ?_ ?_ ?_
  · exact fun t => scalarHilbertPairOp_module (T t)
  · intro t
    change composeOperator (scalarHilbertPairOp Γ) (scalarHilbertPairOp (T t)) = -composeOperator (scalarHilbertPairOp (T t)) (scalarHilbertPairOp Γ)
    rw [scalarHilbertPairOp_comp,scalarHilbertPairOp_comp,← map_neg,similarityUnitOp_odd Γ F hodd A hA n hΓA]
  · intro t g
    have h := scalarHilbertPairOp_compact _ (similarityUnitOp_translateDefect_compact ρ F A hA n hAK hK t g)
    rw [similarityUnitOp_translateDefect,map_sub,← scalarFredholm_translate U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len] at h
    exact h
  · have h := scalarHilbertPairOp.continuous.comp ((similarityUnitOp_translateDefect_continuous ρ F A hA n hAC hC).comp continuous_swap)
    refine h.congr fun z => ?_
    exact (map_sub scalarHilbertPairOp _ _).trans (congrArg (· - scalarHilbertPairOp (T z.2))
      (scalarFredholm_translate U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len z.1 (T z.2)).symm)
  · intro t
    have h := scalarHilbertPairOp_compact _ (similarityUnitOp_square_compact F A hA n hFsq t)
    rw [map_sub,← scalarHilbertPairOp_comp,scalarHilbertPairOp_one] at h
    exact h

local notation "P" => similarityFredholmPath U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG hFsq hFG hFC hStrong hCount len A hA n hΓA hAK hAC

omit [IsTopologicalGroup G] in
theorem similarityFredholmPath_start : (P).fiber 0=x := by
  refine BanachCycle.withOp_eq _ ?_ _ _ _ _
  change scalarHilbertPairOp (T 0)=scalarHilbertPairOp F
  rw [similarityUnitOp_zero]

omit [IsTopologicalGroup G] in
theorem similarityFredholmPath_toKK : ((P).fiber 1).toKK=(x).toKK := by
  have h := BanachCycle.toKK_eq_of_homotopy (P).homotopy
  rw [similarityFredholmPath_start] at h
  exact h.symm

end Bost.Lafforgue.Dirac
