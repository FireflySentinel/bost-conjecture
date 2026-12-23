module

public import Bost.KK.Existence.ComplexifyHom
public import Bost.KK.Existence.RealConjugation
public import Bost.KK.Existence.DominatedLimit
public import Bost.Analytic.GradedCalkinProductContinuity
public import Bost.Analytic.KasparovEvenPartition
public import Bost.KK.Relations
public import Bost.Analytic.ClosedStarIdealQuotient
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Analytic Statement RealCStar
open scoped CStarAlgebra NNReal

private theorem partition_operator_mem_range {G A D E R : Type*} [Semiring D] [Algebra ℝ D]
    [StarRing D] [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E] [CStarAlgebra R]
    [PartialOrder R] [StarOrderedRing R] {τ : G → E → E} {q : E →⋆ₐ[ℂ] R} {Γ : E} {π : A → E}
    {K : Set E} (f : D →⋆ₐ[ℝ] E) {P Q : D}
    (w : GradedCalkinProductPartition τ q Γ (f P) (f Q) π K) (m n : D) (hm : f m=w.m)
    (hn : f n=w.n) (hu : ∃ u, f u=CFC.sqrt (f m)) (hv : ∃ v, f v=CFC.sqrt (f n)) :
    ∃ F : D, f F=w.operator := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  rw [hm] at hu
  rw [hn] at hv
  refine ⟨(1/2 : ℝ) • (u*P+v*Q+star (u*P+v*Q)),?_⟩
  have h : f (u*P+v*Q)=w.rawOperator := by
    rw [map_add, map_mul, map_mul, hu, hv]
    rfl
  rw [map_smul, map_add, map_star, h]
  rfl

private theorem hom_half_add_conj {A B : Type*} [Semiring A] [Algebra ℝ A] [Star A]
    [Semiring B] [Algebra ℝ B] [Star B] (f : A →⋆ₐ[ℝ] B) (g x : A) :
    f ((1/2 : ℝ) • (x+g*x*g)) = (1/2 : ℝ) • (f x+f g*f x*f g) := by
  rw [map_smul, map_add, map_mul, map_mul]

private theorem half_add_conj_sum {A : Type*} [Ring A] [Algebra ℝ A] (g x y : A) (hg : g*g=1)
    (hxy : x+y=1) : (1/2 : ℝ) • (x+g*x*g)+(1/2 : ℝ) • (y+g*y*g)=1 := by
  have h : (x+g*x*g)+(y+g*y*g) = (x+y)+g*(x+y)*g := by
    rw [mul_add, add_mul]
    abel
  rw [← smul_add, h, hxy, mul_one, hg, ← two_smul ℝ (1:A), smul_smul,
    show (1/2 : ℝ)*2=1 by norm_num, one_smul]

variable {𝕜 : Type} [RCLike 𝕜] {G C A : Type*} [Group G]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  (M : HilbertModule 𝕜 C)

local instance realProductAssemblyCoeffReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance realProductAssemblyCoeffTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance realProductAssemblyCoeffStar : StarModule ℝ C := Bost.KK.RealCStar.starModule_real (𝕜 := 𝕜)
local instance realProductAssemblyCoeffScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance realProductAssemblyCoeffComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance realProductAssemblyCoeffIsCStar : Fact (IsCStar ℝ C) := ⟨Bost.KK.RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 C)⟩
local instance realProductAssemblyCoeffCOrder : PartialOrder (Cx C) := CStarAlgebra.spectralOrder _
local instance realProductAssemblyCoeffCStarOrder : StarOrderedRing (Cx C) := CStarAlgebra.spectralOrderedRing _

local notation "D" => M.adjointable
local notation "MC" => complexHilbert M
local notation "DC" => HilbertModule.adjointable (MC)
local notation "Cplx" => complexifyAdjointableHom M
local notation "Re" => reComplexAdjointable M
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

local instance productDReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance productDStar : StarModule ℝ D where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance productDStarSymbol : Star D := (inferInstance : StarRing D).toStarMul.toInvolutiveStar.toStar
local instance productDCCStar : CStarAlgebra DC := HilbertModule.complexAdjointable (MC)
local instance productDCReal : NormedAlgebra ℝ DC := NormedAlgebra.restrictScalars ℝ ℂ _
local instance productDCRing : Ring DC := (productDCCStar M).toNormedRing.toRing
local instance productDCNonUnitalRing : NonUnitalRing DC := @Ring.toNonUnitalRing _ (productDCRing M)
local instance productDCStarRing : StarRing DC := (productDCCStar M).toStarRing
local instance productDCTopology : TopologicalSpace DC := instTopologicalSpaceSubtype
local instance productDCAlgebra : Algebra ℝ DC := (productDCReal M).toAlgebra
local instance productDCModule : Module ℝ DC := Algebra.toModule
local instance productDCSMulComm : SMulCommClass ℝ DC DC := Algebra.to_smulCommClass
local instance productDCTower : IsScalarTower ℝ DC DC := IsScalarTower.right
local instance productDCTopologicalRing : IsTopologicalRing DC := inferInstance
local instance productDCContinuousStar : ContinuousStar DC := inferInstance
local instance productDCOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance productDCStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _
local instance productDCRealNonUnitalCFC : NonUnitalContinuousFunctionalCalculus ℝ DC IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
local instance productDCSpectrum : NonnegSpectrumClass ℝ DC :=
  CStarAlgebra.instNonnegSpectrumClass
local instance productDCNonnegCFC : NonUnitalContinuousFunctionalCalculus ℝ≥0 DC (0 ≤ ·) :=
  Nonneg.instNonUnitalContinuousFunctionalCalculus

private theorem complexify_map_mul (a b : D) : (Cplx) (a * b) = (Cplx) a * (Cplx) b := by
  let f : D →⋆ₐ[ℝ] DC := Cplx
  exact f.map_mul' a b

theorem complexQuotient_eq_zero (S : D) : (q) ((Cplx) S)=0 ↔ S.val ∈ M.compactOperators :=
  (J).quotientStarHom_eq_zero.trans (((MC).mem_compactIdeal _).trans (complexifyAdjointableHom_compact_iff M S))

theorem exists_positiveRealSqrt (m : D) (hm : IsPos m) (hm₁ : IsPos (1-m)) :
    ∃ u : D, IsPos u ∧ u*u=m ∧ (Cplx) u=CFC.sqrt ((Cplx) m) := by
  have hn : ‖(1:D)-m‖≤1 := M.norm_le_one_of_positive (1-m) hm₁ (by simpa only [sub_sub_cancel] using hm)
  have h := exists_sqrt_of_norm_sub_le (show IsSelfAdjoint m from hm.star_eq) zero_lt_one (by simpa only [map_one] using hn)
  obtain ⟨u,hu,huu,hun,-⟩ := h
  have hnu : ‖(1:D)-u‖≤1 := by simpa only [Real.sqrt_one,map_one] using hun
  obtain ⟨v,hv,hvv,-,-⟩ := exists_sqrt_of_norm_sub_le hu zero_lt_one (by simpa only [map_one] using hnu)
  have hUp : IsPos u := ⟨v,by rw [hv.star_eq,hvv]⟩
  refine ⟨u,hUp,huu,?_⟩
  have hSquare : (Cplx) u * (Cplx) u = (Cplx) m :=
    (complexify_map_mul M u u).symm.trans (congrArg (Cplx) huu)
  exact (CFC.sqrt_unique hSquare (complexifyAdjointableHom_pos M u hUp)).symm

theorem complexQuotient_positive_lift (S : D) (hS : 0 ≤ (q) ((Cplx) S)) :
    ∃ k ∈ M.compactOperators, KasparovCycle.IsPositiveOperator (M := M) (S.val+k) := by
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS
  obtain ⟨u,hu⟩ := (J).quotientMap_surjective b
  let P := star u*u
  have hP : 0 ≤ P := star_mul_self_nonneg _
  let qHom : DC →⋆ₐ[ℂ] (J).Quotient := q
  have hu' : qHom u = b := hu
  have hP' : qHom P = qHom ((Cplx) S) := by
    calc
      qHom P = qHom (star u) * qHom u := qHom.map_mul' (star u) u
      _ = star (qHom u) * qHom u :=
        congrArg (fun t : (J).Quotient => t * qHom u) (qHom.map_star' u)
      _ = star b * b := congrArg (fun t : (J).Quotient => star t * t) hu'
      _ = qHom ((Cplx) S) := hb.symm
  let qAdd : DC →+ (J).Quotient := qHom.toAlgHom.toAddMonoidHom'
  have hqzero : qHom (P - (Cplx) S) = 0 := by
    exact (map_sub qAdd P ((Cplx) S)).trans (sub_eq_zero.mpr hP')
  have hK : (P-(Cplx) S).val ∈ (MC).compactOperators :=
    ((MC).mem_compactIdeal _).mp ((J).quotientStarHom_eq_zero.mp hqzero)
  have hK' := reComplexAdjointable_mem_compact M _ hK
  rw [reComplexAdjointable_sub,reComplexAdjointable_complexify] at hK'
  let k := ((Re) P-S).val
  refine ⟨k,hK',?_⟩
  have hp : IsPos ((Re) P) := reComplexAdjointable_pos M P hP
  have he : S.val+k=((Re) P).val := by change S.val+(((Re) P).val-S.val)=_; abel
  change ∀ x, IsPos (M.inner x ((S.val+k) x))
  rw [he]
  exact (adjointable_isPos_iff_inner M _ hp.star_eq).mp hp

abbrev ComplexifiedPartition (τ : G → DC → DC) (Γ P Q : D) (π : A → D) (K : Set DC) :=
  GradedCalkinProductPartition τ (q) ((Cplx) Γ) ((Cplx) P) ((Cplx) Q) (fun a => (Cplx) (π a)) K

omit [Group G] in
private theorem exists_complexifiedSqrtPair (m n : D) (hm : IsPos m) (hn : IsPos n) (hmn : m+n=1) :
    (∃ u : D, (Cplx) u=CFC.sqrt ((Cplx) m)) ∧ ∃ v : D, (Cplx) v=CFC.sqrt ((Cplx) n) := by
  have hm₁ : IsPos (1-m) := by rw [← hmn,add_comm,add_sub_cancel_right]; exact hn
  have hn₁ : IsPos (1-n) := by rw [← hmn,add_sub_cancel_right]; exact hm
  exact ⟨(exists_positiveRealSqrt M m hm hm₁).imp fun _ h => h.2.2,
    (exists_positiveRealSqrt M n hn hn₁).imp fun _ h => h.2.2⟩

omit [Group G] in
theorem exists_realProductOperator {τ : G → DC → DC} {Γ P Q : D} {π : A → D} {K : Set DC}
    (w : ComplexifiedPartition M τ Γ P Q π K)
    (m n : D) (hm : IsPos m) (hn : IsPos n) (hmn : m+n=1)
    (hmC : (Cplx) m=w.m) (hnC : (Cplx) n=w.n) :
    ∃ F : D, (Cplx) F=w.operator :=
  partition_operator_mem_range (Cplx) w m n hmC hnC (exists_complexifiedSqrtPair M m n hm hn hmn).1
    (exists_complexifiedSqrtPair M m n hm hn hmn).2

theorem complexifyAdjointableHom_injective : Function.Injective (Cplx) := fun a b h => by
  have he := congrArg (Re) h
  rw [reComplexAdjointable_complexify,reComplexAdjointable_complexify] at he
  exact he

def realEvenPart (Γ x : D) : D := (1/2 : ℝ) • (x+Γ*x*Γ)

theorem complexify_realEvenPart (Γ x : D) : (Cplx) (realEvenPart M Γ x)=gradingEvenPart ((Cplx) Γ) ((Cplx) x) := by
  unfold realEvenPart gradingEvenPart
  exact hom_half_add_conj (Cplx) Γ x

theorem realEvenPart_pos (Γ x : D) (hΓ : star Γ=Γ) (hx : IsPos x) : IsPos (realEvenPart M Γ x) := by
  have hh : IsPos (Γ*x*Γ) := by
    obtain ⟨v,rfl⟩ := hx
    refine ⟨v*Γ,?_⟩
    rw [star_mul,hΓ]; noncomm_ring
  have h := IsPos.add (adjointable_isCStar M) hx hh
  change IsPos (((1/2:ℝ):𝕜) • (x+Γ*x*Γ))
  exact IsPos.smul_real (𝕜 := 𝕜) h (by norm_num)

omit [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem realEvenPart_sum (Γ x y : D) (hΓ : Γ*Γ=1) (hxy : x+y=1) : realEvenPart M Γ x+realEvenPart M Γ y=1 :=
  half_add_conj_sum Γ x y hΓ hxy

end Bost.KK.Existence
