module

public import Bost.KK.Existence.ComplexifyHom
public import Bost.KK.Existence.RealConjugation
public import Bost.KK.Associativity.LocalNormalization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Analytic Statement RealCStar Bost.KK.Associativity
open scoped Ring CStarAlgebra NNReal

variable {𝕜 : Type} [RCLike 𝕜] {G C A : Type*} [Group G]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  (M : HilbertModule 𝕜 C)

local instance realCalculusCoeffReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance realCalculusCoeffTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance realCalculusCoeffStar : StarModule ℝ C := Bost.KK.RealCStar.starModule_real (𝕜 := 𝕜)
local instance realCalculusCoeffScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance realCalculusCoeffComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance realCalculusCoeffIsCStar : Fact (IsCStar ℝ C) := ⟨Bost.KK.RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 C)⟩
local instance realCalculusCoeffCOrder : PartialOrder (Cx C) := CStarAlgebra.spectralOrder _
local instance realCalculusCoeffCStarOrder : StarOrderedRing (Cx C) := CStarAlgebra.spectralOrderedRing _

local notation "D" => M.adjointable
local notation "MC" => complexHilbert M
local notation "DC" => HilbertModule.adjointable (MC)
local notation "Cplx" => complexifyAdjointableHom M
local notation "Re" => reComplexAdjointable M

local instance calculusDReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance calculusDStar : StarModule ℝ D where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance calculusDCReal : NormedAlgebra ℝ DC := NormedAlgebra.restrictScalars ℝ ℂ _
local instance calculusDCOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance calculusDCStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _
local instance calculusDCRing : Ring DC := HilbertModule.adjointableRing (MC)
local instance calculusDCNonUnitalRing : NonUnitalRing DC := @Ring.toNonUnitalRing _ (calculusDCRing M)
local instance calculusDCStarRing : StarRing DC := (HilbertModule.complexAdjointable (MC)).toStarRing
local instance calculusDCTopology : TopologicalSpace DC := instTopologicalSpaceSubtype
local instance calculusDCAlgebra : Algebra ℝ DC := (calculusDCReal M).toAlgebra
local instance calculusDCModule : Module ℝ DC := Algebra.toModule
local instance calculusDCSMulComm : SMulCommClass ℝ DC DC := Algebra.to_smulCommClass
local instance calculusDCTower : IsScalarTower ℝ DC DC := IsScalarTower.right
local instance calculusDCTopologicalRing : IsTopologicalRing DC := inferInstance
local instance calculusDCContinuousStar : ContinuousStar DC := inferInstance
local instance calculusDCStarNormalCFC : ContinuousFunctionalCalculus ℂ DC IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus
local instance calculusDCRealCFC : ContinuousFunctionalCalculus ℝ DC IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus
local instance calculusDCRealNonUnitalCFC : NonUnitalContinuousFunctionalCalculus ℝ DC IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
local instance calculusDCSpectrum : NonnegSpectrumClass ℝ DC :=
  CStarAlgebra.instNonnegSpectrumClass
local instance calculusDCNonnegCFC : NonUnitalContinuousFunctionalCalculus ℝ≥0 DC (0 ≤ ·) :=
  Nonneg.instNonUnitalContinuousFunctionalCalculus



def complexifiedRealImage : StarSubalgebra ℝ DC := (Cplx).range

theorem mem_complexifiedRealImage_iff (T : DC) : T ∈ complexifiedRealImage M ↔ (Cplx) ((Re) T)=T := by
  constructor
  · rintro ⟨S,rfl⟩
    change (Cplx) ((Re) ((Cplx) S))=(Cplx) S
    exact congrArg (Cplx) (reComplexAdjointable_complexify M S)
  · intro h
    exact ⟨(Re) T,h⟩

instance : IsClosed (complexifiedRealImage M : Set DC) := by
  convert isClosed_eq ((complexifyAdjointableHom_continuous M).comp (reComplexAdjointable_continuous M))
    (continuous_id : Continuous (id : DC → DC)) using 1
  ext T
  exact mem_complexifiedRealImage_iff M T

theorem complexifiedRealImage_cfc (f : ℝ → ℝ) {T : DC} (hT : T ∈ complexifiedRealImage M) :
    cfc f T ∈ complexifiedRealImage M :=
  cfc_mem (𝕜' := ℝ) (s := complexifiedRealImage M) f hT

theorem complexifiedRealImage_negPart {T : DC} (hT : T ∈ complexifiedRealImage M) :
    T⁻ ∈ complexifiedRealImage M := by
  rw [CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
  exact complexifiedRealImage_cfc M _ hT

theorem complexifiedRealImage_sqrt {T : DC} (hT : T ∈ complexifiedRealImage M) :
    CFC.sqrt T ∈ complexifiedRealImage M := by
  by_cases hP : 0 ≤ T
  · rw [CFC.sqrt_eq_real_sqrt _ hP,cfcₙ_eq_cfc (hf0 := by simp)]
    exact complexifiedRealImage_cfc M _ hT
  · rw [CFC.sqrt_of_not_nonneg (a := T) hP]
    exact (complexifiedRealImage M).zero_mem

theorem complexifiedRealImage_inverse {T : DC} (hT : T ∈ complexifiedRealImage M)
    (hS : IsSelfAdjoint T) : T⁻¹ʳ ∈ complexifiedRealImage M := by
  by_cases hU : IsUnit T
  · obtain ⟨u,rfl⟩ := hU
    rw [Ring.inverse_unit, ← cfc_inv_id (R := ℝ) (p := IsSelfAdjoint) u hS]
    exact complexifiedRealImage_cfc M _ hT
  · rw [Ring.inverse_non_unit _ hU]
    exact (complexifiedRealImage M).zero_mem

theorem complexifiedRealImage_normalizeCutoff (T : D) (d : ℝ) :
    normalizeCutoff ((Cplx) T) d ∈ complexifiedRealImage M := by
  let S := complexifiedRealImage M
  have hC : (Cplx) T ∈ S := ⟨T,rfl⟩
  have hA : positiveCutoff ((Cplx) T) d ∈ S := by
    apply complexifiedRealImage_sqrt
    have hX : (Cplx) T*(Cplx) T-d • (1 : DC) ∈ S :=
      S.sub_mem (S.mul_mem hC hC) (S.smul_mem S.one_mem d)
    exact S.add_mem (S.mul_mem hC hC) (complexifiedRealImage_negPart M hX)
  exact S.mul_mem (complexifiedRealImage_inverse M hA (CFC.sqrt_nonneg _).isSelfAdjoint) hC

theorem complexify_re_normalizeCutoff (T : D) (d : ℝ) :
    (Cplx) ((Re) (normalizeCutoff ((Cplx) T) d))=normalizeCutoff ((Cplx) T) d :=
  (mem_complexifiedRealImage_iff M _).mp (complexifiedRealImage_normalizeCutoff M T d)

def realNormalizeCutoff (T : D) (d : ℝ) : D := (Re) (normalizeCutoff ((Cplx) T) d)

theorem realNormalizeCutoff_selfAdjoint (T : D) (hT : IsSelfAdjoint T) (d : ℝ) :
    IsSelfAdjoint (realNormalizeCutoff M T d) := by
  change star (realNormalizeCutoff M T d)=realNormalizeCutoff M T d
  have he : (Cplx) (realNormalizeCutoff M T d) = normalizeCutoff ((Cplx) T) d :=
    complexify_re_normalizeCutoff M T d
  have hC : (Cplx) (star (realNormalizeCutoff M T d))=(Cplx) (realNormalizeCutoff M T d) := by
    rw [map_star,he,(normalizeCutoff_selfAdjoint (hT.map (Cplx)) d).star_eq]
  have hR := congrArg (Re) hC
  simpa only [reComplexAdjointable_complexify] using hR

theorem continuous_realNormalizeCutoff {X : Type*} [TopologicalSpace X] (T : X → D)
    (hC : Continuous T) (hS : ∀ x, IsSelfAdjoint (T x)) (d : ℝ) (hd : 0<d) :
    Continuous fun x => realNormalizeCutoff M (T x) d :=
  (reComplexAdjointable_continuous M).comp (continuous_normalizeCutoff
    (fun x => (Cplx) (T x)) ((complexifyAdjointableHom_continuous M).comp hC)
    (fun x => (hS x).map (Cplx)) d hd)

theorem map_realNormalizeCutoff {F : Type*} [CStarAlgebra F] [PartialOrder F] [StarOrderedRing F]
    (q : DC →⋆ₐ[ℂ] F) (T : D) (hT : IsSelfAdjoint T) (d : ℝ) (hd : 0<d) :
    q ((Cplx) (realNormalizeCutoff M T d))=normalizeCutoff (q ((Cplx) T)) d := by
  have he : (Cplx) (realNormalizeCutoff M T d)=normalizeCutoff ((Cplx) T) d :=
    complexify_re_normalizeCutoff M T d
  rw [he,map_normalizeCutoff q _ (hT.map (Cplx)) d hd]

end Bost.KK.Existence
