module

public import Bost.Almost.CliffordRepresentation
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public noncomputable section

open Set Filter Topology Metric MeasureTheory ContinuousLinearMap Bost.Lafforgue
open scoped ZeroAtInfty ContDiff ENNReal InnerProductSpace

namespace Bost.Lafforgue.Dirac

section Generic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem dense_smoothCompactSections :
    Dense {f : C₀(E,F) | ContDiff ℝ ∞ (f : E → F) ∧ HasCompactSupport (f : E → F)} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,hg,hgf⟩ := (ZeroAtInftyContinuousMap.uniformContinuous f).exists_contDiff_dist_le (show 0 < ε/4 by positivity)
  obtain ⟨K,hK,hKtail⟩ := Filter.mem_cocompact.mp
    (tendsto_def.mp f.zero_at_infty' _ (closedBall_mem_nhds (0 : F) (show 0 < ε/4 by positivity)))
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let χ : ContDiffBump (0 : E) := ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  let ψ : E → F := fun x => χ x • g x
  have hψ : ContDiff ℝ ∞ ψ := χ.contDiff.smul hg
  have hψc : HasCompactSupport ψ := χ.hasCompactSupport.smul_right
  let u : C₀(E,F) := ⟨⟨ψ,hψ.continuous⟩,hψc.is_zero_at_infty⟩
  refine ⟨u,⟨hψ,hψc⟩,?_⟩
  have hpoint (x : E) : ‖u x-f x‖ ≤ ε/2 := by
    change ‖χ x • g x-f x‖ ≤ ε/2
    have h₁ : ‖χ x • (g x-f x)‖ ≤ ε/4 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (by simpa only [← dist_eq_norm] using (hgf x).le)
    have h₂ : ‖(χ x-1) • f x‖ ≤ ε/4 := by
      by_cases hx : x ∈ K
      · have hx' : x ∈ closedBall (0 : E) χ.rIn :=
          closedBall_subset_closedBall (show R ≤ |R|+1 by linarith [le_abs_self R]) (hR hx)
        rw [χ.one_of_mem_closedBall hx',sub_self,zero_smul,norm_zero]
        positivity
      · have hh : ‖f x‖ ≤ ε/4 := by
          have hm : f x ∈ closedBall (0 : F) (ε/4) := hKtail hx
          simpa only [mem_closedBall,dist_zero_right] using hm
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr χ.le_one)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [χ.nonneg' x])).trans hh
    have he : χ x • g x-f x = χ x • (g x-f x)+(χ x-1) • f x := by
      rw [smul_sub,sub_smul,one_smul]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  have hd : dist u f ≤ ε/2 := by
    change dist u.toBCF f.toBCF ≤ ε/2
    apply (BoundedContinuousFunction.dist_le (show 0 ≤ ε/2 by positivity)).mpr
    intro x
    change dist (u x) (f x) ≤ ε/2
    simpa only [dist_eq_norm] using hpoint x
  rw [dist_comm]
  exact hd.trans_lt (half_lt_self hε)

end Generic

section Algebra

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NonUnitalCStarAlgebra A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]

private theorem sectionHom_smooth (γ : A →⋆ₙₐ[ℂ] A) (hγ : Continuous γ) (f : C₀(E,A))
    (hf : ContDiff ℝ ∞ (f : E → A) ∧ HasCompactSupport (f : E → A)) :
    ContDiff ℝ ∞ (Bost.LocallyCompact.sectionHom γ hγ f : E → A) ∧
      HasCompactSupport (Bost.LocallyCompact.sectionHom γ hγ f : E → A) := by
  let L : A →L[ℂ] A :=
    { toFun := γ, map_add' := map_add γ, map_smul' := map_smul γ, cont := hγ }
  constructor
  · exact (L.restrictScalars ℝ).contDiff.comp hf.1
  · apply hf.2.mono
    intro x hx hzero
    exact hx (by change γ (f x) = 0; rw [hzero,map_zero])

private theorem smooth_half_add (f g : C₀(E,A))
    (hf : ContDiff ℝ ∞ (f : E → A) ∧ HasCompactSupport (f : E → A))
    (hg : ContDiff ℝ ∞ (g : E → A) ∧ HasCompactSupport (g : E → A)) :
    ContDiff ℝ ∞ (⇑((1/2:ℂ) • (f+g) : C₀(E,A))) ∧
      HasCompactSupport (⇑((1/2:ℂ) • (f+g) : C₀(E,A))) := by
  exact ⟨(hf.1.add hg.1).const_smul _,(hf.2.add hg.2).smul_left⟩

private theorem smooth_half_sub (f g : C₀(E,A))
    (hf : ContDiff ℝ ∞ (f : E → A) ∧ HasCompactSupport (f : E → A))
    (hg : ContDiff ℝ ∞ (g : E → A) ∧ HasCompactSupport (g : E → A)) :
    ContDiff ℝ ∞ (⇑((1/2:ℂ) • (f-g) : C₀(E,A))) ∧
      HasCompactSupport (⇑((1/2:ℂ) • (f-g) : C₀(E,A))) := by
  exact ⟨(hf.1.sub hg.1).const_smul _,(hf.2.sub hg.2).smul_left⟩

end Algebra

section GenericLinear

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

private theorem continuous_starAlgHom (γ : A →⋆ₙₐ[ℂ] B) : Continuous γ :=
  (({ toFun := γ, map_add' := map_add γ, map_smul' := map_smul γ } : A →ₗ[ℂ] B).mkContinuous 1
    (fun a => (NonUnitalStarAlgHom.norm_apply_le γ a).trans_eq (one_mul _).symm)).continuous

private theorem even_grade (γ : A →⋆ₙₐ[ℂ] A) (hγ : ∀ a, γ (γ a)=a) (a : A) :
    γ ((1/2:ℂ) • (a+γ a)) = (1/2:ℂ) • (a+γ a) := by
  rw [map_smul,map_add,hγ,add_comm]

private theorem odd_grade (γ : A →⋆ₙₐ[ℂ] A) (hγ : ∀ a, γ (γ a)=a) (a : A) :
    γ ((1/2:ℂ) • (a-γ a)) = -((1/2:ℂ) • (a-γ a)) := by
  rw [map_smul,map_sub,hγ,← smul_neg,neg_sub]

def halfPartAdd (a b : A) : A := (1/2:ℂ) • (a+b)

def halfPartSub (a b : A) : A := (1/2:ℂ) • (a-b)

private theorem half_add_sub (a b : A) : (1/2:ℂ) • (a+b)+(1/2:ℂ) • (a-b)=a := by
  have h : (a+b)+(a-b) = (2:ℂ) • a := by rw [two_smul]; abel
  rw [← smul_add,h,smul_smul]
  norm_num

end GenericLinear

section CompactClosure

variable {D H : Type*} [TopologicalSpace D]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private theorem compact_graded_of_dense (F : H →L[ℂ] H) (ρ : D → H →L[ℂ] H)
    (γ : D → D) (hρ : Continuous ρ) (hγ : Continuous γ) (S : Set D) (hS : Dense S)
    (h : ∀ f ∈ S, IsCompactOperator (F*ρ f-ρ (γ f)*F)) (f : D) :
    IsCompactOperator (F*ρ f-ρ (γ f)*F) := by
  have hclosed : IsClosed {f : D | IsCompactOperator (F*ρ f-ρ (γ f)*F)} :=
    isClosed_setOfPred_isCompactOperator.preimage
      ((continuous_const.mul hρ).sub ((hρ.comp hγ).mul continuous_const))
  exact closure_minimal (fun g hg => h g hg) hclosed (hS f)

end CompactClosure

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local instance cliffordDensityFibre : CStarAlgebra CF := cliffordFibreCStar V
local instance cliffordDensityFibreNonUnital : NonUnitalCStarAlgebra CF :=
  @CStarAlgebra.toNonUnitalCStarAlgebra CF (cliffordFibreCStar V)
local instance cliffordDensityFibreRing : NonUnitalNormedRing CF := cliffordDensityFibreNonUnital.toNonUnitalNormedRing
local instance cliffordDensityFibreAdd : NormedAddCommGroup CF := @NonUnitalNormedRing.toNormedAddCommGroup CF cliffordDensityFibreRing
local instance cliffordDensityFibreComplex : NormedSpace ℂ CF := cliffordDensityFibreNonUnital.toNormedSpace
local instance cliffordDensityFibreReal : NormedSpace ℝ CF := cliffordFibreRealNormedSpace V
local instance cliffordDensityFibreComplete : CompleteSpace CF := cliffordDensityFibreNonUnital.toCompleteSpace
local instance cliffordDensitySections : NonUnitalCStarAlgebra CS := inferInstance

local instance cliffordDensitySectionsRing : NonUnitalNormedRing CS := cliffordDensitySections.toNonUnitalNormedRing
local instance cliffordDensitySectionsNormedAdd : NormedAddCommGroup CS :=
  @NonUnitalNormedRing.toNormedAddCommGroup CS cliffordDensitySectionsRing
local instance cliffordDensitySectionsComplex : NormedSpace ℂ CS := cliffordDensitySections.toNormedSpace
local instance cliffordDensitySectionsAdd : AddCommGroup CS := cliffordDensitySectionsNormedAdd.toAddCommGroup
local instance cliffordDensitySectionsPlus : Add CS :=
  cliffordDensitySectionsAdd.toAddCommMonoid.toAddMonoid.toAddZeroClass.toAdd
local instance cliffordDensitySectionsMinus : Sub CS :=
  cliffordDensitySectionsAdd.toAddGroup.toSubNegMonoid.toSub
local instance cliffordDensitySectionsNeg : Neg CS :=
  cliffordDensitySectionsAdd.toAddGroup.toSubNegMonoid.toNeg

local notation "Γ" => (Chart.cliffordSectionGrade (V := V))

def CliffordSmoothSection (f : CS) : Prop := ContDiff ℝ ∞ (f : V → CF) ∧ HasCompactSupport (f : V → CF)

theorem dense_cliffordSmoothSections : Dense {f : CS | CliffordSmoothSection f} := by
  exact dense_smoothCompactSections (E := V) (F := CF)

def cliffordEvenSection (f : CS) : CS := halfPartAdd (A := CS) f (Γ f)

def cliffordOddSection (f : CS) : CS := halfPartSub (A := CS) f (Γ f)

theorem cliffordSectionGrade_smooth {f : CS} (hf : CliffordSmoothSection f) :
    CliffordSmoothSection (Γ f) :=
  sectionHom_smooth (cliffordGrade V).toNonUnitalStarAlgHom continuous_cliffordGrade f hf

theorem cliffordEvenSection_smooth {f : CS} (hf : CliffordSmoothSection f) :
    CliffordSmoothSection (cliffordEvenSection f) :=
  smooth_half_add f (Γ f) hf (cliffordSectionGrade_smooth hf)

theorem cliffordOddSection_smooth {f : CS} (hf : CliffordSmoothSection f) :
    CliffordSmoothSection (cliffordOddSection f) :=
  smooth_half_sub f (Γ f) hf (cliffordSectionGrade_smooth hf)

theorem cliffordEvenSection_grade (f : CS) : Γ (cliffordEvenSection f) = cliffordEvenSection f :=
  even_grade Γ Chart.cliffordSectionGrade_square f

theorem cliffordOddSection_grade (f : CS) : Γ (cliffordOddSection f) = -cliffordOddSection f :=
  odd_grade Γ Chart.cliffordSectionGrade_square f

theorem cliffordEvenSection_add_oddSection (f : CS) : cliffordEvenSection f+cliffordOddSection f=f :=
  half_add_sub f (Γ f)

theorem continuous_cliffordSectionGrade : Continuous Γ := continuous_starAlgHom Γ

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

local notation "L2" => Lp (Lam V) 2 C.vol
local notation "CS" => C₀(V,CliffordFibre V)
local notation "Γ" => (cliffordSectionGrade (V := V))
@[instance_reducible]
def hilbertEndCStar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    CStarAlgebra (H →L[ℂ] H) := inferInstance

local instance cliffordDensityLamNormedAdd : NormedAddCommGroup (Lam V) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordDensityLamComplex : NormedSpace ℂ (Lam V) :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordDensityLamInner : InnerProductSpace ℂ (Lam V) := Dirac.instInnerProductSpaceLam
local instance cliffordDensityLamComplete : CompleteSpace (Lam V) := Dirac.instCompleteSpaceLam
local instance cliffordDensityExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordDensityInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordDensityComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

local instance cliffordDensityL2Norm : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordDensityL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordDensityEndCStar : CStarAlgebra (L2 →L[ℂ] L2) :=
  @hilbertEndCStar L2 (cliffordDensityL2Norm C) (cliffordDensityInner C) (cliffordDensityComplete C)
local instance cliffordDensityEndNonUnital : NonUnitalCStarAlgebra (L2 →L[ℂ] L2) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (L2 →L[ℂ] L2) (cliffordDensityEndCStar C)
local instance cliffordDensityEndMul : Mul (L2 →L[ℂ] L2) := ContinuousLinearMap.instMul
local instance cliffordDensityEndSub : Sub (L2 →L[ℂ] L2) := ContinuousLinearMap.sub

theorem continuous_cliffordMultiply : Continuous (C.cliffordMultiply) := by
  change Continuous (C.cliffordRepresentation)
  exact continuous_starAlgHom C.cliffordRepresentation

theorem cliffordGradedCommutator_compact_of_smooth (F : L2 →L[ℂ] L2)
    (h : ∀ f : CS, CliffordSmoothSection f →
      IsCompactOperator ((F*C.cliffordMultiply f-C.cliffordMultiply (Γ f)*F : L2 →L[ℂ] L2) : L2 → L2))
    (f : CS) : IsCompactOperator ((F*C.cliffordMultiply f-C.cliffordMultiply (Γ f)*F : L2 →L[ℂ] L2) : L2 → L2) :=
  compact_graded_of_dense (D := CS) (H := L2) F C.cliffordMultiply Γ C.continuous_cliffordMultiply
    continuous_cliffordSectionGrade {f | CliffordSmoothSection f} dense_cliffordSmoothSections h f

end Bost.Lafforgue.Chart
