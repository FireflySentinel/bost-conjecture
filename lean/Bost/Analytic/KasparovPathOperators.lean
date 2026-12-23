module

public import Bost.Analytic.KasparovPathModule
public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.ContinuousSectionSpan

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {J B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [TopologicalSpace J] [CompactSpace J] (M : HilbertModule ℂ B)

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def sectionOperatorOnAux (F : C(J, V →L[ℂ] V)) : C(J, V) →L[ℂ] C(J, V) := by
  let L : C(J, V) →ₗ[ℂ] C(J, V) :=
    { toFun x := ⟨fun t => F t (x t), F.continuous.clm_apply x.continuous⟩
      map_add' x y := ContinuousMap.ext fun t => map_add (F t) (x t) (y t)
      map_smul' a x := ContinuousMap.ext fun t => map_smul (F t) a (x t) }
  refine L.mkContinuous ‖F‖ (fun x => ?_)
  refine (ContinuousMap.norm_le (L x) (mul_nonneg (norm_nonneg F) (norm_nonneg x))).mpr fun t => ?_
  exact ((F t).le_opNorm (x t)).trans (mul_le_mul (F.norm_coe_le_norm t) (x.norm_coe_le_norm t)
    (norm_nonneg _) (norm_nonneg _))

@[simp] private theorem sectionOperatorOnAux_apply (F : C(J, V →L[ℂ] V)) (x : C(J, V)) (t : J) :
    sectionOperatorOnAux F x t = F t (x t) := rfl

def sectionOperatorAux : C(J, V →L[ℂ] V) →L[ℂ] (C(J, V) →L[ℂ] C(J, V)) := by
  let L : C(J, V →L[ℂ] V) →ₗ[ℂ] (C(J, V) →L[ℂ] C(J, V)) :=
    { toFun := sectionOperatorOnAux
      map_add' F H := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
        show (F t + H t) (x t) = F t (x t) + (H t) (x t) from rfl
      map_smul' a F := ContinuousLinearMap.ext fun x => ContinuousMap.ext fun t =>
        show (a • F t) (x t) = a • (F t) (x t) from rfl }
  refine LinearMap.mkContinuous (E := C(J, V →L[ℂ] V)) (F := C(J, V) →L[ℂ] C(J, V))
    (σ := RingHom.id ℂ) L 1 (fun F => ?_)
  rw [one_mul]
  change ‖sectionOperatorOnAux F‖ ≤ ‖F‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro x
  apply (ContinuousMap.norm_le (sectionOperatorOnAux F x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro t
  exact ((F t).le_opNorm (x t)).trans
    (mul_le_mul (F.norm_coe_le_norm t) (x.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

end

def sectionOperatorOn (F : C(J, M.V →L[ℂ] M.V)) : C(J, M.V) →L[ℂ] C(J, M.V) := sectionOperatorOnAux F

omit [PartialOrder B] [StarOrderedRing B] in
@[simp] theorem sectionOperatorOn_apply (F : C(J, M.V →L[ℂ] M.V)) (x : C(J, M.V)) (t : J) :
    M.sectionOperatorOn F x t = F t (x t) := rfl

def sectionOperator : C(J, M.V →L[ℂ] M.V) →L[ℂ] (C(J, M.V) →L[ℂ] C(J, M.V)) := sectionOperatorAux

omit [PartialOrder B] [StarOrderedRing B] in
@[simp] theorem sectionOperator_apply (F : C(J, M.V →L[ℂ] M.V)) (x : C(J, M.V)) (t : J) :
    M.sectionOperator F x t = F t (x t) := rfl

omit [PartialOrder B] [StarOrderedRing B] in
theorem sectionOperator_mul (F H : C(J, M.V →L[ℂ] M.V)) :
    M.sectionOperator (F * H) = M.sectionOperator F * M.sectionOperator H :=
  ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl

section Difference

local instance sectionDifferenceNorm : NormedAddCommGroup M.V := M.normedGroup
local instance sectionDifferenceSpace : NormedSpace ℂ M.V := M.normedSpace
local instance sectionDifferenceOperatorNorm : NormedRing (M.V →L[ℂ] M.V) := ContinuousLinearMap.toNormedRing
local instance sectionDifferenceOperatorSub : ContinuousSub (M.V →L[ℂ] M.V) :=
  IsTopologicalAddGroup.to_continuousSub
local instance sectionDifferenceRing : Ring C(J, M.V →L[ℂ] M.V) := ContinuousMap.instRing

omit [PartialOrder B] [StarOrderedRing B] in
theorem sectionOperator_sub (F H : C(J, M.V →L[ℂ] M.V)) :
    M.sectionOperator (F - H) = M.sectionOperator F - M.sectionOperator H :=
  ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl

end Difference

omit [PartialOrder B] [StarOrderedRing B] in
@[simp] theorem sectionOperator_one : M.sectionOperator (1 : C(J, M.V →L[ℂ] M.V)) = 1 :=
  ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl

variable [StarOrderedRing C(J, B)]

def sectionAdjointable (F : C(J, M.adjointable)) : (M.sectionHilbertModule (J := J)).adjointable := by
  let T : C(J, M.V →L[ℂ] M.V) := ⟨fun t => (F t).val, continuous_subtype_val.comp F.continuous⟩
  let R : C(J, M.V →L[ℂ] M.V) :=
    ⟨fun t => (star (F t)).val, continuous_subtype_val.comp (continuous_star.comp F.continuous)⟩
  exact ⟨M.sectionOperator T, M.sectionOperator R,
    fun x y => ContinuousMap.ext fun t => M.isAdjoint_star (F t) (x t) (y t)⟩

@[simp] theorem sectionAdjointable_apply (F : C(J, M.adjointable)) (x : C(J, M.V)) (t : J) :
    (M.sectionAdjointable F).val x t = (F t).val (x t) := rfl

variable [T2Space J]

theorem section_countablyGenerated (h : M.CountablyGenerated) :
    (M.sectionHilbertModule (J := J)).CountablyGenerated := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun n => ContinuousMap.const J (x n), ?_⟩
  let K : Submodule ℂ M.V := Submodule.span ℂ {z | ∃ (n : ℕ) (b : B), M.right b (x n) = z}
  let L : Submodule ℂ C(J, M.V) :=
    Submodule.span ℂ {p | ∃ (n : ℕ) (b : C(J, B)), M.sectionRightFun b (ContinuousMap.const J (x n)) = p}
  change Dense (L : Set C(J, M.V))
  refine (dense_weightedConstants (𝕜 := ℂ) (J := J) (K := K) hx).mono ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, f, rfl⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, b, rfl⟩ := hz
    apply Submodule.subset_span
    refine ⟨n, weightedConstant f b, ContinuousMap.ext fun t => ?_⟩
    change M.right (f t • b) (x n) = f t • M.right b (x n)
    exact DFunLike.congr_fun (map_smul M.right (f t) b) (x n)
  | zero => rw [map_zero]; exact L.zero_mem
  | add z w hz hw hzl hwl => rw [map_add]; exact L.add_mem hzl hwl
  | smul r z hz hzl => rw [map_smul]; exact L.smul_mem r hzl

end Bost.Analytic.HilbertModule
