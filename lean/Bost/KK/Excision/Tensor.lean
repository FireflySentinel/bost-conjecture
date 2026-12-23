module

public import Bost.KK.BottCycle
public import Bost.KK.Descent.Push

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped Matrix.Norms.L2Operator

namespace Bost.KK.Excision.Family

open Analytic Statement Criterion Criterion.Universal BottTensor BottCycle

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G}
  (N : EquivariantHilbertModule.{u} B.alg.action)

local notation "H" => EuclideanSpace ℂ (Fin 2 × Fin 8)
local notation "A" => B.alg.carrier
local notation "K₀" => EquivariantHilbertModule.hilbert N
local notation "L" => HilbertTensor.hilb (𝕜 := ℂ) K₀ H

local instance tensorCStar : Fact (IsCStar ℂ A) := ⟨B.admissible.2.1⟩

abbrev tensorN : EquivariantHilbertModule B.alg.action :=
  HilbertTensor.equivariant (spinorSpace ℂ G) N

instance [N.StronglyContinuous] : (tensorN N).StronglyContinuous :=
  HilbertTensor.moduleContinuous _ _

instance [SeparableSpace (K₀).V] : SeparableSpace (L).V := HilbertTensor.separableSpace K₀ H

local instance tensorStarRing : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

theorem tensor_countablyGenerated [SeparableSpace (K₀).V] : (L).CountablyGenerated := by
  let x := denseSeq (L).V
  refine ⟨x, fun v => ?_⟩
  refine closure_minimal (s := range x) ?_ isClosed_closure (denseRange_denseSeq _ v)
  rintro _ ⟨n, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨b, hb⟩ := exists_right_near B L (x n) ε hε
  exact ⟨(L).right b (x n), Submodule.subset_span ⟨n, b, rfl⟩, by rwa [dist_eq_norm]⟩

def matrixAmp : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℂ →⋆ₐ[ℂ] (L).adjointable :=
  (scalarAmpCLM' H A K₀).comp
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × Fin 8)).toStarAlgHom

theorem matrixAmp_norm_le (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℂ) :
    ‖matrixAmp N T‖ ≤ ‖T‖ :=
  (scalarAmpCLM'_norm_le H A K₀
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × Fin 8)).toStarAlgHom T)).trans_eq rfl

theorem matrixAmp_continuous : Continuous (matrixAmp N) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun T => by
    rw [one_mul]
    exact matrixAmp_norm_le N T

theorem matrixAmp_tmul (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℂ) (v : H) (n : (K₀).V) :
    (matrixAmp N T).val (HilbertTensor.tmul K₀ H v n) =
      HilbertTensor.tmul K₀ H
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × Fin 8)).toStarAlgHom T v) n := by
  rw [matrixAmp]
  apply scalarAmpCLM'_tmul

def coeff : (K₀).adjointable →⋆ₐ[ℂ] (L).adjointable := coeffAmp H A K₀

theorem coeff_tmul (T : (K₀).adjointable) (v : H) (n : (K₀).V) :
    (coeff N T).val (HilbertTensor.tmul K₀ H v n) = HilbertTensor.tmul K₀ H v (T.val n) :=
  coeffAmp_tmul H A K₀ T v n

theorem coeff_norm_le (T : (K₀).adjointable) : ‖coeff N T‖ ≤ ‖T‖ := coeffAmp_norm_le H A K₀ T

def coeffCLM : (K₀).adjointable →L[ℂ] ((L).V →L[ℂ] (L).V) := coeffAmpCLM H A K₀

theorem coeffCLM_apply (T : (K₀).adjointable) : coeffCLM N T = (coeff N T).val := rfl

theorem matrix_coeff (S : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℂ) (T : (K₀).adjointable) :
    matrixAmp N S * coeff N T = coeff N T * matrixAmp N S := by
  refine Subtype.ext (HilbertTensor.ext_tmul K₀ H fun v n => ?_)
  change (matrixAmp N S).val ((coeff N T).val (HilbertTensor.tmul K₀ H v n)) =
    (coeff N T).val ((matrixAmp N S).val (HilbertTensor.tmul K₀ H v n))
  rw [coeff_tmul, matrixAmp_tmul, matrixAmp_tmul, coeff_tmul]

theorem coeff_compact (T : (K₀).adjointable) (h : T.val ∈ (K₀).compactOperators) :
    (coeff N T).val ∈ (L).compactOperators := by
  have hs : Submodule.span ℂ (range fun p : (K₀).V × (K₀).V => (K₀).rankOne p.1 p.2) ≤
      ((L).compactOperators.comap (coeffCLM N).toLinearMap).map
        ((K₀).adjointable.val.toLinearMap) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨(K₀).adjointableRankOne x y, coeffAmp_rankOne_compact H A K₀ x y, rfl⟩
  have hc : IsClosed {S : (K₀).adjointable | (coeff N S).val ∈ (L).compactOperators} :=
    (L).isClosed_compactOperators.preimage (coeffCLM N).continuous
  have hm : T ∈ closure {S : (K₀).adjointable |
      S.val ∈ Submodule.span ℂ (range fun p : (K₀).V × (K₀).V => (K₀).rankOne p.1 p.2)} := by
    rw [closure_subtype]
    refine closure_mono (fun S hS => ?_) h
    have ha : S ∈ (K₀).adjointable := by
      obtain ⟨S', -, rfl⟩ := hs hS
      exact S'.property
    exact ⟨⟨S, ha⟩, hS, rfl⟩
  refine hc.closure_subset_iff.mpr (fun S hS => ?_) hm
  obtain ⟨S', hS', he⟩ := hs hS
  rw [mem_ofPred_eq, ← Subtype.ext he]
  exact hS'

theorem act_matrix (g : G) (T : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℂ) (w : (L).V) :
    (tensorN N).act g ((matrixAmp N T).val w) = (matrixAmp N T).val ((tensorN N).act g w) := by
  have he : ((tensorN N).act g).toLinearIsometry.toContinuousLinearMap.comp (matrixAmp N T).val =
      (matrixAmp N T).val.comp ((tensorN N).act g).toLinearIsometry.toContinuousLinearMap := by
    refine HilbertTensor.ext_tmul K₀ H fun v n => ?_
    change (tensorN N).act g ((matrixAmp N T).val (HilbertTensor.tmul K₀ H v n)) =
      (matrixAmp N T).val ((tensorN N).act g (HilbertTensor.tmul K₀ H v n))
    rw [matrixAmp_tmul]
    change HilbertTensor.actionCLM (spinorSpace ℂ G) N g _ =
      (matrixAmp N T).val (HilbertTensor.actionCLM (spinorSpace ℂ G) N g _)
    rw [HilbertTensor.actionCLM_tmul, HilbertTensor.actionCLM_tmul, matrixAmp_tmul]
    rfl
  exact DFunLike.congr_fun he w

theorem act_coeff (g : G) (T S : (K₀).adjointable)
    (h : ∀ n : (K₀).V, N.act g (T.val n) = S.val (N.act g n)) (w : (L).V) :
    (tensorN N).act g ((coeff N T).val w) = (coeff N S).val ((tensorN N).act g w) := by
  have he : ((tensorN N).act g).toLinearIsometry.toContinuousLinearMap.comp (coeff N T).val =
      (coeff N S).val.comp ((tensorN N).act g).toLinearIsometry.toContinuousLinearMap := by
    refine HilbertTensor.ext_tmul K₀ H fun v n => ?_
    change (tensorN N).act g ((coeff N T).val (HilbertTensor.tmul K₀ H v n)) =
      (coeff N S).val ((tensorN N).act g (HilbertTensor.tmul K₀ H v n))
    rw [coeff_tmul]
    change HilbertTensor.actionCLM (spinorSpace ℂ G) N g _ =
      (coeff N S).val (HilbertTensor.actionCLM (spinorSpace ℂ G) N g _)
    rw [HilbertTensor.actionCLM_tmul, HilbertTensor.actionCLM_tmul, coeff_tmul, h]
  exact DFunLike.congr_fun he w

end Bost.KK.Excision.Family
