module

public import Bost.Amenable.HigsonKasparovDeformationMatrix
public import Bost.KK.BottDirac.SpinMatrix

@[expose] public noncomputable section

open MeasureTheory ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.Amenable.HigsonKasparov.Deformation

section MatrixOperators

variable {I V : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def matrixInject (j : I) : V →L[ℂ] Amp I V :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => V)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => if j=k then 1 else 0)

omit [Fintype I] [CompleteSpace V] in
theorem matrixInject_apply (j k : I) (x : V) : matrixInject j x k=if j=k then x else 0 := by
  simp [matrixInject]
  split <;> simp_all

def matrixOperatorHom :
    CStarMatrix I I (V →L[ℂ] V) →⋆ₙₐ[ℂ] (Amp I V →L[ℂ] Amp I V) where
  toFun A := opMatrix fun i j => A i j
  map_zero' := ContinuousLinearMap.ext fun _ => PiLp.ext fun _ => by simp [opMatrix_apply]
  map_add' A B := ContinuousLinearMap.ext fun x => PiLp.ext fun i => by
    change opMatrix (fun i j => A i j+B i j) x i=opMatrix (fun i j => A i j) x i+
      opMatrix (fun i j => B i j) x i
    simp only [opMatrix_apply,add_apply,Finset.sum_add_distrib]
  map_mul' A B := opMatrix_mul (fun i j => A i j) (fun i j => B i j)
  map_smul' c A := ContinuousLinearMap.ext fun x => PiLp.ext fun i => by
    change opMatrix (fun i j => c • A i j) x i=c • opMatrix (fun i j => A i j) x i
    simp only [opMatrix_apply,smul_apply,Finset.smul_sum]
  map_star' A := (opMatrix_star (fun i j => A i j)).symm

def matrixOperatorEntry (T : Amp I V →L[ℂ] Amp I V) (i j : I) : V →L[ℂ] V :=
  (PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => V) i).comp (T.comp (matrixInject (I:=I) (V:=V) j))

theorem matrixOperatorEntry_hom (A : CStarMatrix I I (V →L[ℂ] V)) (i j : I) :
    matrixOperatorEntry (matrixOperatorHom (I:=I) (V:=V) A) i j=A i j := by
  apply ContinuousLinearMap.ext
  intro x
  change opMatrix (fun i j => A i j) (matrixInject (I:=I) (V:=V) j x) i=A i j x
  rw [opMatrix_apply,Finset.sum_eq_single j]
  · rw [matrixInject_apply,ite_eq_left rfl]
  · intro k _ h
    rw [matrixInject_apply,ite_eq_right h.symm,map_zero]
  · simp

omit [CompleteSpace V] in
theorem sum_matrixInject (x : Amp I V) : (∑ j, matrixInject (I:=I) (V:=V) j (x j))=x := by
  apply PiLp.ext
  intro i
  change (PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => V) i) (∑ j, matrixInject (I:=I) (V:=V) j (x j))=x i
  rw [map_sum]
  change (∑ j, matrixInject (I:=I) (V:=V) j (x j) i)=x i
  rw [Finset.sum_eq_single i]
  · rw [matrixInject_apply,ite_eq_left rfl]
  · intro j _ hji
    rw [matrixInject_apply,ite_eq_right hji]
  · simp

theorem matrixOperatorHom_entries (T : Amp I V →L[ℂ] Amp I V) :
    matrixOperatorHom (I:=I) (V:=V) (CStarMatrix.ofMatrix (matrixOperatorEntry T))=T := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  change opMatrix (matrixOperatorEntry T) x i=T x i
  rw [opMatrix_apply]
  calc
    _ = (PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => V) i) (T (∑ j, matrixInject (I:=I) (V:=V) j (x j))) := by
      simp only [map_sum]
      rfl
    _ = T x i := by
      rw [sum_matrixInject]
      rfl

def matrixOperatorEquiv :
    CStarMatrix I I (V →L[ℂ] V) ≃⋆ₐ[ℂ] (Amp I V →L[ℂ] Amp I V) :=
  StarAlgEquiv.ofBijective (matrixOperatorHom (I:=I) (V:=V))
    ⟨fun A B h => CStarMatrix.ext fun i j => by
      rw [← matrixOperatorEntry_hom (I:=I) (V:=V) A i j,h,matrixOperatorEntry_hom (I:=I) (V:=V) B],
      fun T => ⟨CStarMatrix.ofMatrix (matrixOperatorEntry T),matrixOperatorHom_entries T⟩⟩

theorem matrixOperatorHom_compact_iff (A : CStarMatrix I I (V →L[ℂ] V)) :
    IsCompactOperator (matrixOperatorHom (I:=I) (V:=V) A) ↔ ∀ i j, IsCompactOperator (A i j) := by
  constructor
  · intro h i j
    rw [← matrixOperatorEntry_hom (I:=I) (V:=V) A i j]
    exact (h.comp_clm (matrixInject (I:=I) (V:=V) j)).clm_comp (PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => V) i)
  · intro h
    let B (i j : I) :=
      (matrixInject (I:=I) (V:=V) i).comp ((A i j).comp (PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => V) j))
    have he : matrixOperatorHom (I:=I) (V:=V) A=∑ i, ∑ j, B i j := by
      apply ContinuousLinearMap.ext
      intro x
      apply PiLp.ext
      intro i
      change opMatrix (fun i j => A i j) x i=(PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => V) i) ((∑ i, ∑ j, B i j) x)
      simp only [opMatrix_apply,sum_apply,map_sum]
      change ∑ j, A i j (x j)=∑ k, ∑ j, matrixInject (I:=I) (V:=V) k (A k j (x j)) i
      simp only [matrixInject_apply]
      symm
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp only [hki,ite_false,Finset.sum_const_zero]
      · simp
    rw [he]
    change _ ∈ compactOperator (RingHom.id ℂ) (Amp I V) (Amp I V)
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      ((h i j).comp_clm (PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => V) j)).clm_comp (matrixInject (I:=I) (V:=V) i)

end MatrixOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : Type*} [Fintype I] [DecidableEq I]

theorem matrixEvaluateAt_compact (t : Time) (A : CStarMatrix I I (DeformationAlgebra E)) :
    IsCompactOperator (matrixOperatorEquiv (I:=I) (V:=L2 E) (matrixEvaluateAt t A)) :=
  (matrixOperatorHom_compact_iff (matrixEvaluateAt t A)).2 fun i j =>
    deformation_compact (A i j).property t

end Bost.Amenable.HigsonKasparov.Deformation
