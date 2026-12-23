module

public import Bost.Amenable.HigsonKasparovDeformationCoefficients
public import Bost.Amenable.HigsonKasparovDeformationSpinor
public import Bost.KK.BottProductSections

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap Bost.KK.BottDirac
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

section MatrixField

variable {X I B : Type*} [TopologicalSpace X] [Fintype I] [NonUnitalCStarAlgebra B]
  [PartialOrder B] [StarOrderedRing B]

def c0CStarMatrix : CStarMatrix I I C₀(X,B) →⋆ₙₐ[ℂ] C₀(X,CStarMatrix I I B) where
  toFun M := ⟨⟨fun t => CStarMatrix.ofMatrix (fun i j => M i j t),
      CStarMatrix.ofMatrixL.continuous.comp (continuous_pi fun i => continuous_pi fun j => (M i j).continuous)⟩,by
    have he : Tendsto (fun t : X => (fun i j => M i j t : Matrix I I B)) (cocompact X)
        (𝓝 0) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (M i j).zero_at_infty'
    have h := (CStarMatrix.ofMatrixL (A:=B) (m:=I) (n:=I)).continuous.tendsto 0
    rw [map_zero] at h
    exact h.comp he⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl
  map_mul' M N := by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply CStarMatrix.ext
    intro i j
    let ev : C₀(X,B) →+ B := ⟨⟨fun g => g t,rfl⟩,fun _ _ => rfl⟩
    change ev (∑ k, M i k*N k j)=∑ k, M i k t*N k j t
    exact map_sum ev (fun k => M i k*N k j) Finset.univ

theorem c0CStarMatrix_surjective : Function.Surjective (c0CStarMatrix (X:=X) (I:=I) (B:=B)) := by
  intro f
  let e : CStarMatrix I I B ≃L[ℂ] (I → I → B) := CStarMatrix.ofMatrixL.symm
  have hu (i j : I) : Continuous fun t => e (f t) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (e.continuous.comp f.continuous))
  have hz (i j : I) : Tendsto (fun t => e (f t) i j) (cocompact X) (𝓝 0) := by
    have h := (((continuous_apply j).comp ((continuous_apply i).comp e.continuous)).tendsto
      (0 : CStarMatrix I I B))
    have h0 : e (0 : CStarMatrix I I B) i j=0 := by
      rw [map_zero]
      rfl
    change Tendsto (fun M : CStarMatrix I I B => e M i j) (𝓝 0) (𝓝 (e 0 i j)) at h
    rw [h0] at h
    exact h.comp f.zero_at_infty'
  let u (i j : I) : C₀(X,B) := ⟨⟨fun t => e (f t) i j,hu i j⟩,hz i j⟩
  exact ⟨CStarMatrix.ofMatrix u,ZeroAtInftyContinuousMap.ext fun _ => CStarMatrix.ext fun _ _ => rfl⟩

end MatrixField

section Point

variable {X Y I A B D V : Type*} [MetricSpace X] [MetricSpace Y] [LocallyCompactSpace X]
  [LocallyCompactSpace Y] [Fintype I] [DecidableEq I]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra D]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def c0UncurryStarHom : C₀(Y,C₀(X,D)) →⋆ₙₐ[ℂ] C₀(Y × X,D) where
  toFun := Bost.KK.BottCube.uncurryC0
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] in
theorem c0UncurryStarHom_surjective :
    Function.Surjective (c0UncurryStarHom (X:=X) (Y:=Y) (D:=D)) :=
  (Bost.KK.BottCube.curryEquiv (X:=Y) (Y:=X) (V:=D) (𝕜:=ℂ)).symm.surjective

def c0CStarMatrixMap (φ : CStarMatrix I I B →⋆ₙₐ[ℂ] D) :
    CStarMatrix I I C₀(X,B) →⋆ₙₐ[ℂ] C₀(X,D) :=
  (mapDeformationC0 φ).comp c0CStarMatrix

omit [DecidableEq I] in
theorem c0CStarMatrixMap_surjective
    (φ : CStarMatrix I I B →⋆ₙₐ[ℂ] D) (h : Function.Surjective φ) :
    Function.Surjective (c0CStarMatrixMap (X:=X) φ) :=
  (mapDeformationC0_surjective φ h).comp c0CStarMatrix_surjective

def c0PullbackStarHom {Z : Type*} [TopologicalSpace Z] (e : Z ≃ₜ Y × X) :
    C₀(Y × X,D) →⋆ₙₐ[ℂ] C₀(Z,D) where
  toFun f := f.comp e.toCocompactMap
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [LocallyCompactSpace X] [LocallyCompactSpace Y] in
theorem c0PullbackStarHom_surjective {Z : Type*} [TopologicalSpace Z] (e : Z ≃ₜ Y × X) :
    Function.Surjective (c0PullbackStarHom (D:=D) e) := by
  intro f
  refine ⟨f.comp e.symm.toCocompactMap,ZeroAtInftyContinuousMap.ext fun x => ?_⟩
  change f (e.symm (e x))=f x
  rw [Homeomorph.symm_apply_apply]

def suspendedMatrixPoint {Z : Type*} [TopologicalSpace Z] (ev : A →⋆ₙₐ[ℂ] C₀(X,B))
    (φ : CStarMatrix I I B →⋆ₙₐ[ℂ] D) (e : Z ≃ₜ Y × X) :
    C₀(Y,CStarMatrix I I A) →⋆ₙₐ[ℂ] C₀(Z,D) :=
  (c0PullbackStarHom e).comp (c0UncurryStarHom.comp
    (mapDeformationC0 ((c0CStarMatrixMap φ).comp (CStarMatrix.mapₙₐ ev))))

omit [DecidableEq I] in
theorem suspendedMatrixPoint_surjective {Z : Type*} [TopologicalSpace Z]
    (ev : A →⋆ₙₐ[ℂ] C₀(X,B)) (φ : CStarMatrix I I B →⋆ₙₐ[ℂ] D) (e : Z ≃ₜ Y × X)
    (hev : Function.Surjective ev) (hφ : Function.Surjective φ) :
    Function.Surjective (suspendedMatrixPoint ev φ e) := by
  have h : Function.Surjective ((c0CStarMatrixMap φ).comp (CStarMatrix.mapₙₐ (n:=I) ev)) := by
    refine (c0CStarMatrixMap_surjective φ hφ).comp fun M => ?_
    choose x hx using fun i j => hev (M i j)
    exact ⟨CStarMatrix.ofMatrix x,CStarMatrix.ext hx⟩
  exact (c0PullbackStarHom_surjective e).comp
    (c0UncurryStarHom_surjective.comp (mapDeformationC0_surjective _ h))

def suspendedMatrixOperator (ev : A →⋆ₙₐ[ℂ] (V →L[ℂ] V))
    [PartialOrder (V →L[ℂ] V)] [StarOrderedRing (V →L[ℂ] V)] :
    C₀(Y,CStarMatrix I I A) →⋆ₙₐ[ℂ] C₀(Y,Amp I V →L[ℂ] Amp I V) :=
  mapDeformationC0 ((matrixOperatorEquiv (I:=I) (V:=V)).toNonUnitalStarAlgHom.comp
    (CStarMatrix.mapₙₐ ev))

omit [LocallyCompactSpace Y] in
theorem suspendedMatrixOperator_compact (ev : A →⋆ₙₐ[ℂ] (V →L[ℂ] V))
    [PartialOrder (V →L[ℂ] V)] [StarOrderedRing (V →L[ℂ] V)] (h : ∀ a, IsCompactOperator (ev a))
    (x : C₀(Y,CStarMatrix I I A)) (t : Y) : IsCompactOperator (suspendedMatrixOperator ev x t) :=
  (matrixOperatorHom_compact_iff (I:=I) (V:=V) (CStarMatrix.mapₙₐ ev (x t))).2 fun i j => h (x t i j)

end Point

end Bost.Amenable.HigsonKasparov.Deformation
