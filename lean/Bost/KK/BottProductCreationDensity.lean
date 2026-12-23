module

public import Bost.KK.BottProductCreationCore
public import Bost.KK.BottDirac.EssentialScalar

@[expose] public noncomputable section

open ContinuousLinearMap Set TopologicalSpace
open scoped ZeroAtInfty InnerProductSpace BoundedContinuousFunction Matrix.Norms.L2Operator

namespace Bost.KK.BottProduct

open Analytic Statement Criterion.Universal Suspension BottClifford BottDirac BottOscillator
open BottTensor BottConnection

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)


local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 Spin
local notation "D" => HS 𝕜
local notation "K" => ActualSpace 𝕜
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb M H
local notation "N" => HilbertTensor.hilb M D
local notation "P" => HilbertTensor.hilb M K
local notation "B" => C₀(openCube 8,A)
local notation "W" => C₀(openCube 8,HilbertModule.V L)
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

theorem sectionRep_dense :
    Dense (Submodule.span 𝕜 (range fun p : B × (N).V => sectionRep X p.1 p.2) : Set (N).V) := by
  let S := (Submodule.span 𝕜 (range fun p : B × (N).V => sectionRep X p.1 p.2)).topologicalClosure
  have hscalar (f : C₀(Euc,𝕜)) (d : D) (a : A) :
      HilbertTensor.tmul M D (rep 𝕜 f.toBCF d) a ∈ S := by
    let F := HilbertTensor.tmul M D (rep 𝕜 f.toBCF d)
    have hspan : Submodule.span 𝕜 (range fun p : A × A => p.1 * star p.2) ≤ S.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨b,c⟩,rfl⟩
      change F (b*star c) ∈ S
      have he : F (b*star c) = sectionRep X (weighted (BottCube.pull (BottCube.homeo 8) f) b)
          (HilbertTensor.tmul M D d (star c)) := by
        rw [sectionRep_weighted,BottCube.pull_symm]
      rw [he]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _),rfl⟩)
    exact closure_minimal (fun z hz => hspan hz)
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)
  have htmul (d : D) (a : A) : HilbertTensor.tmul M D d a ∈ S := by
    let F := (HilbertTensor.tmul M D).flip a
    exact closure_minimal
      (s := range (fun p : C₀(Euc,𝕜) × D => rep 𝕜 p.1.toBCF p.2))
      (by rintro _ ⟨⟨f,v⟩,rfl⟩; exact hscalar f v a)
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
      (dense_rep_range 𝕜 d)
  have hN : Dense (S : Set (N).V) := (HilbertTensor.dense_span_tmul M D).mono (Submodule.span_le.mpr
    (by rintro _ ⟨⟨d,a⟩,rfl⟩; exact htmul d a))
  exact dense_closure.mp hN

theorem creation_dense :
    Dense (Submodule.span 𝕜 (range fun p : W × (N).V => creation X p.1 p.2) : Set (P).V) := by
  let S := (Submodule.span 𝕜 (range fun p : W × (N).V => creation X p.1 p.2)).topologicalClosure
  have hcoord (i : Spin) (f : B) :
      ∃ e : W, ∀ j, sectionCoord X j e = if j = i then f else 0 := by
    let e := constField (HilbertTensor.tmul M H (EuclideanSpace.basisFun Spin 𝕜 i)) f
    refine ⟨e,fun j => ?_⟩
    ext t
    rw [sectionCoord_apply,constField_apply,coord_tmul X j]
    have hb : (EuclideanSpace.basisFun Spin 𝕜 i) j = if j = i then 1 else 0 := by
      rw [← EuclideanSpace.basisFun_inner]
      exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun Spin 𝕜).orthonormal j i)
    rw [hb]
    split <;> simp_all
  have hJ (i : Spin) (x : (N).V) : spinInjectAmp X i x ∈ S := by
    have hspan : Submodule.span 𝕜 (range fun p : B × (N).V => sectionRep X p.1 p.2) ≤
        S.comap (spinInjectAmp X i).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨f,y⟩,rfl⟩
      obtain ⟨e,he⟩ := hcoord i f
      have h : creation X e y = spinInjectAmp X i (sectionRep X f y) := by
        rw [creation_apply]
        simp_rw [he]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      change spinInjectAmp X i (sectionRep X f y) ∈ S
      rw [← h]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _),rfl⟩)
    exact closure_minimal (fun y hy => hspan hy)
      ((Submodule.isClosed_topologicalClosure _).preimage (spinInjectAmp X i).continuous)
      (sectionRep_dense X x)
  have hP (z : (P).V) : z ∈ S := by
    rw [← sum_spinInjectAmp_extract X z]
    exact Submodule.sum_mem _ fun i _ => hJ i _
  exact dense_closure.mp (fun z => subset_closure (hP z))

end Bost.KK.BottProduct
