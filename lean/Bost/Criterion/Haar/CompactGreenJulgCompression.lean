module

public import Bost.Criterion.Haar.CompactGreenJulgFixedModule
public import Bost.Analytic.HilbertModuleCountableGeneration

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

open Set

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)
  (V : Submodule ℂ M.V) (hV : IsClosed (V : Set M.V))
  (hr : ∀ (b : B) (v : V), M.right b v.val ∈ V)
  (p : M.adjointable) (hp : p*p=p) (hs : star p=p)
  (he : (V : Set M.V) = Set.range p.val)

local notation "N" => M.closedModule V hV hr

def closedModuleInclude : (N).V →L[ℂ] M.V := V.subtypeL

def closedModuleProject : M.V →L[ℂ] (N).V :=
  p.val.codRestrict V (fun x => by
    change p.val x ∈ (V : Set M.V)
    rw [he]
    exact ⟨x,rfl⟩)

include hp he in
theorem closedModuleProject_include (x : (N).V) :
    closedModuleProject M V hV hr p he (closedModuleInclude M V hV hr x)=x := by
  apply Subtype.ext
  have hx : x.val ∈ range p.val := by rw [← he]; exact x.property
  obtain ⟨z,hz⟩ := hx
  change p.val x.val=x.val
  rw [← hz]
  exact congrArg (fun T : M.adjointable => T.val z) hp

include hp hs he in
theorem closedModuleProject_adjoint (x : M.V) (y : (N).V) :
    (N).inner (closedModuleProject M V hV hr p he x) y =
      M.inner x (closedModuleInclude M V hV hr y) := by
  change M.inner (p.val x) y.val = M.inner x y.val
  rw [M.isAdjoint_star p,hs]
  have hy : y.val ∈ range p.val := by rw [← he]; exact y.property
  obtain ⟨z,hz⟩ := hy
  rw [← hz]
  exact congrArg (fun T : M.adjointable => M.inner x (T.val z)) hp

theorem closedModuleProject_right (x : M.V) (b : B) :
    closedModuleProject M V hV hr p he (M.right b x) =
      (N).right b (closedModuleProject M V hV hr p he x) :=
  Subtype.ext ((M.isAdjoint_star p).rightLinear x b)

include hp in
theorem closedModuleProject_surjective : Function.Surjective (closedModuleProject M V hV hr p he) := by
  intro x
  exact ⟨closedModuleInclude M V hV hr x,closedModuleProject_include M V hV hr p hp he x⟩

include hp hs in
theorem closedModuleProject_compact (T : M.V →L[ℂ] M.V) (hT : T ∈ M.compactOperators) :
    (closedModuleProject M V hV hr p he).comp (T.comp (closedModuleInclude M V hV hr)) ∈ (N).compactOperators := by
  let F : (M.V →L[ℂ] M.V) →L[ℂ] ((N).V →L[ℂ] (N).V) :=
    (ContinuousLinearMap.compL ℂ (N).V M.V (N).V (closedModuleProject M V hV hr p he)).comp
      ((ContinuousLinearMap.compL ℂ (N).V M.V M.V).flip (closedModuleInclude M V hV hr))
  have hspan : Submodule.span ℂ (range fun xy : M.V × M.V => M.rankOne xy.1 xy.2) ≤
      (N).compactOperators.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have hR : F (M.rankOne x y) =
        (N).rankOne (closedModuleProject M V hV hr p he x) (closedModuleProject M V hV hr p he y) := by
      ext z
      change closedModuleProject M V hV hr p he (M.right (M.inner y z.val) x) =
        (N).right ((N).inner (closedModuleProject M V hV hr p he y) z) (closedModuleProject M V hV hr p he x)
      rw [closedModuleProject_right,closedModuleProject_adjoint M V hV hr p hp hs he]
      rfl
    change F (M.rankOne x y) ∈ (N).compactOperators
    rw [hR]
    exact (N).rankOne_mem_compact _ _
  exact closure_minimal hspan ((N).isClosed_compactOperators.preimage F.continuous) hT

include hp he in
theorem closedModuleProject_countablyGenerated (hM : M.CountablyGenerated) : (N).CountablyGenerated := by
  obtain ⟨v,hv⟩ := hM
  let F := closedModuleProject M V hV hr p he
  let W := (Submodule.span ℂ {z : (N).V | ∃ n b, (N).right b (F (v n))=z}).topologicalClosure
  have h₀ : {z : M.V | ∃ n b, M.right b (v n)=z} ⊆ W.comap F.toLinearMap := by
    rintro _ ⟨n,b,rfl⟩
    change F (M.right b (v n)) ∈ W
    rw [closedModuleProject_right]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,b,rfl⟩)
  refine ⟨fun n => F (v n),fun z => ?_⟩
  obtain ⟨x,rfl⟩ := closedModuleProject_surjective M V hV hr p hp he z
  have hW : IsClosed (W : Set (N).V) := Submodule.isClosed_topologicalClosure _
  exact closure_minimal (Submodule.span_le.mpr h₀) (hW.preimage F.continuous) (hv x)

end Bost.Analytic.HilbertModule
