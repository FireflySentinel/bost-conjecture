module

public import Bost.Analytic.SectionDensity
public import Bost.KTheory.CubeCurrying

@[expose] public noncomputable section

open scoped unitInterval
open ContinuousLinearMap

namespace Bost.LocallyCompact.HaarCrossedProduct

open Analytic KTheory

theorem endpoints_zero_of_dense {P Q R : Type*} [TopologicalSpace P]
    [TopologicalSpace R] [T2Space R] [Zero R] (q : Q → P) (hq : DenseRange q)
    (F : P → C(I,R)) (hF : Continuous F)
    (h : ∀ a, F (q a) 0 = 0 ∧ F (q a) 1 = 0) (a : P) :
    F a 0 = 0 ∧ F a 1 = 0 :=
  isClosed_property hq
    ((isClosed_eq ((continuous_eval_const 0).comp hF) continuous_const).inter
      (isClosed_eq ((continuous_eval_const 1).comp hF) continuous_const)) h a

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A]
  [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

def rectifySection (D : Type*) [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] (a : C(I,D)) :
    ↥(suspensionSections (𝕜 := ℂ) (A := D)) :=
  ⟨a - bothEndpointsSection (𝕜 := ℂ) (a 0,a 1), by
    change a 0 - bothEndpointsSection (𝕜 := ℂ) (a 0,a 1) 0 = 0 ∧
      a 1 - bothEndpointsSection (𝕜 := ℂ) (a 0,a 1) 1 = 0
    simp⟩

theorem continuous_rectifySection (D : Type*) [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] : Continuous (rectifySection D) :=
  (continuous_id.sub ((bothEndpointsSection (𝕜 := ℂ) (A := D)).continuous.comp
    ((continuous_eval_const 0).prodMk (continuous_eval_const 1)))).subtype_mk _

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
theorem rectifySection_val (a : ↥(suspensionSections (𝕜 := ℂ) (A := B))) :
    rectifySection B a.val = a := by
  apply Subtype.ext
  change a.val - bothEndpointsSection (𝕜 := ℂ) (a.val 0,a.val 1) = a.val
  rw [a.property.1,a.property.2,show ((0 : B),(0 : B)) = 0 from rfl,map_zero,sub_zero]

theorem denseRange_suspensionSectionMap (f : A →ₙₐ[ℂ] B) (hf : Continuous f) (hd : DenseRange f) :
    DenseRange (suspensionSectionMap f hf) := by
  let F : C(I,A) →+ C(I,B) :=
    { toFun a := ⟨fun t => f (a t),hf.comp a.continuous⟩
      map_zero' := ContinuousMap.ext fun _ => map_zero f
      map_add' a b := ContinuousMap.ext fun t => map_add f (a t) (b t) }
  have hF : DenseRange F := by
    apply denseRange_of_elementarySections F f hd
    intro h a
    refine ⟨⟨fun t => h t • a,h.continuous.smul continuous_const⟩,?_⟩
    intro t
    change f (h t • a) = h t • f a
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  intro x
  rw [← rectifySection_val x]
  apply map_mem_closure (continuous_rectifySection B) (hF x.val)
  rintro _ ⟨a,rfl⟩
  refine ⟨rectifySection A a,Subtype.ext (ContinuousMap.ext fun t => ?_)⟩
  change f (a t - bothEndpointsSection (𝕜 := ℂ) (a 0,a 1) t) =
    f (a t) - bothEndpointsSection (𝕜 := ℂ) (f (a 0),f (a 1)) t
  rw [map_sub,bothEndpointsSection_apply,bothEndpointsSection_apply,map_add,map_smul,map_smul]

end Bost.LocallyCompact.HaarCrossedProduct
