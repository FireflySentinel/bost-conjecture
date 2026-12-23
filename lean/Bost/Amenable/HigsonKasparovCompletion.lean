module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.UniformRing

@[expose] public noncomputable section

open Function Topology UniformSpace

namespace Bost.Amenable.HigsonKasparov

namespace AlgebraCompletion

variable (A : Type*) [NonUnitalNormedRing A]

abbrev Carrier := Completion A

instance completionMul : Mul (Carrier A) :=
  ⟨curry ((Completion.isDenseInducing_coe.prodMap Completion.isDenseInducing_coe).extend
    ((↑) ∘ uncurry ((· * ·) : A → A → A)))⟩

variable {A}

theorem coe_mul (a b : A) : ((a*b:A) : Carrier A) = (a:Carrier A)*(b:Carrier A) :=
  ((Completion.isDenseInducing_coe.prodMap Completion.isDenseInducing_coe).extend_eq
      ((Completion.continuous_coe A).comp (@continuous_mul A _ _ _)) (a,b)).symm

instance completionContinuousMul : ContinuousMul (Carrier A) where
  continuous_mul := by
    let m := (AddMonoidHom.mul : A →+ A →+ A).compr₂ Completion.toCompl
    have h : Continuous fun p : A × A => m p.1 p.2 := (Completion.continuous_coe A).comp continuous_mul
    have d : IsDenseInducing (Completion.toCompl : A → Carrier A) := Completion.isDenseInducing_coe
    exact (d.extend_Z_bilin d h : _)

instance completionRing : NonUnitalRing (Carrier A) where
  zero_mul x := Completion.induction_on x (isClosed_eq (by fun_prop) continuous_const)
    (fun a => by rw [← Completion.coe_zero,← coe_mul,zero_mul])
  mul_zero x := Completion.induction_on x (isClosed_eq (by fun_prop) continuous_const)
    (fun a => by rw [← Completion.coe_zero,← coe_mul,mul_zero])
  mul_assoc x y z := Completion.induction_on₃ x y z (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b c => by simp only [← coe_mul,mul_assoc])
  left_distrib x y z := Completion.induction_on₃ x y z (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b c => by simp only [← Completion.coe_add,← coe_mul,mul_add])
  right_distrib x y z := Completion.induction_on₃ x y z (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b c => by simp only [← Completion.coe_add,← coe_mul,add_mul])

instance completionNormedRing : NonUnitalNormedRing (Carrier A) where
  __ : NormedAddCommGroup (Carrier A) := inferInstance
  __ : NonUnitalRing (Carrier A) := completionRing
  norm_mul_le x y := Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop))
    (fun a b => by simpa only [← coe_mul,Completion.norm_coe] using norm_mul_le a b)

variable [StarRing A] [CStarRing A] [NormedSpace ℂ A] [StarModule ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]

instance completionStar : Star (Carrier A) := ⟨Completion.map (star : A → A)⟩

omit [NormedSpace ℂ A] [StarModule ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
theorem coe_star (a : A) : ((star a : A) : Carrier A) = star (a : Carrier A) :=
  (Completion.map_coe star_isometry.uniformContinuous a).symm

instance completionContinuousStar : ContinuousStar (Carrier A) where
  continuous_star := Completion.continuous_map

instance completionStarRing : StarRing (Carrier A) where
  star_involutive x := Completion.induction_on x (isClosed_eq (by fun_prop) continuous_id)
    (fun a => by simp only [← coe_star,star_star])
  star_mul x y := Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by simp only [← coe_mul,← coe_star,star_mul])
  star_add x y := Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by simp only [← Completion.coe_add,← coe_star,star_add])

instance completionCStarRing : CStarRing (Carrier A) where
  norm_mul_self_le x := Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop))
    (fun a => by simpa only [← coe_star,← coe_mul,Completion.norm_coe] using CStarRing.norm_mul_self_le a)

omit [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
theorem star_smul_completion (z : ℂ) (x : Carrier A) : star (z • x) = star z • star x := by
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_eq (continuous_star.comp (continuous_const_smul z))
      ((continuous_const_smul (star z)).comp continuous_star)
  · intro a
    simp only [← Completion.coe_smul,← coe_star,star_smul]

instance completionStarModule : StarModule ℂ (Carrier A) where
  star_smul := star_smul_completion

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [IsScalarTower ℂ A A] in
theorem mul_smul_completion (z : ℂ) (x y : Carrier A) : z • (x*y) = x*(z • y) := by
  refine Completion.induction_on₂ x y ?_ ?_
  · apply isClosed_eq
    · exact (continuous_const_smul z).comp (continuous_fst.mul continuous_snd)
    · exact continuous_fst.mul ((continuous_const_smul z).comp continuous_snd)
  · intro a b
    simp only [← coe_mul,← Completion.coe_smul,mul_smul_comm]

instance completionSmulCommClass : SMulCommClass ℂ (Carrier A) (Carrier A) where
  smul_comm := mul_smul_completion

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [SMulCommClass ℂ A A] in
theorem smul_mul_completion (z : ℂ) (x y : Carrier A) : (z • x)*y = z • (x*y) := by
  refine Completion.induction_on₂ x y ?_ ?_
  · apply isClosed_eq
    · exact ((continuous_const_smul z).comp continuous_fst).mul continuous_snd
    · exact (continuous_const_smul z).comp (continuous_fst.mul continuous_snd)
  · intro a b
    simp only [← coe_mul,← Completion.coe_smul,smul_mul_assoc]

instance completionIsScalarTower : IsScalarTower ℂ (Carrier A) (Carrier A) where
  smul_assoc := smul_mul_completion

instance completionCStar : NonUnitalCStarAlgebra (Carrier A) where

def coeHom : A →⋆ₙₐ[ℂ] Carrier A where
  toFun := (↑)
  map_zero' := Completion.coe_zero
  map_add' := Completion.coe_add
  map_mul' := coe_mul
  map_smul' := Completion.coe_smul
  map_star' := coe_star

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
theorem coe_isometry : Isometry ((↑) : A → Carrier A) :=
  (Completion.toComplₗᵢ : A →ₗᵢ[ℂ] Completion A).isometry

omit [StarRing A] [CStarRing A] [NormedSpace ℂ A] [StarModule ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
theorem coe_dense : DenseRange ((↑) : A → Carrier A) := Completion.denseRange_coe

variable {B : Type*} [NonUnitalCStarAlgebra B]

omit [CStarRing A] [StarModule ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
theorem uniformContinuous_starAlgHom (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) : UniformContinuous f :=
  uniformContinuous_addMonoidHom_of_continuous (f := f.toAddMonoidHom) hf

def extendHom (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) : Carrier A →⋆ₙₐ[ℂ] B where
  toFun := Completion.extension f
  map_zero' := by
    rw [← Completion.coe_zero,Completion.extension_coe (uniformContinuous_starAlgHom f hf),map_zero]
  map_add' x y := Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by simp only [← Completion.coe_add,Completion.extension_coe (uniformContinuous_starAlgHom f hf),map_add])
  map_mul' x y := Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by simp only [← coe_mul,Completion.extension_coe (uniformContinuous_starAlgHom f hf),map_mul])
  map_smul' z x := by
    let F := Completion.extension f
    have hF : Continuous F := Completion.continuous_extension
    change F (z • x) = z • F x
    refine Completion.induction_on x ?_ ?_
    · exact isClosed_eq (hF.comp (continuous_const_smul z)) ((continuous_const_smul z).comp hF)
    · intro a
      have ha (b : A) : F (b : Carrier A) = f b := Completion.extension_coe (uniformContinuous_starAlgHom f hf) b
      rw [← Completion.coe_smul,ha,ha,map_smul]
  map_star' x := by
    let F := Completion.extension f
    have hF : Continuous F := Completion.continuous_extension
    change F (star x) = star (F x)
    refine Completion.induction_on x ?_ ?_
    · exact isClosed_eq (hF.comp continuous_star) (continuous_star.comp hF)
    · intro a
      have ha (b : A) : F (b : Carrier A) = f b := Completion.extension_coe (uniformContinuous_starAlgHom f hf) b
      rw [← coe_star,ha,ha,map_star]

omit [StarModule ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
theorem extendHom_coe (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) (a : A) :
    extendHom f hf (a : Carrier A) = f a := Completion.extension_coe (uniformContinuous_starAlgHom f hf) a

omit [CStarRing A] [StarModule ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
theorem continuous_of_contracting (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 (fun a => by rw [one_mul]; exact hf a)

end AlgebraCompletion

end Bost.Amenable.HigsonKasparov
