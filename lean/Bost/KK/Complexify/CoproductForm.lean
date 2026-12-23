module

public import Bost.KK.Complexify.ClassMap
public import Bost.KK.Coproduct.Object

public noncomputable section
open scoped ENNReal
open Complex Set Topology

namespace Bost.KK.Complexify

open Existence Analytic LocallyCompact Statement

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

section Norm
variable {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A]
  [NonUnitalCStarAlgebra B] (R : RealForm A B)

private theorem re_norm (b : B) : ‖R.re b‖ ≤ ‖b‖ := by
  have he : b + R.conj b = (2:ℂ) • R.ι (R.re b) := calc
    _ = (R.ι (R.re b) + I • R.ι (R.im b)) + R.conj b :=
      congrArg (· + R.conj b) (R.decompose b).symm
    _ = _ := by simp only [RealForm.conj,map_neg,smul_neg,two_smul]; abel
  have h := norm_add_le b (R.conj b)
  rw [he,norm_smul,R.norm_ι,R.norm_conj'] at h
  have h₂ : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h₂] at h
  linarith

private theorem im_norm (b : B) : ‖R.im b‖ ≤ ‖b‖ := by
  have he : b - R.conj b = ((2:ℂ)*I) • R.ι (R.im b) := calc
    _ = (R.ι (R.re b) + I • R.ι (R.im b)) - R.conj b :=
      congrArg (· - R.conj b) (R.decompose b).symm
    _ = _ := by simp only [RealForm.conj,map_neg,smul_neg,mul_smul,two_smul]; abel
  have h := norm_sub_le b (R.conj b)
  rw [he,norm_smul,norm_mul,norm_I,mul_one,R.norm_ι,R.norm_conj'] at h
  have h₂ : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h₂] at h
  linarith
end Norm

section Sections
variable {ι : Type} {A B : ι → Type u} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
  [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
  [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]
  [∀ i, NonUnitalNormedRing (B i)] [∀ i, NormedSpace 𝕜' (B i)]
  [∀ i, IsScalarTower 𝕜' (B i) (B i)] [∀ i, SMulCommClass 𝕜' (B i) (B i)]
  (F : ∀ i, A i →+ B i) (hF : ∀ i a, ‖F i a‖ ≤ ‖a‖)

private def mapBounded (x : lp A ∞) : lp B ∞ := by
  refine ⟨fun i => F i (x i),memℓp_infty_iff.mpr ⟨‖x‖,?_⟩⟩
  intro r hr
  obtain ⟨i,hi⟩ := hr
  rw [←hi]
  exact (hF i (x i)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

private theorem mapBounded_norm (x : lp A ∞) : ‖mapBounded F hF x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_le (norm_nonneg _) (fun i =>
    (hF i (x i)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x i))

private theorem mapBounded_continuous : Continuous (mapBounded F hF) := by
  apply LipschitzWith.continuous (K:=1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have hEq : mapBounded F hF x - mapBounded F hF y = mapBounded F hF (x-y) :=
    lp.ext (funext fun i => (map_sub (F i) (x i) (y i)).symm)
  rw [dist_eq_norm,dist_eq_norm,hEq,NNReal.coe_one,one_mul]
  exact mapBounded_norm F hF (x-y)

private def mapSections (x : c0CoefficientSum (𝕜:=𝕜) (A:=A)) : c0CoefficientSum (𝕜:=𝕜') (A:=B) := by
  refine ⟨mapBounded F hF x.val, ?_⟩
  apply closure_minimal (s:= (finitelySupportedCoefficients (𝕜:=𝕜) (A:=A) : Set (lp A ∞)))
    (t:= (mapBounded F hF) ⁻¹' (c0CoefficientSum (𝕜:=𝕜') (A:=B) : Set (lp B ∞))) ?_
    (isClosed_c0CoefficientSum.preimage (mapBounded_continuous F hF)) x.property
  rintro y ⟨s,hs⟩
  apply subset_closure
  refine ⟨s,fun i hi => ?_⟩
  change F i (y i)=0
  rw [show y i=0 from hs i hi,map_zero]

omit [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]
    [∀ i, IsScalarTower 𝕜' (B i) (B i)] [∀ i, SMulCommClass 𝕜' (B i) (B i)] in
private theorem mapSections_norm (x : c0CoefficientSum (𝕜:=𝕜) (A:=A)) :
    ‖mapSections (𝕜:=𝕜) (𝕜':=𝕜') F hF x‖ ≤ ‖x‖ := mapBounded_norm F hF x.val

end Sections

section Form
variable {G : Type v} [Group G] [TopologicalSpace G] {ι : Type} [Countable ι] (X : ι → Obj.{u} ℝ G)

local notation "R" => GAlgebra.carrier (Obj.alg (Coproduct.obj X))
local notation "C" => GAlgebra.carrier (Obj.alg (Coproduct.obj (obj ∘ X)))

local instance complexSumReal : NormedSpace ℝ C := NormedSpace.complexToReal
local instance complexCoefficientReal (i : ι) : NormedSpace ℝ (obj (X i)).alg.carrier := NormedSpace.complexToReal

private theorem realSum_ext {p q : R} (h : ∀ i,p.val i=q.val i) : p=q := Subtype.ext (lp.ext (funext h))
private theorem complexSum_ext {p q : C} (h : ∀ i,p.val i=q.val i) : p=q := Subtype.ext (lp.ext (funext h))

private def sumIncl : R →⋆ₙₐ[ℝ] C where
  toFun := mapSections (fun i => (asData (form (X i))).j) (fun i x => le_of_eq ((form (X i)).norm_ι x))
  map_zero' := complexSum_ext X fun i => map_zero (form (X i)).ι
  map_add' _ _ := complexSum_ext X fun i => map_add (form (X i)).ι _ _
  map_smul' _ _ := complexSum_ext X fun i => map_smul (form (X i)).ι _ _
  map_mul' _ _ := complexSum_ext X fun i => map_mul (form (X i)).ι _ _
  map_star' _ := complexSum_ext X fun i => map_star (form (X i)).ι _

omit [Countable ι] in
private theorem lpNorm_eq {A B : ι → Type u} [∀ i, NormedAddCommGroup (A i)]
    [∀ i, NormedAddCommGroup (B i)] {p : lp A ∞} {q : lp B ∞} (h : ∀ i,‖q i‖=‖p i‖) : ‖q‖=‖p‖ := by
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (norm_nonneg p) fun i =>
      (h i).trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero p i)
  · exact lp.norm_le_of_forall_le (norm_nonneg q) fun i =>
      (h i).symm.trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero q i)

private def sumPart (F : ∀ i, (obj (X i)).alg.carrier →L[ℝ] (X i).alg.carrier)
    (hF : ∀ i a, ‖F i a‖ ≤ ‖a‖) : C →L[ℝ] R :=
  let g : C → R := mapSections (fun i => (F i).toLinearMap.toAddMonoidHom) hF
  LinearMap.mkContinuous
    { toFun := g
      map_add' _ _ := realSum_ext X fun i => map_add (F i) _ _
      map_smul' _ _ := realSum_ext X fun i => map_smul (F i) _ _ }
    1 (fun p => by
      change ‖g p‖ ≤ 1*‖p‖
      rw [one_mul]
      exact mapSections_norm (𝕜:=ℂ) (𝕜':=ℝ) (fun i => (F i).toLinearMap.toAddMonoidHom) hF p)

private def sumRe : C →L[ℝ] R := sumPart X (fun i => (form (X i)).re) (fun i => re_norm (form (X i)))
private def sumIm : C →L[ℝ] R := sumPart X (fun i => (form (X i)).im) (fun i => im_norm (form (X i)))

def coproductRealForm : RealForm R C where
  ι := sumIncl X
  norm_ι p := lpNorm_eq (p:=p.val) (q:=(sumIncl X p).val) fun i => (form (X i)).norm_ι _
  re := sumRe X
  im := sumIm X
  re_ι _ := realSum_ext X fun i => (form (X i)).re_ι _
  im_ι _ := realSum_ext X fun i => (form (X i)).im_ι _
  re_I _ := realSum_ext X fun i => (form (X i)).re_I _
  im_I _ := realSum_ext X fun i => (form (X i)).im_I _
  decompose _ := complexSum_ext X fun i => (form (X i)).decompose _
  norm_conj p := by
    exact lpNorm_eq (p:=p.val) (q:=(sumIncl X (sumRe X p)+ I • sumIncl X (-sumIm X p)).val)
      (fun i => (form (X i)).norm_conj (p.val i))

theorem coproductRealForm_compat :
    IsCompat (asData (coproductRealForm X)) (Coproduct.obj X).alg.action (Coproduct.obj (obj ∘ X)).alg.action :=
  fun g p => complexSum_ext X fun i => compat (X i) g (p.val i)

end Form
end Bost.KK.Complexify
