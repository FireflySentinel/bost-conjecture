module

public import Bost.KTheory.Wood
public import Bost.KTheory.Homotopy
public import Bost.KTheory.Cone
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped unitInterval
open Topology
set_option backward.isDefEq.respectTransparency false

namespace Bost.KTheory

open Bost.Analytic Bost.Analytic.MappingCylinder

local instance (priority := high) cplxTopology (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] : TopologicalSpace (Cplx V) :=
  let : NormedAddCommGroup (Cplx V) := Cplx.instNormedAddCommGroup
  (NormedAddCommGroup.toMetricSpace (E:=Cplx V)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance (priority := high) coneScalarTower {𝕜 A B : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (f : A →ₙₐ[𝕜] B) : IsScalarTower 𝕜 ↥(cone f) ↥(cone f) :=
  ⟨fun r x y => Subtype.ext (Subtype.ext (smul_assoc r x.val.val y.val.val))⟩

local instance (priority := high) coneSMulCommClass {𝕜 A B : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (f : A →ₙₐ[𝕜] B) : SMulCommClass 𝕜 ↥(cone f) ↥(cone f) :=
  ⟨fun r x y => Subtype.ext (Subtype.ext (smul_comm r x.val.val y.val.val))⟩

theorem descent_subsingleton {X : Type*} [NonUnitalNormedRing X] [NormedSpace ℝ X]
    [IsScalarTower ℝ X X] [SMulCommClass ℝ X X] [CompleteSpace X]
    (h : ∀ j, Subsingleton (NonUnitalK ℂ («I» := Cplx X) j)) (j : ℤ) :
    Subsingleton (NonUnitalK ℝ («I» := X) j) :=
  real_subsingleton_of_complexification h j

section ComplexCone

variable {E F : Type*} [NonUnitalNormedRing E] [NormedSpace ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [NonUnitalNormedRing F]
    [NormedSpace ℝ F] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F]
    (f : E →ₙₐ[ℝ] F)

private def coneCplxPoint (z : Cplx ↥(cone f)) : Cplx E :=
  ⟨z.re.val.val.1, z.im.val.val.1⟩

private def coneCplxPath (z : Cplx ↥(cone f)) : C(I, Cplx F) :=
  ⟨fun t => ⟨z.re.val.val.2 t, z.im.val.val.2 t⟩,
    Cplx.continuous_mk z.re.val.val.2.continuous z.im.val.val.2.continuous⟩

private def coneCplxFun (z : Cplx ↥(cone f)) : ↥(cone (Cplx.map f)) where
  val := ⟨(coneCplxPoint f z, coneCplxPath f z), Cplx.ext z.re.val.property z.im.val.property⟩
  property := Cplx.ext z.re.property z.im.property

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
private theorem coneCplx_ext {z w : ↥(cone (Cplx.map f))}
    (hE : z.val.val.1 = w.val.val.1) (hF : ∀ t, z.val.val.2 t = w.val.val.2 t) : z = w :=
  Subtype.ext (Subtype.ext (Prod.ext hE (ContinuousMap.ext hF)))

private def coneCplxMap : Cplx ↥(cone f) →ₙₐ[ℂ] ↥(cone (Cplx.map f)) where
  toFun := coneCplxFun f
  map_smul' z a := by
    apply coneCplx_ext f
    · rfl
    · intro t; rfl
  map_zero' := by
    apply coneCplx_ext f
    · rfl
    · intro t; rfl
  map_add' a b := by
    apply coneCplx_ext f
    · rfl
    · intro t; rfl
  map_mul' a b := by
    apply coneCplx_ext f
    · rfl
    · intro t; rfl

private def coneRe (z : ↥(cone (Cplx.map f))) : ↥(cone f) where
  val := ⟨(z.val.val.1.re,
    ⟨fun t => (z.val.val.2 t).re, Cplx.continuous_re.comp z.val.val.2.continuous⟩),
    congrArg Cplx.re z.val.property⟩
  property := congrArg Cplx.re z.property

private def coneIm (z : ↥(cone (Cplx.map f))) : ↥(cone f) where
  val := ⟨(z.val.val.1.im,
    ⟨fun t => (z.val.val.2 t).im, Cplx.continuous_im.comp z.val.val.2.continuous⟩),
    congrArg Cplx.im z.val.property⟩
  property := congrArg Cplx.im z.property

private def coneCplxInv (z : ↥(cone (Cplx.map f))) : Cplx ↥(cone f) :=
  ⟨coneRe f z, coneIm f z⟩

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
private theorem coneCplx_leftInverse : Function.LeftInverse (coneCplxInv f) (coneCplxMap f) := by
  intro z
  apply Cplx.ext <;> apply Subtype.ext <;> apply Subtype.ext <;>
    exact Prod.ext rfl (ContinuousMap.ext fun _ => rfl)

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
private theorem coneCplx_rightInverse : Function.RightInverse (coneCplxInv f) (coneCplxMap f) := by
  intro z
  apply coneCplx_ext f
  · exact Cplx.ext rfl rfl
  · intro t; exact Cplx.ext rfl rfl

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
private theorem continuous_coneCplxMap : Continuous (coneCplxMap f) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have he : Continuous fun z : ↥(cone f) => z.val.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hp : Continuous fun z : ↥(cone f) => z.val.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine (Cplx.continuous_mk (he.comp Cplx.continuous_re)
    (he.comp Cplx.continuous_im)).prodMk ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Cplx.continuous_mk
    (continuous_eval.comp ((hp.comp (Cplx.continuous_re.comp continuous_fst)).prodMk continuous_snd))
    (continuous_eval.comp ((hp.comp (Cplx.continuous_im.comp continuous_fst)).prodMk continuous_snd))

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
private theorem continuous_coneRe : Continuous (coneRe f) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have he : Continuous fun z : ↥(cone (Cplx.map f)) => z.val.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hp : Continuous fun z : ↥(cone (Cplx.map f)) => z.val.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine (Cplx.continuous_re.comp he).prodMk ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Cplx.continuous_re.comp (continuous_eval.comp ((hp.comp continuous_fst).prodMk continuous_snd))

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
private theorem continuous_coneIm : Continuous (coneIm f) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have he : Continuous fun z : ↥(cone (Cplx.map f)) => z.val.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hp : Continuous fun z : ↥(cone (Cplx.map f)) => z.val.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine (Cplx.continuous_im.comp he).prodMk ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Cplx.continuous_im.comp (continuous_eval.comp ((hp.comp continuous_fst).prodMk continuous_snd))

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
private theorem coneCplx_embedding : IsEmbedding (coneCplxMap f) :=
  (coneCplx_leftInverse f).isEmbedding
    (Cplx.continuous_mk (continuous_coneRe f) (continuous_coneIm f)) (continuous_coneCplxMap f)

end ComplexCone

private theorem nonUnitalK_vanishing_transfer {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] {D R : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [NonUnitalNormedRing R] [NormedSpace 𝕜 R]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (f : D →ₙₐ[𝕜] R) (hf : IsEmbedding f) (hs : Function.Surjective f)
    (h : ∀ j, Subsingleton (NonUnitalK 𝕜 («I»:=R) j)) (j : ℤ) :
    Subsingleton (NonUnitalK 𝕜 («I»:=D) j) := by
  have he := nonUnitalKComparisonMap_bijective f hf hs hf.continuous j
  exact ⟨fun a b => he.1 ((h j).elim _ _)⟩

private theorem descent_bijective_of_complexified_cone
    {E F : Type*} [NonUnitalNormedRing E] [NormedSpace ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
    [NonUnitalNormedRing F] [NormedSpace ℝ F] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F] [CompleteSpace F]
    (f : E →ₙₐ[ℝ] F) (hf : Continuous f)
    (h : ∀ k, Subsingleton (NonUnitalK ℂ («I» := Cplx ↥(cone f)) k)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  have : CompleteSpace ↥(mappingCylinder f) := (mappingCylinder_closed f hf).completeSpace_coe
  have hc : CompleteSpace ↥(cone f) := (cone_closed f).completeSpace_coe
  let V := ↥(cone f)
  let hV : NonUnitalNormedRing V := inferInstanceAs (NonUnitalNormedRing ↥(cone f))
  let hVS : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ ↥(cone f))
  have hVT : IsScalarTower ℝ V V := coneScalarTower f
  have hVC : SMulCommClass ℝ V V := coneSMulCommClass f
  have hr : ∀ k, Subsingleton (NonUnitalK ℝ («I» := ↥(cone f)) k) := by
    intro k
    exact @descent_subsingleton V hV hVS hVT hVC hc h k
  exact bijective_of_cone_subsingleton (𝕜:=ℝ) (A:=E) (B:=F) f hf hr j

set_option backward.isDefEq.respectTransparency true in
private theorem descent_bijective_of_coneComparison
    {E F D R : Type*} [NonUnitalNormedRing E] [NormedSpace ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
    [NonUnitalNormedRing F] [NormedSpace ℝ F] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F] [CompleteSpace F]
    [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [CompleteSpace D]
    [NonUnitalNormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [CompleteSpace R]
    (f : E →ₙₐ[ℝ] F) (hf : Continuous f) (g : D →ₙₐ[ℂ] R) (hg : Continuous g)
    (φ : Cplx ↥(cone f) →ₙₐ[ℂ] ↥(cone g)) (hφ : IsEmbedding φ) (hφs : Function.Surjective φ)
    (h : ∀ j, Function.Bijective (nonUnitalKComparisonMap g hg j)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  have hc := bijective_iff_cone (𝕜:=ℂ) (A:=D) (B:=R) g hg
  have hcone := hc.mp h
  have hCplx : ∀ k, Subsingleton (NonUnitalK ℂ («I» := Cplx ↥(cone f)) k) :=
    nonUnitalK_vanishing_transfer φ hφ hφs hcone
  exact descent_bijective_of_complexified_cone f hf hCplx j

theorem descent_bijective {E F : Type*} [NonUnitalNormedRing E] [NormedSpace ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E] [NonUnitalNormedRing F]
    [NormedSpace ℝ F] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F] [CompleteSpace F]
    (f : E →ₙₐ[ℝ] F) (hf : Continuous f)
    (h : ∀ j, Function.Bijective
      (nonUnitalKComparisonMap (Cplx.map f) (Cplx.continuous_map f hf) j)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  exact descent_bijective_of_coneComparison f hf (Cplx.map f) (Cplx.continuous_map f hf)
    (coneCplxMap f) (coneCplx_embedding f) (coneCplx_rightInverse f).surjective h j

end Bost.KTheory
