module

public import Bost.KTheory.Boundary
public import Bost.Analytic.MappingCylinderBanach
public import Bost.Analytic.KHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval
open Topology
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace Bost.KTheory

open Bost.Analytic Bost.Analytic.MappingCylinder

section Exact

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {J B Q : Type*} [NonUnitalNormedRing J] [NonUnitalNormedRing B] [NonUnitalNormedRing Q]
    [NormedSpace 𝕜 J] [NormedSpace 𝕜 B] [NormedSpace 𝕜 Q]
    [IsScalarTower 𝕜 J J] [SMulCommClass 𝕜 J J]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] [CompleteSpace B]

theorem LinearSplitExtension.projK_bijective_iff (X : LinearSplitExtension 𝕜 J B Q) :
    (∀ j, Function.Bijective (X.projK j)) ↔ ∀ j, Subsingleton (NonUnitalK 𝕜 («I» := J) j) := by
  constructor
  · intro h j
    have hz : ∀ w : NonUnitalK 𝕜 («I» := J) j, w = 0 := by
      intro w
      have h1 : X.inclK j w = 0 := by
        apply (h j).1
        rw [map_zero]
        exact (X.exact_incl_proj j (X.inclK j w)).mpr ⟨w, rfl⟩
      obtain ⟨y, rfl⟩ := (X.exact_boundary_incl j w).mp h1
      obtain ⟨z, rfl⟩ := (h (j + 1)).2 y
      exact (X.exact_proj_boundary j _).mpr ⟨z, rfl⟩
    exact ⟨fun u v => (hz u).trans (hz v).symm⟩
  · intro h j
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨w, rfl⟩ := (X.exact_incl_proj j x).mp hx
      rw [Subsingleton.elim w 0, map_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by ring⟩
      intro y
      exact (X.exact_proj_boundary k y).mp (Subsingleton.elim _ _)

theorem LinearSplitExtension.comp_bijective_iff (X : LinearSplitExtension 𝕜 J B Q)
    {P : ℤ → Type*} [∀ j, AddCommMonoid (P j)]
    (g : ∀ j, P j →+ NonUnitalK 𝕜 («I» := B) j)
    (f : ∀ j, P j →+ NonUnitalK 𝕜 («I» := Q) j)
    (hg : ∀ j, Function.Bijective (g j))
    (hfg : ∀ j, f j = (X.projK j).comp (g j)) :
    (∀ j, Function.Bijective (f j)) ↔ ∀ j, Subsingleton (NonUnitalK 𝕜 («I» := J) j) := by
  rw [← X.projK_bijective_iff]
  have hh (j : ℤ) (x : P j) : f j x = X.projK j (g j x) := DFunLike.congr_fun (hfg j) x
  constructor
  · intro h j
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := (hg j).2 a
      obtain ⟨y,rfl⟩ := (hg j).2 b
      apply congrArg (g j)
      apply (h j).1
      simpa only [hh] using hab
    · intro b
      obtain ⟨a,ha⟩ := (h j).2 b
      exact ⟨g j a,(hh j a).symm.trans ha⟩
  · intro h j
    rw [hfg j]
    exact (h j).comp (hg j)

theorem LinearSplitExtension.comp_homotopy_equiv_bijective_iff
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A]
    (X : LinearSplitExtension 𝕜 J B Q)
    (g : A →ₙₐ[𝕜] B) (r : B →ₙₐ[𝕜] A) (f : A →ₙₐ[𝕜] Q)
    (hg : Continuous g) (hr : Continuous r) (hf : Continuous f)
    (hfg : X.proj.comp g = f) (hrg : r.comp g = NonUnitalAlgHom.id 𝕜 A)
    (H : I → (B →ₙₐ[𝕜] B)) (hH : Continuous fun z : I×B => H z.1 z.2)
    (h0 : H 0 = NonUnitalAlgHom.id 𝕜 B) (h1 : H 1 = g.comp r) :
    (∀ j, Function.Bijective (nonUnitalKComparisonMap f hf j)) ↔
      ∀ j, Subsingleton (NonUnitalK 𝕜 («I» := J) j) := by
  apply LinearSplitExtension.comp_bijective_iff X (nonUnitalKComparisonMap g hg)
    (nonUnitalKComparisonMap f hf)
  · intro j
    let G := nonUnitalKComparisonMap g hg j
    let R := nonUnitalKComparisonMap r hr j
    have hRG : R.comp G = AddMonoidHom.id _ := by
      calc
        _ = nonUnitalKComparisonMap (r.comp g) (hr.comp hg) j :=
          (nonUnitalKComparisonMap_comp j g r hg hr (hr.comp hg)).symm
        _ = nonUnitalKComparisonMap (NonUnitalAlgHom.id 𝕜 A) continuous_id j :=
          nonUnitalKComparisonMap_congr j hrg (hr.comp hg) continuous_id
        _ = _ := nonUnitalKComparisonMap_id j continuous_id
    have hHt (t : I) : Continuous (H t) := hH.comp (continuous_const.prodMk continuous_id)
    have hGR : G.comp R = AddMonoidHom.id _ := by
      calc
        _ = nonUnitalKComparisonMap (g.comp r) (hg.comp hr) j :=
          (nonUnitalKComparisonMap_comp j r g hr hg (hg.comp hr)).symm
        _ = nonUnitalKComparisonMap (H 1) (hHt 1) j :=
          nonUnitalKComparisonMap_congr j h1.symm (hg.comp hr) (hHt 1)
        _ = nonUnitalKComparisonMap (H 0) (hHt 0) j :=
          (nonUnitalK_map_eq_of_algHomotopy H hH j).symm
        _ = nonUnitalKComparisonMap (NonUnitalAlgHom.id 𝕜 B) continuous_id j :=
          nonUnitalKComparisonMap_congr j h0 (hHt 0) continuous_id
        _ = _ := nonUnitalKComparisonMap_id j continuous_id
    have hleft : Function.LeftInverse R G := fun x => DFunLike.congr_fun hRG x
    have hright : Function.LeftInverse G R := fun x => DFunLike.congr_fun hGR x
    exact ⟨hleft.injective, hright.surjective⟩
  · intro j
    exact (nonUnitalKComparisonMap_congr j hfg.symm hf (X.continuous_proj.comp hg)).trans
      (nonUnitalKComparisonMap_comp j g X.proj hg X.continuous_proj (X.continuous_proj.comp hg))

end Exact

section Cone

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {A B : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] [CompleteSpace A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    (f : A →ₙₐ[𝕜] B)

def coneExtension : LinearSplitExtension 𝕜 ↥(cone f) ↥(mappingCylinder f) B where
  incl := coneInclusion f
  proj := head f
  isEmbedding_incl := (coneInclusion_isometry f).isEmbedding
  continuous_proj :=
    (continuous_eval_const (0 : I)).comp (continuous_snd.comp continuous_subtype_val)
  proj_incl := head_coneInclusion f
  exact := exists_coneInclusion_preimage f
  sect := headSection f
  continuous_sect := (headSection f).continuous
  sect_zero := map_zero _
  proj_sect := head_headSection f

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
private theorem continuous_cylinderConst (hf : Continuous f) : Continuous (const f) :=
  (continuous_id.prodMk (ContinuousMap.continuous_const'.comp hf)).subtype_mk _

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
private theorem continuous_cylinderProject : Continuous (project f) :=
  continuous_fst.comp continuous_subtype_val

set_option backward.isDefEq.respectTransparency true in
theorem bijective_iff_cone (hf : Continuous f) :
    (∀ j, Function.Bijective (nonUnitalKComparisonMap f hf j)) ↔
      ∀ j, Subsingleton (NonUnitalK 𝕜 («I» := ↥(cone f)) j) := by
  have : CompleteSpace ↥(mappingCylinder f) := (mappingCylinder_closed f hf).completeSpace_coe
  exact LinearSplitExtension.comp_homotopy_equiv_bijective_iff (coneExtension f)
    (const f) (project f) f (continuous_cylinderConst f hf) (continuous_cylinderProject f) hf
    (NonUnitalAlgHom.ext (head_const f)) (NonUnitalAlgHom.ext (project_const f))
    (slide f) (slide_continuous f) (NonUnitalAlgHom.ext (slide_zero f))
    (NonUnitalAlgHom.ext (slide_one f))

set_option backward.isDefEq.respectTransparency true in
theorem bijective_of_cone_subsingleton (hf : Continuous f)
    (h : ∀ j, Subsingleton (NonUnitalK 𝕜 («I»:=↥(cone f)) j)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) :=
  (bijective_iff_cone f hf).mpr h j

end Cone

end Bost.KTheory
