module

public import Bost.Analytic.RelativeK
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope GenLoop Topology

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {F E K Q : Type*} [NormedRing F] [NormedRing E] [NormedRing K] [NormedRing Q]
    [NormedAlgebra 𝕜 F] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 K] [NormedAlgebra 𝕜 Q]
    {ι : Type} [Fintype ι] [DecidableEq ι] {N : Type}

variable (p : F →A[𝕜] K) (q : E →A[𝕜] Q) (f : F →A[𝕜] E) (k : K →A[𝕜] Q)
    (h : q.comp f = k.comp p) (hf : IsEmbedding f)
    (liftZero : ∀ e, q e = 0 → ∃ a, p a = 0 ∧ f a = e)

def liftNormalizedProj (v : NormalizedProj q ι) : NormalizedProj p ι :=
  (normalizedProjHomeomorph p q f k h hf.injective liftZero hf).symm v

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem liftNormalizedProj_apply (v : NormalizedProj q ι) :
    onProj f (liftNormalizedProj p q f k h hf liftZero v).val = v.val :=
  congrArg Subtype.val
    ((normalizedProjHomeomorph p q f k h hf.injective liftZero hf).apply_symm_apply v)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem liftNormalizedProj_eq (v : NormalizedProj q ι) (u : NormalizedProj p ι)
    (hu : onProj f u.val = v.val) : liftNormalizedProj p q f k h hf liftZero v = u := by
  have he : (normalizedProjHomeomorph p q f k h hf.injective liftZero hf) u = v :=
    Subtype.ext hu
  rw [liftNormalizedProj, ← he, Homeomorph.symm_apply_apply]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem liftNormalizedProj_ref :
    liftNormalizedProj p q f k h hf liftZero (normalizedReference q (ι := ι)) =
      normalizedReference p :=
  liftNormalizedProj_eq p q f k h hf liftZero _ _ (onProj_ref f)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem continuous_liftNormalizedProj :
    Continuous (liftNormalizedProj (ι := ι) p q f k h hf liftZero) :=
  (normalizedProjHomeomorph p q f k h hf.injective liftZero hf).symm.continuous

def liftNormalizedCube (v : Cubes E ι N) (hv : IsNormalized q v) : Cubes F ι N :=
  ⟨⟨fun x => (liftNormalizedProj p q f k h hf liftZero ⟨v x, hv x⟩).val,
    continuous_subtype_val.comp ((continuous_liftNormalizedProj p q f k h hf liftZero).comp
      (v.val.continuous.subtype_mk _))⟩, fun x hx => by
    have he : (⟨v x, hv x⟩ : NormalizedProj q ι) = normalizedReference q := Subtype.ext (v.property x hx)
    change (liftNormalizedProj p q f k h hf liftZero ⟨v x, hv x⟩).val = _
    rw [he, liftNormalizedProj_ref]
    rfl⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem liftNormalizedCube_normalized (v : Cubes E ι N) (hv : IsNormalized q v) :
    IsNormalized p (liftNormalizedCube p q f k h hf liftZero v hv) :=
  fun x => (liftNormalizedProj p q f k h hf liftZero ⟨v x, hv x⟩).property

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem liftNormalizedCube_apply (v : Cubes E ι N) (hv : IsNormalized q v) :
    onCubes f (liftNormalizedCube p q f k h hf liftZero v hv) = v :=
  GenLoop.ext _ _ fun x => liftNormalizedProj_apply p q f k h hf liftZero ⟨v x, hv x⟩

variable (s : Q →A[𝕜] E) (hs : q.comp s = ContinuousAlgHom.id 𝕜 Q)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
include h hf liftZero hs in
theorem liftNormalized_null (u : Cubes F ι N) (hu : IsNormalized p u)
    (hv : GenLoop.Homotopic (onCubes f u) GenLoop.const) :
    GenLoop.Homotopic (Cubes.right ι u) GenLoop.const := by
  obtain ⟨H⟩ := hv
  refine post_hom (fun z => (liftNormalizedProj p q f k h hf liftZero
      (normalizeProj q s hs (H z))).val)
    (continuous_subtype_val.comp ((continuous_liftNormalizedProj p q f k h hf liftZero).comp
      ((continuous_normalizeProj q s hs).comp H.continuous))) ?_ ?_ ?_
  · intro x
    change (liftNormalizedProj p q f k h hf liftZero (normalizeProj q s hs (H (0, x)))).val =
      blockSum (u x) (reference F ι)
    rw [H.apply_zero]
    let w : NormalizedProj p (ι ⊕ ι) := ⟨blockSum (u x) (reference F ι), by
      rw [onBlockSum, hu x, onProj_ref, blockSum_ref]⟩
    have he : onProj f w.val = (normalizeProj q s hs (onProj f (u x))).val := by
      change onProj f (blockSum (u x) (reference F ι)) =
        orderedDifference (onProj f (u x)) (onProj s (onProj q (onProj f (u x))))
      rw [onProj_square p q f k h, hu x, onProj_ref, onProj_ref, orderedDifference_ref,
        onBlockSum, onProj_ref]
    exact congrArg Subtype.val (liftNormalizedProj_eq p q f k h hf liftZero _ w he)
  · intro x
    rw [H.apply_one]
    change (liftNormalizedProj p q f k h hf liftZero
      (normalizeProj q s hs (reference E ι))).val = reference F (ι ⊕ ι)
    rw [normalizeProj_ref, liftNormalizedProj_ref]
    rfl
  · intro t x hx
    have he : H (t,x) = onCubes f u x := H.prop' t x hx
    rw [he]
    change (liftNormalizedProj p q f k h hf liftZero
      (normalizeProj q s hs (onProj f (u x)))).val = reference F (ι ⊕ ι)
    have hu0 : u x = reference F ι := u.property x hx
    rw [hu0, onProj_ref, normalizeProj_ref, liftNormalizedProj_ref]
    rfl

def relativeKMap (j : ℤ) : RelativeK p j →+ RelativeK q j :=
  kernelMap (TopK.map p j) (TopK.map q j) (TopK.map f j) (TopK.map k j)
    (by rw [← TopK.map_comp, ← TopK.map_comp, h])

variable (t : K →A[𝕜] F) (ht : p.comp t = ContinuousAlgHom.id 𝕜 K)
    [NeZero (BottData.c 𝕜)]

include hf liftZero hs ht in
theorem relativeKMap_bijective (j : ℤ) :
    Function.Bijective (relativeKMap p q f k h j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hfx : TopK.map f j x.val = 0 := congrArg Subtype.val hx
    obtain ⟨a, v, hv, he⟩ := relativeK_normalized_family p t ht x.val x.property
    rw [← he, map_classOf] at hfx
    obtain ⟨b, hab, hb⟩ := laterFamily_null (onFamily f v) hfx
    rw [← onFamily_laterFamily] at hb
    let r := laterFamily hab v
    have hn : GenLoop.Homotopic (onCubes f r) GenLoop.const := hb
    have hr := liftNormalized_null p q f k h hf liftZero s hs r
      (normalized_laterFamily p hv hab) hn
    have hz : classOf r = 0 := by
      rw [← classAt_family b r, classAt_expand b (Cubes.Expands.right_block (κ := Width 𝕜 b) r),
        classAt_hom b hr, classAt_const]
    have hval : x.val = 0 := by
      rw [← he, ← classOf_laterFamily hab v]
      exact hz
    exact Subtype.ext hval
  · intro x
    obtain ⟨a, v, hv, he⟩ := relativeK_normalized_family q s hs x.val x.property
    let u : Family 𝕜 F j a := liftNormalizedCube p q f k h hf liftZero v hv
    have hup : onFamily p u = GenLoop.const :=
      onCubes_eq_const_of_normalized p (liftNormalizedCube_normalized p q f k h hf liftZero v hv)
    have hu : TopK.map p j (classOf u) = 0 := by rw [map_classOf, hup, classOf_const]
    have hfu : onFamily f u = v := liftNormalizedCube_apply p q f k h hf liftZero v hv
    refine ⟨⟨classOf u, hu⟩, Subtype.ext ?_⟩
    change TopK.map f j (classOf u) = x.val
    rw [map_classOf, hfu, he]

omit [NeZero (BottData.c 𝕜)] in
theorem relativeKMap_apply (j : ℤ) (x : RelativeK p j) :
    (relativeKMap p q f k h j x).val = TopK.map f j x.val := rfl

def relativeIdealKEquiv (j : ℤ) : RelativeK p j ≃+ RelativeK q j :=
  AddEquiv.ofBijective (relativeKMap p q f k h j)
    (relativeKMap_bijective p q f k h hf liftZero s hs t ht j)

theorem relativeIdealKEquiv_apply (j : ℤ) (x : RelativeK p j) :
    (relativeIdealKEquiv p q f k h hf liftZero s hs t ht j x).val = TopK.map f j x.val := rfl

def relativeIdealKSplit (j : ℤ) : TopK.K 𝕜 E j ≃+ RelativeK p j × TopK.K 𝕜 Q j :=
  (splitK q s hs j).trans
    ((relativeIdealKEquiv p q f k h hf liftZero s hs t ht j).symm.prodCongr (AddEquiv.refl _))

section Crossed

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A)

def crossedIdealKMap (j : ℤ) :=
  relativeKMap (𝕜 := 𝕜) _ _ _ _ (crossedUnitizationSquare α) j

def crossedIdealKEquiv (j : ℤ) :=
  relativeIdealKEquiv (𝕜 := 𝕜) _ _ _ _ (crossedUnitizationSquare α)
    (crossedUnitizationLift_closedEmbedding α).isEmbedding
    (crossedUnitizationLift_of_quotient_zero α)
    (crossedScalarSection α) (crossedScalarQuotient_section α)
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) j

def crossedIdealKSplit (j : ℤ) :=
  relativeIdealKSplit (𝕜 := 𝕜) _ _ _ _ (crossedUnitizationSquare α)
    (crossedUnitizationLift_closedEmbedding α).isEmbedding
    (crossedUnitizationLift_of_quotient_zero α)
    (crossedScalarSection α) (crossedScalarQuotient_section α)
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) j

end Crossed

end Bost.Analytic
