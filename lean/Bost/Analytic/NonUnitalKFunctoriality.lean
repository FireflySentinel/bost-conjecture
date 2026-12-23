module

public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section
open WithLp

namespace Bost.Analytic

theorem subsingleton_nonUnitalK_of_subsingleton {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [Subsingleton A] (j : ℤ) :
    Subsingleton (NonUnitalK 𝕜 (I := A) j) := by
  let q := scalarQuotient 𝕜 (I := A)
  let s := scalarSection 𝕜 (I := A)
  have h : s.comp q = ContinuousAlgHom.id 𝕜 _ := by
    apply ContinuousAlgHom.ext
    intro x
    apply ofLp_injective 1
    exact Unitization.ext rfl (Subsingleton.elim _ _)
  have hz (x : NonUnitalK 𝕜 (I := A) j) : x = 0 := by
    apply Subtype.ext
    calc
      x.val = TopK.map (s.comp q) j x.val := by rw [h, TopK.map_id, AddMonoidHom.id_apply]
      _ = TopK.map s j (TopK.map q j x.val) := by rw [TopK.map_comp, AddMonoidHom.comp_apply]
      _ = 0 := by rw [show TopK.map q j x.val = 0 from x.property, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

section NonUnitalFunctoriality

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {A B D : Type*} [NonUnitalNormedRing A] [NonUnitalNormedRing B] [NonUnitalNormedRing D]
    [NormedSpace 𝕜 A] [NormedSpace 𝕜 B] [NormedSpace 𝕜 D]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem unitizedComparisonContinuous_id (hc : Continuous (NonUnitalAlgHom.id 𝕜 A)) :
    unitizedComparisonContinuous (NonUnitalAlgHom.id 𝕜 A) hc = ContinuousAlgHom.id 𝕜 _ := by
  apply ContinuousAlgHom.ext
  intro a
  apply ofLp_injective 1
  change ofLp (unitizedComparison (NonUnitalAlgHom.id 𝕜 A) a) = ofLp a
  rw [unitizedComparison_apply]
  exact Unitization.ext rfl rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem unitizedComparisonContinuous_comp (f : A →ₙₐ[𝕜] B) (g : B →ₙₐ[𝕜] D)
    (hf : Continuous f) (hg : Continuous g) (hgf : Continuous (g.comp f)) :
    unitizedComparisonContinuous (g.comp f) hgf =
      (unitizedComparisonContinuous g hg).comp (unitizedComparisonContinuous f hf) := by
  apply ContinuousAlgHom.ext
  intro a
  apply ofLp_injective 1
  change ofLp (unitizedComparison (g.comp f) a) =
    ofLp (unitizedComparison g (unitizedComparison f a))
  simp only [unitizedComparison_apply]
  rfl

theorem nonUnitalKComparisonMap_id (j : ℤ) (hc : Continuous (NonUnitalAlgHom.id 𝕜 A)) :
    nonUnitalKComparisonMap (NonUnitalAlgHom.id 𝕜 A) hc j = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change TopK.map (unitizedComparisonContinuous (NonUnitalAlgHom.id 𝕜 A) hc) j x.val = x.val
  rw [unitizedComparisonContinuous_id, TopK.map_id, AddMonoidHom.id_apply]

theorem nonUnitalKComparisonMap_zero (j : ℤ) :
    nonUnitalKComparisonMap (0 : A →ₙₐ[𝕜] B) continuous_const j = 0 := by
  let q := scalarQuotient 𝕜 (I := A)
  let s := scalarSection 𝕜 (I := B)
  have h : unitizedComparisonContinuous (0 : A →ₙₐ[𝕜] B) continuous_const = s.comp q := by
    apply ContinuousAlgHom.ext
    intro a
    apply ofLp_injective 1
    change ofLp (unitizedComparison (0 : A →ₙₐ[𝕜] B) a) = ofLp (s (q a))
    rw [unitizedComparison_apply]
    refine Unitization.ext rfl ?_
    simp only [NonUnitalAlgHom.zero_apply]
    exact (Unitization.snd_inl (R := 𝕜) (A := B) _).symm
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change TopK.map (unitizedComparisonContinuous (0 : A →ₙₐ[𝕜] B) continuous_const) j x.val = 0
  rw [h, TopK.map_comp, AddMonoidHom.comp_apply, show TopK.map q j x.val = 0 from x.property, map_zero]

theorem nonUnitalKComparisonMap_comp (j : ℤ) (f : A →ₙₐ[𝕜] B) (g : B →ₙₐ[𝕜] D)
    (hf : Continuous f) (hg : Continuous g) (hgf : Continuous (g.comp f)) :
    nonUnitalKComparisonMap (g.comp f) hgf j =
      (nonUnitalKComparisonMap g hg j).comp (nonUnitalKComparisonMap f hf j) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change TopK.map (unitizedComparisonContinuous (g.comp f) hgf) j x.val =
    TopK.map (unitizedComparisonContinuous g hg) j (TopK.map (unitizedComparisonContinuous f hf) j x.val)
  rw [unitizedComparisonContinuous_comp f g hf hg, TopK.map_comp, AddMonoidHom.comp_apply]

theorem nonUnitalKComparisonMap_congr (j : ℤ) {f g : A →ₙₐ[𝕜] B} (h : f = g)
    (hf : Continuous f) (hg : Continuous g) :
    nonUnitalKComparisonMap f hf j = nonUnitalKComparisonMap g hg j := by
  subst g
  rfl

theorem nonUnitalKComparisonMap_natural {C : Type*}
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    (j : ℤ) (f : A →ₙₐ[𝕜] B) (f' : C →ₙₐ[𝕜] D)
    (q : A →ₙₐ[𝕜] C) (q' : B →ₙₐ[𝕜] D) (hf : Continuous f) (hf' : Continuous f')
    (hq : Continuous q) (hq' : Continuous q') (h : q'.comp f = f'.comp q) :
    (nonUnitalKComparisonMap q' hq' j).comp (nonUnitalKComparisonMap f hf j) =
      (nonUnitalKComparisonMap f' hf' j).comp (nonUnitalKComparisonMap q hq j) := by
  rw [← nonUnitalKComparisonMap_comp j f q' hf hq' (hq'.comp hf),
      ← nonUnitalKComparisonMap_comp j q f' hq hf' (hf'.comp hq)]
  exact nonUnitalKComparisonMap_congr j h _ _

end NonUnitalFunctoriality

end Bost.Analytic
