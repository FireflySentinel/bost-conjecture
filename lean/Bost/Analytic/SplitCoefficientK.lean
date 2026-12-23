module

public import Bost.Analytic.EquivariantCrossedK
public import Bost.Analytic.RelativeIdealK

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open WithLp Topology CategoryTheory

namespace Bost.Analytic

def splitCompositeKernel {V W Z : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    (q : V →+ W) (p : W →+ Z) (s : W →+ V) (hs : q.comp s = AddMonoidHom.id W) :
    (p.comp q).ker ≃+ q.ker × p.ker := by
  let e := splitAddEquiv q s hs
  have esnd (x : V) : (e x).2 = q x := rfl
  refine
    { toFun := fun x => ((e x.val).1, ⟨q x.val, x.property⟩)
      invFun := fun y => ⟨e.symm (y.1, y.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · have h : q (e.symm (y.1, y.2.val)) = y.2.val :=
      (esnd _).symm.trans (congrArg Prod.snd (e.apply_symm_apply _))
    change p (q (e.symm (y.1, y.2.val))) = 0
    rw [h]
    exact y.2.property
  · intro x
    apply Subtype.ext
    change e.symm ((e x.val).1, q x.val) = x.val
    rw [← esnd, Prod.mk.eta, e.symm_apply_apply]
  · intro y
    apply Prod.ext
    · change (e (e.symm (y.1, y.2.val))).1 = y.1
      exact congrArg Prod.fst (e.apply_symm_apply (y.1, y.2.val))
    · exact Subtype.ext ((esnd _).symm.trans (congrArg Prod.snd (e.apply_symm_apply _)))
  · intro x y
    apply Prod.ext
    · change (e (x.val + y.val)).1 = (e x.val).1 + (e y.val).1
      exact congrArg Prod.fst (map_add e x.val y.val)
    · exact Subtype.ext (map_add q x.val y.val)

section Banach

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {I E Q : Type*} [NonUnitalNormedRing I] [NonUnitalNormedRing E] [NonUnitalNormedRing Q]
    [NormedSpace 𝕜 I] [NormedSpace 𝕜 E] [NormedSpace 𝕜 Q]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]

def unitCoords (X : Type*) [NonUnitalNormedRing X] [NormedSpace 𝕜 X] :
    BanachUnitization 𝕜 X ≃ₜ 𝕜 × X :=
  (uniformEquiv_unitization_addEquiv_prod 𝕜 X).toHomeomorph.trans (homeomorphProd 1 𝕜 X)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem unitizedComparison_isEmbedding (f : I →ₙₐ[𝕜] E) (hf : IsEmbedding f) :
    IsEmbedding (unitizedComparison f) := by
  have h : (unitCoords (𝕜 := 𝕜) E) ∘ unitizedComparison f =
      (Prod.map id f) ∘ unitCoords (𝕜 := 𝕜) I := by
    funext a
    exact congrArg Unitization.toProd (unitizedComparison_apply f a)
  apply (unitCoords (𝕜 := 𝕜) E).isEmbedding.of_comp_iff.mp
  rw [h]
  exact (IsEmbedding.id.prodMap hf).comp (unitCoords (𝕜 := 𝕜) I).isEmbedding

variable (f : I →ₙₐ[𝕜] E) (q : E →ₙₐ[𝕜] Q) (s : Q →ₙₐ[𝕜] E)
    (hf : IsEmbedding f) (hq : Continuous q) (hs : Continuous s)
    (hsplit : ∀ z, q (s z) = z)
    (hzero : ∀ x, q (f x) = 0) (hlift : ∀ x, q x = 0 → ∃ y, f y = x)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
include hzero in
theorem split_unitization_square :
    (unitizedComparisonContinuous q hq).comp (unitizedComparisonContinuous f hf.continuous) =
      (scalarSection 𝕜 (I := Q)).comp (scalarQuotient 𝕜 (I := I)) := by
  apply ContinuousAlgHom.ext
  intro x
  apply ofLp_injective 1
  change ofLp (unitizedComparison q (unitizedComparison f x)) =
    ofLp (scalarSection 𝕜 (I := Q) (scalarQuotient 𝕜 x))
  simp only [unitizedComparison_apply]
  exact Unitization.ext rfl (hzero _)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
include hsplit in
theorem split_unitization_section :
    (unitizedComparisonContinuous q hq).comp (unitizedComparisonContinuous s hs) =
      ContinuousAlgHom.id 𝕜 _ := by
  apply ContinuousAlgHom.ext
  intro x
  apply ofLp_injective 1
  change ofLp (unitizedComparison q (unitizedComparison s x)) = ofLp x
  simp only [unitizedComparison_apply]
  exact Unitization.ext rfl (hsplit _)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
include hlift in
theorem split_unitization_liftZero (x : BanachUnitization 𝕜 E)
    (hx : unitizedComparisonContinuous q hq x = 0) :
    ∃ y, scalarQuotient 𝕜 (I := I) y = 0 ∧ unitizedComparisonContinuous f hf.continuous y = x := by
  have hx' := congrArg (ofLp (p := 1)) hx
  change ofLp (unitizedComparison q x) = 0 at hx'
  rw [unitizedComparison_apply] at hx'
  obtain ⟨y, hy⟩ := hlift (ofLp x).snd (congrArg (fun z : Unitization 𝕜 Q => z.snd) hx')
  refine ⟨includeIdeal 𝕜 y, rfl, ofLp_injective 1 ?_⟩
  change ofLp (unitizedComparison f (includeIdeal 𝕜 y)) = ofLp x
  rw [unitizedComparison_apply]
  exact Unitization.ext (congrArg (fun z : Unitization 𝕜 Q => z.fst) hx').symm hy

def splitNonUnitalK (j : ℤ) :=
  let p := TopK.map (scalarQuotient 𝕜 (I := Q)) j
  let r := unitizedComparisonContinuous q hq
  let u := unitizedComparisonContinuous s hs
  let f' := unitizedComparisonContinuous f hf.continuous
  have hr : (scalarQuotient 𝕜 (I := Q)).comp r = scalarQuotient 𝕜 (I := E) :=
    ContinuousAlgHom.ext (unitizedComparison_square q)
  let a := splitCompositeKernel (V := TopK.K 𝕜 (BanachUnitization 𝕜 E) j)
    (W := TopK.K 𝕜 (BanachUnitization 𝕜 Q) j) (Z := TopK.K 𝕜 𝕜 j)
    (TopK.map r j) p (TopK.map u j)
    (by rw [← TopK.map_comp, split_unitization_section q s hq hs hsplit, TopK.map_id])
  let b := relativeIdealKEquiv (scalarQuotient 𝕜 (I := I)) r f' (scalarSection 𝕜 (I := Q))
    (split_unitization_square f q hf hq hzero) (unitizedComparison_isEmbedding f hf)
    (split_unitization_liftZero f q hf hq hlift) u (split_unitization_section q s hq hs hsplit)
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) j
  have he : p.comp (TopK.map r j) = TopK.map (scalarQuotient 𝕜 (I := E)) j := by
    dsimp only [p]
    rw [← TopK.map_comp, hr]
  (he ▸ a).trans (b.symm.prodCongr (AddEquiv.refl _))

end Banach

namespace EquivariantCStarAlgebra

variable {𝕜 G : Type} [RCLike 𝕜] [Group G]
    {I E Q : EquivariantCStarAlgebra 𝕜 G}
    (f : I ⟶ E) (q : E ⟶ Q) (s : Q ⟶ E)

theorem norm_crossedHom_of_isometric (hf : ∀ a, ‖f.hom a‖ = ‖a‖)
    (x : CrossedProduct I.action) : ‖crossedHom f x‖ = ‖x‖ := by
  rw [CrossedProduct.norm_eq_tsum, CrossedProduct.norm_eq_tsum]
  exact tsum_congr fun g => hf (x g)

theorem isometry_crossedHom (hf : ∀ a, ‖f.hom a‖ = ‖a‖) : Isometry (crossedHom f) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_crossedHom_of_isometric f hf]

theorem lift_crossedKernel (hf : ∀ a, ‖f.hom a‖ = ‖a‖)
    (hlift : ∀ x, q.hom x = 0 → ∃ y, f.hom y = x)
    (x : CrossedProduct E.action) (hx : crossedHom q x = 0) : ∃ y, crossedHom f y = x := by
  classical
  have hq : ∀ g : G, q.hom (x g) = 0 := fun g => congrArg (fun z : CrossedProduct Q.action => z g) hx
  choose y hy using fun g : G => hlift (x g) (hq g)
  have hynorm : (fun g => ‖y g‖) = fun g => ‖x g‖ := funext fun g => by
    rw [← hf (y g), hy g]
  refine ⟨CrossedProduct.mk y (by rw [hynorm]; exact x.summable_norm), CrossedProduct.ext ?_⟩
  exact hy

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def splitCrossedK (hf : ∀ a, ‖f.hom a‖ = ‖a‖) (hsplit : ∀ z, q.hom (s.hom z) = z)
    (hzero : ∀ x, q.hom (f.hom x) = 0) (hlift : ∀ x, q.hom x = 0 → ∃ y, f.hom y = x)
    (j : ℤ) : NonUnitalK 𝕜 (I := CrossedProduct E.action) j ≃+
      NonUnitalK 𝕜 (I := CrossedProduct I.action) j × NonUnitalK 𝕜 (I := CrossedProduct Q.action) j :=
  splitNonUnitalK (crossedHom f) (crossedHom q) (crossedHom s) (isometry_crossedHom f hf).isEmbedding
    (continuous_crossedHom q) (continuous_crossedHom s)
    (fun z => CrossedProduct.ext fun g => hsplit (z g))
    (fun x => CrossedProduct.ext fun g => hzero (x g)) (lift_crossedKernel f q hf hlift) j

end EquivariantCStarAlgebra

end Bost.Analytic
