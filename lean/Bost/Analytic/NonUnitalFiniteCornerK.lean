module

public import Bost.Analytic.FiniteCornerK
public import Bost.Analytic.FiniteCornerEventualVanishing
public import Bost.Analytic.NonUnitalComparison
public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.Analytic.SplitCoefficientK

@[expose] public section

noncomputable section
open scoped Classical
open WithLp Topology Set

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] {X A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

private def forcedCoordinates (A : Type*) [NonUnitalNormedRing A] [NormedSpace 𝕜 A] :
    BanachUnitization 𝕜 A ≃ₜ 𝕜 × A :=
  (uniformEquiv_unitization_addEquiv_prod 𝕜 A).toHomeomorph.trans (homeomorphProd 1 𝕜 A)

def unitizedCorner (S : NonUnitalSubalgebra 𝕜 A) : Subalgebra 𝕜 (BanachUnitization 𝕜 A) where
  carrier := {a | (ofLp a).snd ∈ S}
  mul_mem' {a b} ha hb := by
    change ((ofLp a) * (ofLp b)).snd ∈ S
    rw [Unitization.snd_mul]
    exact S.add_mem (S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)) (S.mul_mem ha hb)
  add_mem' {a b} ha hb := S.add_mem ha hb
  one_mem' := S.zero_mem
  zero_mem' := S.zero_mem
  algebraMap_mem' _ := S.zero_mem

private theorem unitizedCorner_closed {S : NonUnitalSubalgebra 𝕜 A} (h : IsClosed (S : Set A)) :
    IsClosed (unitizedCorner S : Set (BanachUnitization 𝕜 A)) :=
  h.preimage (forcedCoordinates A).continuous.snd

private theorem unitizedCorner_dense (S : Finset X → NonUnitalSubalgebra 𝕜 A)
    (h : Dense (⋃ D, (S D : Set A))) :
    Dense (⋃ D, (unitizedCorner (S D) : Set (BanachUnitization 𝕜 A))) := by
  have hd := (dense_univ (X := 𝕜)).prod h
  apply (hd.preimage (forcedCoordinates A).isOpenMap).mono
  intro a ha
  obtain ⟨D, hD⟩ := Set.mem_iUnion.mp ha.2
  exact Set.mem_iUnion.mpr ⟨D, hD⟩

variable (f : A →ₙₐ[𝕜] B) (hc : Continuous f)

private theorem unitizedCorner_map (S : NonUnitalSubalgebra 𝕜 A) :
    (unitizedCorner S).map (unitizedComparison f) = unitizedCorner (S.map f) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change (ofLp (unitizedComparison f a)).snd ∈ S.map f
    rw [unitizedComparison_apply]
    exact ⟨(ofLp a).snd, ha, rfl⟩
  · intro hb
    obtain ⟨a, ha, hab⟩ : (ofLp b).snd ∈ S.map f := hb
    let a' : BanachUnitization 𝕜 A := toLp 1 (⟨(ofLp b).fst, a⟩ : Unitization 𝕜 A)
    refine ⟨a', ha, ?_⟩
    apply ofLp_injective 1
    exact (unitizedComparison_apply f a').trans (Unitization.ext rfl hab)

private theorem unitizedComparison_injective (hf : Function.Injective f) :
    Function.Injective (unitizedComparison f) := by
  intro a b h
  apply ofLp_injective 1
  have h' := congrArg (ofLp (p := 1)) h
  rw [unitizedComparison_apply, unitizedComparison_apply] at h'
  exact Unitization.ext (congrArg (fun z : Unitization 𝕜 B => z.fst) h')
    (hf (congrArg (fun z : Unitization 𝕜 B => z.snd) h'))

private theorem unitizedCorner_embedding (S : NonUnitalSubalgebra 𝕜 A)
    (h : IsEmbedding fun a : S => f a.val) :
    IsEmbedding (fun a : unitizedCorner S => unitizedComparison f a.val) := by
  let L (a : unitizedCorner S) : 𝕜 × S := ((ofLp a.val).fst, ⟨(ofLp a.val).snd, a.property⟩)
  have hL : IsEmbedding L := by
    have hs : IsEmbedding (fun a : 𝕜 × S => (a.1, a.2.val)) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    exact hs.of_comp_iff.mp ((forcedCoordinates A).isEmbedding.comp IsEmbedding.subtypeVal)
  apply (forcedCoordinates B).isEmbedding.of_comp_iff.mp
  have he : (forcedCoordinates B) ∘ (fun a : unitizedCorner S => unitizedComparison f a.val) =
      (Prod.map id (fun a : S => f a.val)) ∘ L := by
    funext a
    exact congrArg Unitization.toProd (unitizedComparison_apply f a.val)
  rw [he]
  exact (IsEmbedding.id.prodMap h).comp hL

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace A] [CompleteSpace B]

theorem nonUnitalKComparison_bijective_of_finiteCorners
    (hf : Function.Injective f) (S : Finset X → NonUnitalSubalgebra 𝕜 A) (hS : Monotone S)
    (hClosed : ∀ D, IsClosed (S D : Set A)) (hDense : Dense (⋃ D, (S D : Set A)))
    (hClosed' : ∀ D, IsClosed ((S D).map f : Set B)) (hDense' : Dense (⋃ D, ((S D).map f : Set B)))
    (hCorner : ∀ D, IsEmbedding (fun a : S D => f a.val)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hc j) := by
  have hb : Function.Bijective (TopK.map (unitizedComparisonContinuous f hc) j) := by
    apply map_bijective_of_finiteCorners (fun D => unitizedCorner (S D))
      (fun _ _ h a ha => hS h ha) _ (unitizedComparison_injective f hf)
    · exact fun D => unitizedCorner_embedding f (S D) (hCorner D)
    · exact fun D => unitizedCorner_closed (hClosed D)
    · exact unitizedCorner_dense S hDense
    · intro D
      change IsClosed (((unitizedCorner (S D)).map (unitizedComparison f)) : Set (BanachUnitization 𝕜 B))
      rw [unitizedCorner_map]
      exact unitizedCorner_closed (hClosed' D)
    · have he (D : Finset X) := unitizedCorner_map f (S D)
      change Dense (⋃ D, ((unitizedCorner (S D)).map (unitizedComparison f) : Set (BanachUnitization 𝕜 B)))
      simpa only [he] using unitizedCorner_dense (fun D => (S D).map f) hDense'
  exact kernelMap_bijective _ _ _ (AddMonoidHom.id _) (nonUnitalKComparison_square f hc j)
    hb (fun _ _ h => h)

structure NonUnitalCornerComparison (𝕜 : Type) (X A B : Type*) [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] where
  compare : A →ₙₐ[𝕜] B
  continuous : Continuous compare
  injective : Function.Injective compare
  corner : Finset X → NonUnitalSubalgebra 𝕜 A
  monotone : Monotone corner
  closed_source : ∀ D, IsClosed (corner D : Set A)
  dense_source : Dense (⋃ D, (corner D : Set A))
  closed_target : ∀ D, IsClosed ((corner D).map compare : Set B)
  dense_target : Dense (⋃ D, ((corner D).map compare : Set B))
  embedding : ∀ D, IsEmbedding fun a : corner D => compare a.val

def NonUnitalCornerComparison.kEquiv (c : NonUnitalCornerComparison 𝕜 X A B) (j : ℤ) :
    NonUnitalK 𝕜 (I := A) j ≃+ NonUnitalK 𝕜 (I := B) j :=
  AddEquiv.ofBijective (nonUnitalKComparisonMap c.compare c.continuous j)
    (nonUnitalKComparison_bijective_of_finiteCorners c.compare c.continuous c.injective
      c.corner c.monotone c.closed_source c.dense_source c.closed_target c.dense_target c.embedding j)

@[simp] theorem NonUnitalCornerComparison.kEquiv_apply (c : NonUnitalCornerComparison 𝕜 X A B)
    (j : ℤ) (x : NonUnitalK 𝕜 (I := A) j) :
    c.kEquiv j x = nonUnitalKComparisonMap c.compare c.continuous j x := rfl

theorem exists_nonUnitalKComparisonMap_eq_of_finiteCorners
    (S : Finset X → NonUnitalSubalgebra 𝕜 A) (hS : Monotone S)
    (hClosed : ∀ D, IsClosed (S D : Set A)) (hDense : Dense (⋃ D, (S D : Set A)))
    (E : Finset X → Type*) [∀ D, NonUnitalNormedRing (E D)] [∀ D, NormedSpace 𝕜 (E D)] [∀ D, CompleteSpace (E D)]
    [∀ D, IsScalarTower 𝕜 (E D) (E D)] [∀ D, SMulCommClass 𝕜 (E D) (E D)]
    (φ : ∀ D, E D →ₙₐ[𝕜] A) (hφ : ∀ D, IsEmbedding (φ D))
    (hImage : ∀ D, (S D : Set A) ⊆ range (φ D))
    (j : ℤ) (x : NonUnitalK 𝕜 (I := A) j) :
    ∃ (D : Finset X) (y : NonUnitalK 𝕜 (I := E D) j),
      nonUnitalKComparisonMap (φ D) (hφ D).continuous j y = x := by
  let ψ (D : Finset X) := unitizedComparisonContinuous (φ D) (hφ D).continuous
  have hψ (D : Finset X) : IsEmbedding (ψ D) := by
    apply (forcedCoordinates A).isEmbedding.of_comp_iff.mp
    have he : forcedCoordinates A ∘ ψ D = (Prod.map id (φ D)) ∘ forcedCoordinates (E D) := by
      funext a
      exact congrArg Unitization.toProd (unitizedComparison_apply (φ D) a)
    rw [he]
    exact (IsEmbedding.id.prodMap (hφ D)).comp (forcedCoordinates (E D)).isEmbedding
  have hψImage (D : Finset X) : (unitizedCorner (S D) : Set (BanachUnitization 𝕜 A)) ⊆ range (ψ D) := by
    intro a ha
    obtain ⟨b, hb⟩ := hImage D (show (ofLp a).snd ∈ S D from ha)
    refine ⟨toLp 1 (⟨(ofLp a).fst, b⟩ : Unitization 𝕜 (E D)), ofLp_injective 1 ?_⟩
    exact (unitizedComparison_apply (φ D) _).trans (Unitization.ext rfl hb)
  obtain ⟨D, y, hy⟩ := exists_map_eq_of_finiteCorners (fun D => unitizedCorner (S D))
    (fun _ _ h _ ha => hS h ha) (fun D => BanachUnitization 𝕜 (E D)) ψ hψ hψImage
    (fun D => unitizedCorner_closed (hClosed D)) (unitizedCorner_dense S hDense) j x.val
  have hscalar := DFunLike.congr_fun (nonUnitalKComparison_square (φ D) (hφ D).continuous j) y
  change TopK.map (scalarQuotient 𝕜 (I := A)) j (TopK.map (ψ D) j y) =
    TopK.map (scalarQuotient 𝕜 (I := E D)) j y at hscalar
  rw [hy, AddMonoidHom.mem_ker.mp x.property] at hscalar
  exact ⟨D, ⟨y, AddMonoidHom.mem_ker.mpr hscalar.symm⟩, Subtype.ext hy⟩

section EmbeddedRepresentative

open Bost.TopK Bost.Telescope

variable [NeZero (BottData.c 𝕜)]

omit [NeZero (BottData.c 𝕜)] [CompleteSpace A] [CompleteSpace B] in
theorem exists_nonUnitalK_preimage_of_family (f : A →ₙₐ[𝕜] B) (hf : IsEmbedding f)
    (j : ℤ) (x : NonUnitalK 𝕜 (I := B) j) {a : ℕ} (p : Family 𝕜 (BanachUnitization 𝕜 B) j a)
    (hp : classOf p = x.val)
    (hrange : ∀ z i k, (ofLp ((p z).val i k)).snd ∈ range f) :
    ∃ y : NonUnitalK 𝕜 (I := A) j, nonUnitalKComparisonMap f hf.continuous j y = x := by
  let F := unitizedComparisonContinuous f hf.continuous
  have hF z i k : (p z).val i k ∈ range F := by
    let r := (p z).val i k
    obtain ⟨v,hv⟩ := hrange z i k
    refine ⟨toLp 1 (⟨(ofLp r).fst,v⟩ : Unitization 𝕜 A),ofLp_injective 1 ?_⟩
    exact (unitizedComparison_apply f _).trans (Unitization.ext rfl hv)
  obtain ⟨q,hq⟩ := exists_liftFamily_of_mem_range F (unitizedComparison_isEmbedding f hf) p hF
  have hclass : TopK.map F j (classOf q) = x.val := (map_classOf F q).trans
    ((congrArg (fun w => classOf w) hq).trans hp)
  have hscalar := DFunLike.congr_fun (nonUnitalKComparison_square f hf.continuous j) (classOf q)
  change TopK.map (scalarQuotient 𝕜 (I := B)) j (TopK.map F j (classOf q)) = _ at hscalar
  rw [hclass,AddMonoidHom.mem_ker.mp x.property] at hscalar
  exact ⟨⟨classOf q,AddMonoidHom.mem_ker.mpr hscalar.symm⟩,Subtype.ext hclass⟩

end EmbeddedRepresentative

section EventualVanishing

variable {C : Type*} [NonUnitalNormedRing C] [NormedSpace 𝕜 C]

def factorRangeEquiv (g : C →ₙₐ[𝕜] B) (hg : Function.Injective g) : C ≃ g.range :=
  Equiv.ofBijective g.rangeRestrict
    ⟨(g.injective_codRestrict _ _).mpr hg, fun z => z.property.imp (fun _ he => Subtype.ext he)⟩

def factorThroughRange (f : A →ₙₐ[𝕜] B) (g : C →ₙₐ[𝕜] B) (hg : Function.Injective g)
    (h : f.range ≤ g.range) : A →ₙₐ[𝕜] C :=
  let e := factorRangeEquiv g hg
  (g.rangeRestrict.inverse e.symm e.symm_apply_apply e.apply_symm_apply).comp
    (f.codRestrict g.range (fun z => h (f.mem_range_self z)))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace A] [CompleteSpace B] in
theorem comp_factorThroughRange (f : A →ₙₐ[𝕜] B) (g : C →ₙₐ[𝕜] B)
    (hg : Function.Injective g) (h : f.range ≤ g.range) :
    g.comp (factorThroughRange f g hg h) = f := by
  apply NonUnitalAlgHom.ext
  intro z
  exact congrArg Subtype.val ((factorRangeEquiv g hg).apply_symm_apply
    (f.codRestrict g.range (fun w => h (f.mem_range_self w)) z))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [BottData 𝕜] [NeZero (BottData.d 𝕜)] [CompleteSpace A] [CompleteSpace B] in
theorem continuous_factorThroughRange (f : A →ₙₐ[𝕜] B) (g : C →ₙₐ[𝕜] B)
    (hf : Continuous f) (hg : IsEmbedding g) (h : f.range ≤ g.range) :
    Continuous (factorThroughRange f g hg.injective h) := by
  apply hg.continuous_iff.mpr
  change Continuous (g.comp (factorThroughRange f g hg.injective h))
  rw [comp_factorThroughRange]
  exact hf

theorem exists_nonUnitalKComparisonMap_eq_zero_of_finiteCorners
    (S : Finset X → NonUnitalSubalgebra 𝕜 B) (hS : Monotone S)
    (hClosed : ∀ D, IsClosed (S D : Set B)) (hDense : Dense (⋃ D, (S D : Set B)))
    (E : Finset X → Type*) [∀ D, NonUnitalNormedRing (E D)] [∀ D, NormedSpace 𝕜 (E D)]
    [∀ D, IsScalarTower 𝕜 (E D) (E D)] [∀ D, SMulCommClass 𝕜 (E D) (E D)]
    (φ : ∀ D, E D →ₙₐ[𝕜] B) (hφ : ∀ D, IsEmbedding (φ D)) (hImage : ∀ D, (φ D).range = S D)
    (j : ℤ) (D₀ : Finset X) (x : NonUnitalK 𝕜 (I := E D₀) j)
    (hx : nonUnitalKComparisonMap (φ D₀) (hφ D₀).continuous j x = 0) :
    ∃ D, D₀ ⊆ D ∧ ∃ (q : E D₀ →ₙₐ[𝕜] E D) (hq : Continuous q),
      (φ D).comp q = φ D₀ ∧ nonUnitalKComparisonMap q hq j x = 0 := by
  let U (D : Finset X) := BanachUnitization 𝕜 (E D)
  let ψ (D : Finset X) := unitizedComparisonContinuous (φ D) (hφ D).continuous
  have hψ (D : Finset X) : IsEmbedding (ψ D) := by
    apply (forcedCoordinates B).isEmbedding.of_comp_iff.mp
    have he : forcedCoordinates B ∘ ψ D = (Prod.map id (φ D)) ∘ forcedCoordinates (E D) := by
      funext a
      exact congrArg Unitization.toProd (unitizedComparison_apply (φ D) a)
    rw [he]
    exact (IsEmbedding.id.prodMap (hφ D)).comp (forcedCoordinates (E D)).isEmbedding
  have hψImage (D : Finset X) : range (ψ D) = (unitizedCorner (S D) : Set (BanachUnitization 𝕜 B)) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      change (ofLp (unitizedComparison (φ D) b)).snd ∈ S D
      rw [unitizedComparison_apply, ← hImage D]
      exact (φ D).mem_range_self _
    · intro ha
      have ha' : (ofLp a).snd ∈ (φ D).range := by
        rw [hImage D]
        exact ha
      obtain ⟨b, hb⟩ := ha'
      refine ⟨toLp 1 (⟨(ofLp a).fst, b⟩ : Unitization 𝕜 (E D)), ofLp_injective 1 ?_⟩
      exact (unitizedComparison_apply (φ D) _).trans (Unitization.ext rfl hb)
  have hx' : TopK.map (ψ D₀) j x.val = 0 := congrArg Subtype.val hx
  obtain ⟨D, hD, g, hg, hzero⟩ := exists_embedded_stage_map_eq_zero
    (fun D => unitizedCorner (S D)) U ψ hψ hψImage
    (fun _ _ h _ ha => hS h ha) (fun D => unitizedCorner_closed (hClosed D))
    (unitizedCorner_dense S hDense) j D₀ x.val hx'
  have hRange : (φ D₀).range ≤ (φ D).range := by
    rw [hImage D₀, hImage D]
    exact hS hD
  let q := factorThroughRange (φ D₀) (φ D) (hφ D).injective hRange
  have hq : Continuous q := continuous_factorThroughRange _ _ (hφ D₀).continuous (hφ D) hRange
  have hComp : (φ D).comp q = φ D₀ := comp_factorThroughRange _ _ _ _
  have hgq : g = unitizedComparisonContinuous q hq := by
    have he : (ψ D).comp (unitizedComparisonContinuous q hq) = ψ D₀ := by
      rw [← unitizedComparisonContinuous_comp q (φ D) hq (hφ D).continuous ((hφ D).continuous.comp hq)]
      apply ContinuousAlgHom.ext
      intro a
      change unitizedComparison ((φ D).comp q) a = unitizedComparison (φ D₀) a
      rw [hComp]
    apply ContinuousAlgHom.ext
    intro a
    exact (hψ D).injective (congrArg (fun m : U D₀ →A[𝕜] BanachUnitization 𝕜 B => m a) (hg.trans he.symm))
  refine ⟨D, hD, q, hq, hComp, Subtype.ext ?_⟩
  rw [hgq] at hzero
  exact hzero

end EventualVanishing

end Bost.Analytic
