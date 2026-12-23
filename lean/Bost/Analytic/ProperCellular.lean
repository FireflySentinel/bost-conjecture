module

public import Bost.Analytic.ProperCutoff
public import Bost.Analytic.C0OpenClosed
public import Bost.Proper.Skeleton

@[expose] public section

noncomputable section

open scoped Classical Topology ZeroAtInfty
open Filter Set Topology
open Bost.Proper

namespace Bost.Analytic
namespace ProperPatch

variable {G : Type*} [Group G]

def sigmaSubtypeHomeomorph {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] (p : I → Prop) :
    (Σ i : {i : I // p i}, X i.val) ≃ₜ {z : Σ i, X i // p z.1} := by
  let e := (Equiv.subtypeSigmaEquiv X p).symm
  let f (z : Σ i : {i : I // p i}, X i.val) : Σ i, X i := ⟨z.1.val,z.2⟩
  have hf : IsOpenMap f := isOpenMap_sigma.mpr fun i => IsOpenEmbedding.sigmaMk.isOpenMap
  apply e.toHomeomorphOfContinuousOpen
  · exact (continuous_sigma fun i => continuous_sigmaMk (i := i.val)).subtype_mk _
  · intro U hU
    have hset : e '' U = Subtype.val ⁻¹' (f '' U) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,rfl⟩
      · rintro ⟨z,hz,hzx⟩
        exact ⟨z,hz,Subtype.ext hzx⟩
    rw [hset]
    exact (hf U hU).preimage continuous_subtype_val

variable (Y : ProperPatch G)

abbrev Skeleton (n : ℕ) := {x : Y.Points // x.val ∈ Flag.skeleton n}

instance : IsEmpty (Y.Skeleton 0) where
  false x := (Nat.not_lt_of_ge x.property) ((Flag.activeFlag_nonempty x.val.val).card_pos)

abbrev OpenLayer (n : ℕ) := {x : Flag.Stratum G n // x.val ∈ Y.space}

instance (n : ℕ) : MulAction G (Y.OpenLayer n) where
  smul g x := ⟨⟨g • x.val.val, by
    simpa only [Flag.activeFlag_smul, Flag.shift, Finset.card_map] using x.val.property⟩,
    Y.stable g x.val.val x.property⟩
  one_smul x := Subtype.ext (Subtype.ext (one_smul G x.val.val))
  mul_smul g h x := Subtype.ext (Subtype.ext (mul_smul g h x.val.val))

@[simp] theorem openLayer_val_smul (n : ℕ) (g : G) (x : Y.OpenLayer n) :
    (g • x).val.val = g • x.val.val := rfl

instance (n : ℕ) : ContinuousConstSMul G (Y.OpenLayer n) where
  continuous_const_smul g := ((continuous_const_smul g).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _

noncomputable instance : WeaklyLocallyCompactSpace Y.Points where
  exists_compact_mem_nhds x := by
    have hVertex : ∃ a : G, x.val.val.val a ≠ 0 := by
      by_contra! h
      have hm := x.val.val.sum_eq
      rw [show x.val.val.val = 0 from funext h] at hm
      simpa only [Pi.zero_apply, finsum_zero, zero_ne_one] using hm
    obtain ⟨a,ha⟩ := hVertex
    let F := Flag.translate a Y.identityFace
    let K : Set Y.Points := {y | y.val.val.val.support ⊆ (F : Set G)}
    have hF : ∀ y : Y.Points, y.val.val.val a ≠ 0 → y ∈ K := by
      intro y hy b hb
      have ha₁ : ((a⁻¹ • y : Y.Points).val.val.val) 1 ≠ 0 := by
        change (a⁻¹ • y.val).val.val 1 ≠ 0
        rwa [Proper.val_smul, EFin.smul_apply, inv_inv, mul_one]
      have h₁ := Y.support_subset_identityFace (a⁻¹ • y) ha₁
      change b ∈ F
      apply (Flag.mem_translate a _ b).mpr
      apply h₁
      change (a⁻¹ • y.val).val.val (a⁻¹ * b) ≠ 0
      rwa [Proper.val_smul, EFin.smul_apply, inv_inv, mul_inv_cancel_left]
    refine ⟨K, ?_, ?_⟩
    · exact Y.closed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_simplex_face F)
    · have hU : IsOpen {y : Y.Points | y.val.val.val a ≠ 0} :=
        isOpen_ne.preimage ((EFin.continuous_apply' Proper.cont_val a).comp continuous_subtype_val)
      exact mem_of_superset (hU.mem_nhds ha) fun y hy => hF y hy

instance (n : ℕ) : LocallyCompactSpace (Y.Skeleton n) :=
  ((Flag.isClosed_skeleton n).preimage (continuous_subtype_val : Continuous (fun x : Y.Points => x.val))).locallyCompactSpace

def skeletonInclusion (n : ℕ) (x : Y.Skeleton n) : Y.Skeleton (n + 1) :=
  ⟨x.val, Flag.skeleton_mono (Nat.le_succ n) x.property⟩

theorem isClosedEmbedding_skeletonInclusion (n : ℕ) :
    IsClosedEmbedding (Y.skeletonInclusion n) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal, ?_⟩
  have hset : range (Y.skeletonInclusion n) =
      (fun x : Y.Skeleton (n + 1) => x.val.val) ⁻¹' Flag.skeleton n := by
    ext x
    exact ⟨fun ⟨y,e⟩ => e ▸ y.property, fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩⟩
  rw [hset]
  exact (Flag.isClosed_skeleton n).preimage (continuous_subtype_val.comp continuous_subtype_val)

def openLayerToComplement (n : ℕ) (x : Y.OpenLayer (n + 1)) :
    {x : Y.Skeleton (n + 1) // x ∉ range (Y.skeletonInclusion n)} := by
  refine ⟨⟨⟨x.val.val,x.property⟩, x.val.property.le⟩, ?_⟩
  intro hx
  obtain ⟨y,hy⟩ := hx
  have hxy : y.val.val = x.val.val := congrArg (fun z : Y.Skeleton (n + 1) => z.val.val) hy
  have h := y.property
  change (Flag.activeFlag y.val.val).sets.card ≤ n at h
  have hn : (Flag.activeFlag x.val.val).sets.card = n + 1 := x.val.property
  rw [hxy, hn] at h
  exact (Nat.not_succ_le_self n) h

def complementToOpenLayer (n : ℕ)
    (x : {x : Y.Skeleton (n + 1) // x ∉ range (Y.skeletonInclusion n)}) : Y.OpenLayer (n + 1) := by
  have hlo : n + 1 ≤ (Flag.activeFlag x.val.val.val).sets.card := by
    apply Nat.succ_le_of_lt
    apply Nat.lt_of_not_ge
    intro h
    exact x.property ⟨⟨x.val.val,h⟩,Subtype.ext rfl⟩
  exact ⟨⟨x.val.val.val, Nat.le_antisymm x.val.property hlo⟩, x.val.val.property⟩

def openLayerComplement (n : ℕ) :
    Y.OpenLayer (n + 1) ≃ₜ {x : Y.Skeleton (n + 1) // x ∉ range (Y.skeletonInclusion n)} where
  toFun := Y.openLayerToComplement n
  invFun := Y.complementToOpenLayer n
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    |>.subtype_mk _ |>.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
    continuous_subtype_val)).subtype_mk _ |>.subtype_mk _

instance (n : ℕ) : MulAction G (Y.Skeleton n) where
  smul g x := ⟨g • x.val, Flag.smul_mem_skeleton n g x.val.val x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

instance (n : ℕ) : ContinuousConstSMul G (Y.Skeleton n) where
  continuous_const_smul g := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

@[simp] theorem skeletonInclusion_smul (n : ℕ) (g : G) (x : Y.Skeleton n) :
    Y.skeletonInclusion n (g • x) = g • Y.skeletonInclusion n x := rfl

theorem smul_mem_skeletonRange_iff (n : ℕ) (g : G) (x : Y.Skeleton (n + 1)) :
    g • x ∈ range (Y.skeletonInclusion n) ↔ x ∈ range (Y.skeletonInclusion n) := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨g⁻¹ • y, by rw [skeletonInclusion_smul,hy,inv_smul_smul]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨g • y,skeletonInclusion_smul _ _ _ _⟩

theorem mem_topSkeleton (x : Y.Points) : x.val ∈ Flag.skeleton Y.representatives.card := by
  obtain ⟨g,hg⟩ := Y.covered x.val x.property
  rw [Flag.support_eq_activeVertices] at hg
  exact ((Flag.activeFlag x.val).card_sets_le_vertices.trans (Finset.card_le_card hg)).trans
    Finset.card_image_le

def topSkeletonHomeomorph : Y.Skeleton Y.representatives.card ≃ₜ Y.Points where
  toFun := Subtype.val
  invFun x := ⟨x, Y.mem_topSkeleton x⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

section Extensions

variable (𝕜 : Type*) [RCLike 𝕜]

def skeletalRestriction (n : ℕ) : C₀(Y.Skeleton (n + 1), 𝕜) →ₙₐ[𝕜] C₀(Y.Skeleton n, 𝕜) :=
  restrictClosedC0Hom (Y.isClosedEmbedding_skeletonInclusion n)

theorem skeletalRestriction_surjective (n : ℕ) :
    Function.Surjective (Y.skeletalRestriction 𝕜 n) :=
  restrictClosedC0Hom_surjective (Y.isClosedEmbedding_skeletonInclusion n)

theorem skeletalRestriction_equivariant (n : ℕ) (g : G) (f : C₀(Y.Skeleton (n + 1), 𝕜)) :
    Y.skeletalRestriction 𝕜 n (zeroAtInftyAction (𝕜 := 𝕜) g f) =
      zeroAtInftyAction (𝕜 := 𝕜) g (Y.skeletalRestriction 𝕜 n f) := by
  ext x
  simp [skeletalRestriction]

def skeletalIdealInclusion (n : ℕ) :
    C₀({x : Y.Skeleton (n + 1) // x ∉ range (Y.skeletonInclusion n)}, 𝕜) →ₙₐ[𝕜]
      C₀(Y.Skeleton (n + 1), 𝕜) :=
  extendZeroC0Hom (Y.isClosedEmbedding_skeletonInclusion n).isClosed_range.isOpen_compl

theorem skeletalIdealInclusion_injective (n : ℕ) :
    Function.Injective (Y.skeletalIdealInclusion 𝕜 n) :=
  extendZeroC0_injective (Y.isClosedEmbedding_skeletonInclusion n).isClosed_range.isOpen_compl

theorem mem_skeletalIdealInclusion_range_iff (n : ℕ) (f : C₀(Y.Skeleton (n + 1), 𝕜)) :
    f ∈ range (Y.skeletalIdealInclusion 𝕜 n) ↔ Y.skeletalRestriction 𝕜 n f = 0 :=
  mem_extendZeroC0Hom_range_iff (Y.isClosedEmbedding_skeletonInclusion n) f

def openLayerIdeal (n : ℕ) : C₀(Y.OpenLayer (n + 1), 𝕜) →ₙₐ[𝕜] C₀(Y.Skeleton (n + 1), 𝕜) :=
  (Y.skeletalIdealInclusion 𝕜 n).comp
    (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (Y.openLayerComplement n).symm.toCocompactMap)

theorem openLayerIdeal_injective (n : ℕ) : Function.Injective (Y.openLayerIdeal 𝕜 n) := by
  intro f g hfg
  have h := (Y.skeletalIdealInclusion_injective 𝕜 n) hfg
  ext x
  have hx := congrArg (fun f : C₀({y : Y.Skeleton (n + 1) // y ∉ range (Y.skeletonInclusion n)}, 𝕜) =>
    f (Y.openLayerComplement n x)) h
  change f ((Y.openLayerComplement n).symm (Y.openLayerComplement n x)) =
    g ((Y.openLayerComplement n).symm (Y.openLayerComplement n x)) at hx
  simpa only [Homeomorph.symm_apply_apply] using hx

theorem mem_openLayerIdeal_range_iff (n : ℕ) (f : C₀(Y.Skeleton (n + 1), 𝕜)) :
    f ∈ range (Y.openLayerIdeal 𝕜 n) ↔ Y.skeletalRestriction 𝕜 n f = 0 := by
  rw [← Y.mem_skeletalIdealInclusion_range_iff 𝕜 n f]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.comp (Y.openLayerComplement n).symm.toCocompactMap,rfl⟩
  · rintro ⟨g,rfl⟩
    refine ⟨g.comp (Y.openLayerComplement n).toCocompactMap,
      congrArg (Y.skeletalIdealInclusion 𝕜 n) (ZeroAtInftyContinuousMap.ext fun x => ?_)⟩
    exact congrArg g ((Y.openLayerComplement n).apply_symm_apply x)

@[simp] theorem openLayerIdeal_apply_of_mem (n : ℕ) (f : C₀(Y.OpenLayer (n + 1), 𝕜))
    (x : Y.Skeleton (n + 1)) (hx : x ∈ range (Y.skeletonInclusion n)) :
    Y.openLayerIdeal 𝕜 n f x = 0 :=
  extendZeroC0_apply_of_notMem (Y.isClosedEmbedding_skeletonInclusion n).isClosed_range.isOpen_compl
    _ x (fun h => h hx)

@[simp] theorem openLayerIdeal_apply_of_notMem (n : ℕ) (f : C₀(Y.OpenLayer (n + 1), 𝕜))
    (x : Y.Skeleton (n + 1)) (hx : x ∉ range (Y.skeletonInclusion n)) :
    Y.openLayerIdeal 𝕜 n f x = f ((Y.openLayerComplement n).symm ⟨x,hx⟩) :=
  extendZeroC0_apply_of_mem (Y.isClosedEmbedding_skeletonInclusion n).isClosed_range.isOpen_compl
    _ x hx

theorem openLayerIdeal_equivariant (n : ℕ) (g : G) (f : C₀(Y.OpenLayer (n + 1), 𝕜)) :
    Y.openLayerIdeal 𝕜 n (zeroAtInftyAction (𝕜 := 𝕜) g f) =
      zeroAtInftyAction (𝕜 := 𝕜) g (Y.openLayerIdeal 𝕜 n f) := by
  ext x
  rw [zeroAtInftyAction_apply]
  by_cases hx : x ∈ range (Y.skeletonInclusion n)
  · rw [openLayerIdeal_apply_of_mem _ _ _ _ _ hx,
      openLayerIdeal_apply_of_mem _ _ _ _ _ ((Y.smul_mem_skeletonRange_iff n g⁻¹ x).mpr hx)]
  · have h : g⁻¹ • x ∉ range (Y.skeletonInclusion n) :=
      fun h => hx ((Y.smul_mem_skeletonRange_iff n g⁻¹ x).mp h)
    rw [openLayerIdeal_apply_of_notMem _ _ _ _ _ hx, openLayerIdeal_apply_of_notMem _ _ _ _ _ h,
      zeroAtInftyAction_apply]
    rfl

end Extensions

variable (D : Finset G)

def AllowedFlag (n : ℕ) := {S : Flag.FlagsAt G n // ∃ g, S.val.vertices ⊆ D.image (g * ·)}

instance (n : ℕ) : TopologicalSpace (AllowedFlag D n) := inferInstanceAs
  (TopologicalSpace {S : Flag.FlagsAt G n // ∃ g, S.val.vertices ⊆ D.image (g * ·)})

instance (n : ℕ) : DiscreteTopology (AllowedFlag D n) := inferInstanceAs
  (DiscreteTopology {S : Flag.FlagsAt G n // ∃ g, S.val.vertices ⊆ D.image (g * ·)})

instance [Countable G] (n : ℕ) : Countable (AllowedFlag D n) := inferInstanceAs
  (Countable {S : Flag.FlagsAt G n // ∃ g, S.val.vertices ⊆ D.image (g * ·)})

def shiftAllowed (n : ℕ) (g : G) (S : AllowedFlag D n) : AllowedFlag D n := by
  refine ⟨⟨S.val.val.shift g, by simpa only [Flag.shift, Finset.card_map] using S.val.property⟩, ?_⟩
  obtain ⟨h,hh⟩ := S.property
  refine ⟨g * h, fun x hx => ?_⟩
  rw [Flag.vertices_shift, Flag.mem_translate] at hx
  obtain ⟨a,ha,e⟩ := Finset.mem_image.mp (hh hx)
  exact Finset.mem_image.mpr ⟨a,ha, by rw [mul_assoc,e,mul_inv_cancel_left]⟩

instance (n : ℕ) : MulAction G (AllowedFlag D n) where
  smul := shiftAllowed D n
  one_smul S := Subtype.ext (Subtype.ext (one_smul G S.val.val))
  mul_smul g h S := Subtype.ext (Subtype.ext (mul_smul g h S.val.val))

theorem allowedFlag_smul_val (n : ℕ) (g : G) (S : AllowedFlag D n) :
    (g • S).val.val = g • S.val.val := rfl

theorem flag_orbit_rep_in_face (n : ℕ) (S : AllowedFlag D n) :
    ∃ T : AllowedFlag D n, T.val.val ∈ Flag.inFace D ∧ S ∈ MulAction.orbit G T := by
  obtain ⟨g,hg⟩ := S.property
  let T : AllowedFlag D n := g⁻¹ • S
  have hTV : T.val.val.vertices ⊆ D := by
    intro a ha
    change a ∈ (S.val.val.shift g⁻¹).vertices at ha
    rw [Flag.vertices_shift, Flag.mem_translate, inv_inv] at ha
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp (hg ha)
    exact mul_left_cancel hb' ▸ hb
  exact ⟨T, fun A hA => Finset.mem_powerset.mpr ((T.val.val.le_vertices hA).trans hTV),
    ⟨g, smul_inv_smul g S⟩⟩

instance (n : ℕ) : Finite (MulAction.orbitRel.Quotient G (AllowedFlag D n)) := by
  let R := {T : AllowedFlag D n // T.val.val ∈ Flag.inFace D}
  letI : Finite ↥(Flag.inFace D) := (Flag.finite_inFace D).to_subtype
  letI : Finite R := Finite.of_injective (fun T : R => (⟨T.val.val.val,T.property⟩ : Flag.inFace D))
    (fun a b h => Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun x : Flag.inFace D => x.val) h))))
  refine Finite.of_surjective (fun T : R => (Quotient.mk _ T.val : MulAction.orbitRel.Quotient G _)) ?_
  intro x
  obtain ⟨S,rfl⟩ := Quotient.exists_rep x
  obtain ⟨T,hT,hST⟩ := flag_orbit_rep_in_face D n S
  exact ⟨⟨T,hT⟩, (Quotient.sound hST).symm⟩

def translatedLayerHomeomorph (n : ℕ) :
    (Σ S : AllowedFlag D n, S.val.val.Interior) ≃ₜ (ofFace D).OpenLayer n := by
  let p (S : Flag.FlagsAt G n) : Prop := ∃ g, S.val.vertices ⊆ D.image (g * ·)
  let e := Flag.stratumHomeomorph (G := G) n
  refine (sigmaSubtypeHomeomorph p).trans (e.subtype ?_)
  rintro ⟨S,z⟩
  change p S ↔ (Flag.stratumCell S z).val ∈ (ofFace D).space
  change (∃ g, S.val.vertices ⊆ D.image (g * ·)) ↔
    ∃ g, (S.val.point z.val).val.val.support ⊆ (D.image (g * ·) : Set G)
  rw [Flag.support_eq_activeVertices, Flag.activeFlag_point_of_pos _ _ z.property]
  rfl

end ProperPatch
end Bost.Analytic
