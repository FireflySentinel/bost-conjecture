module

public import Bost.Analytic.ProperOrbitCoefficients
public import Bost.Analytic.CellularLocalization
public import Bost.Analytic.EquivariantCrossedK

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty Topology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Bost.Proper

namespace Bost.Analytic
namespace ProperPatch

universe u v w v' w'

variable (𝕜 : Type) [RCLike 𝕜] {G : Type u} [Group G]

def c0Object (X : Type v) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    EquivariantCStarAlgebra.{u,v} 𝕜 G where
  A := C₀(X, 𝕜)
  action := zeroAtInftyAction

variable (Y : ProperPatch G)

abbrev skeletonObject (n : ℕ) := c0Object (G := G) 𝕜 (Y.Skeleton n)

abbrev openLayerObject (n : ℕ) := c0Object (G := G) 𝕜 (Y.OpenLayer n)

abbrev patchObject := c0Object (G := G) 𝕜 Y.Points

def skeletalRestrictionHom (n : ℕ) : Y.skeletonObject 𝕜 (n + 1) ⟶ Y.skeletonObject 𝕜 n where
  hom :=
    { toNonUnitalAlgHom := Y.skeletalRestriction 𝕜 n
      map_star' _ := ZeroAtInftyContinuousMap.ext (fun _ => rfl) }
  norm_le f := by
    change ‖(Y.skeletalRestriction 𝕜 n f).toBCF‖ ≤ ‖f‖
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x =>
      f.toBCF.norm_coe_le_norm (Y.skeletonInclusion n x)
  equivariant := Y.skeletalRestriction_equivariant 𝕜 n

def openLayerIdealHom (n : ℕ) :
    Y.openLayerObject 𝕜 (n + 1) ⟶ Y.skeletonObject 𝕜 (n + 1) where
  hom :=
    { toNonUnitalAlgHom := Y.openLayerIdeal 𝕜 n
      map_star' f := by
        apply ZeroAtInftyContinuousMap.ext
        intro x
        let a : C₀(Y.OpenLayer (n + 1), 𝕜) := f
        change Y.openLayerIdeal 𝕜 n (star a) x = star (Y.openLayerIdeal 𝕜 n a x)
        by_cases hx : x ∈ Set.range (Y.skeletonInclusion n)
        · rw [Y.openLayerIdeal_apply_of_mem 𝕜 n (star a) x hx,
            Y.openLayerIdeal_apply_of_mem 𝕜 n a x hx, star_zero]
        · rw [Y.openLayerIdeal_apply_of_notMem 𝕜 n (star a) x hx,
            Y.openLayerIdeal_apply_of_notMem 𝕜 n a x hx]
          rfl }
  norm_le f := by
    change ‖(Y.openLayerIdeal 𝕜 n f).toBCF‖ ≤ ‖f‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro x
    change ‖Y.openLayerIdeal 𝕜 n f x‖ ≤ ‖f‖
    by_cases hx : x ∈ Set.range (Y.skeletonInclusion n)
    · rw [Y.openLayerIdeal_apply_of_mem 𝕜 n f x hx, norm_zero]
      exact norm_nonneg f
    · rw [Y.openLayerIdeal_apply_of_notMem 𝕜 n f x hx]
      exact f.toBCF.norm_coe_le_norm ((Y.openLayerComplement n).symm ⟨x, hx⟩)
  equivariant := Y.openLayerIdeal_equivariant 𝕜 n

def topSkeletonObjectIso : Y.skeletonObject 𝕜 Y.representatives.card ≅ Y.patchObject 𝕜 where
  hom :=
    { hom :=
        { toNonUnitalAlgHom :=
            ZeroAtInftyContinuousMap.compNonUnitalAlgHom Y.topSkeletonHomeomorph.symm.toCocompactMap
          map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl }
      norm_le f := (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x =>
        f.toBCF.norm_coe_le_norm (Y.topSkeletonHomeomorph.symm x)
      equivariant _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl }
  inv :=
    { hom :=
        { toNonUnitalAlgHom :=
            ZeroAtInftyContinuousMap.compNonUnitalAlgHom Y.topSkeletonHomeomorph.toCocompactMap
          map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl }
      norm_le f := (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x =>
        f.toBCF.norm_coe_le_norm (Y.topSkeletonHomeomorph x)
      equivariant _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl }
  hom_inv_id := EquivariantCStarAlgebra.Hom.ext fun f => ZeroAtInftyContinuousMap.ext fun _ => rfl
  inv_hom_id := EquivariantCStarAlgebra.Hom.ext fun f => ZeroAtInftyContinuousMap.ext fun _ => rfl

variable (D : Finset G) (n : ℕ)

def orbitLayerObject (q : FlagOrbits D n) : EquivariantCStarAlgebra 𝕜 G where
  A := C₀(OrbitFiber D n q, C₀((orbitFlag D n q).Interior, 𝕜))
  action := orbitLayerAction D n 𝕜 q
  action_star := ⟨fun _ _ => ZeroAtInftyContinuousMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl⟩

local instance orbitFintype : Fintype (FlagOrbits D n) := Fintype.ofFinite _

def layerProductAction : IsometricAction 𝕜 G (∀ q : FlagOrbits D n, (orbitLayerObject 𝕜 D n q).A) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := fun f q => (orbitLayerObject 𝕜 D n q).action g (f q)
          invFun := fun f q => (orbitLayerObject 𝕜 D n q).action g⁻¹ (f q)
          left_inv f := funext fun q => by
            change (orbitLayerObject 𝕜 D n q).action g⁻¹ ((orbitLayerObject 𝕜 D n q).action g (f q)) = f q
            rw [← IsometricAction.mul_apply, inv_mul_cancel, IsometricAction.one_apply]
          right_inv f := funext fun q => by
            change (orbitLayerObject 𝕜 D n q).action g ((orbitLayerObject 𝕜 D n q).action g⁻¹ (f q)) = f q
            rw [← IsometricAction.mul_apply, mul_inv_cancel, IsometricAction.one_apply]
          map_mul' _ _ := funext fun q => map_mul _ _ _
          map_add' _ _ := funext fun q => map_add _ _ _ }
      map_one' := RingEquiv.ext fun f => funext fun q => by
        change (orbitLayerObject 𝕜 D n q).action 1 (f q) = f q
        exact IsometricAction.one_apply _ (f q)
      map_mul' g h := RingEquiv.ext fun f => funext fun q => by
        change (orbitLayerObject 𝕜 D n q).action (g * h) (f q) =
          (orbitLayerObject 𝕜 D n q).action g ((orbitLayerObject 𝕜 D n q).action h (f q))
        exact IsometricAction.mul_apply _ g h (f q) }
  smul_toMonoidHom g r f := funext fun q => (orbitLayerObject 𝕜 D n q).action.map_smul g r (f q)
  norm_toMonoidHom g f := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun q =>
        ((orbitLayerObject 𝕜 D n q).action.norm_apply g (f q)).le.trans (norm_le_pi_norm f q)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro q
      rw [← (orbitLayerObject 𝕜 D n q).action.norm_apply g (f q)]
      exact norm_le_pi_norm (fun q => (orbitLayerObject 𝕜 D n q).action g (f q)) q

set_option backward.isDefEq.respectTransparency false in
def layerProductObject : EquivariantCStarAlgebra 𝕜 G where
  A := ∀ q : FlagOrbits D n, (orbitLayerObject 𝕜 D n q).A
  action := layerProductAction 𝕜 D n
  action_star := ⟨fun g f => funext fun q => by
    change (orbitLayerObject 𝕜 D n q).action g (star (f q)) =
      star ((orbitLayerObject 𝕜 D n q).action g (f q))
    exact (orbitLayerObject 𝕜 D n q).action_star.map_star g (f q)⟩

set_option backward.isDefEq.respectTransparency false in
def openLayerObjectIso : (ofFace D).openLayerObject 𝕜 n ≅ layerProductObject 𝕜 D n := by
  let e := translatedLayerC0RingEquiv D n 𝕜
  have hstar (f : C₀((ofFace D).OpenLayer n, 𝕜)) : e (star f) = star (e f) :=
    translatedLayerC0RingEquiv_star D n 𝕜 f
  have hsmul (a : 𝕜) (f : C₀((ofFace D).OpenLayer n, 𝕜)) : e (a • f) = a • e f :=
    translatedLayerC0RingEquiv_smul D n 𝕜 a f
  have heq (g : G) (f : C₀((ofFace D).OpenLayer n, 𝕜)) :
      e (zeroAtInftyAction (𝕜 := 𝕜) g f) = layerProductAction 𝕜 D n g (e f) :=
    funext fun q => by
      change e (zeroAtInftyAction (𝕜 := 𝕜) g f) q = orbitLayerAction D n 𝕜 q g (e f q)
      exact translatedLayerC0RingEquiv_induced D n 𝕜 g f q
  have hnorm (f : C₀((ofFace D).OpenLayer n, 𝕜)) : ‖e f‖ = ‖f‖ :=
    translatedLayerC0RingEquiv_norm D n 𝕜 f
  let forward : ((ofFace D).openLayerObject 𝕜 n).A →⋆ₙₐ[𝕜] (layerProductObject 𝕜 D n).A :=
    { toFun := e, map_mul' := e.map_mul, map_zero' := map_zero e, map_add' := e.map_add
      map_smul' := hsmul, map_star' := hstar }
  let backward : (layerProductObject 𝕜 D n).A →⋆ₙₐ[𝕜] ((ofFace D).openLayerObject 𝕜 n).A :=
    { toFun := e.symm, map_mul' := e.symm.map_mul, map_zero' := map_zero e.symm
      map_add' := e.symm.map_add
      map_smul' := fun a f => e.injective (calc
        e (e.symm (a • f)) = a • f := e.apply_symm_apply _
        _ = a • e (e.symm f) := congrArg (a • ·) (e.apply_symm_apply f).symm
        _ = e (a • e.symm f) := (hsmul a _).symm)
      map_star' := fun f => e.injective (calc
        e (e.symm (star f)) = star f := e.apply_symm_apply _
        _ = star (e (e.symm f)) := congrArg star (e.apply_symm_apply f).symm
        _ = e (star (e.symm f)) := (hstar _).symm) }
  refine
    { hom := ⟨forward, fun a => (hnorm a).le, heq⟩
      inv := ⟨backward, ?_, ?_⟩
      hom_inv_id := EquivariantCStarAlgebra.Hom.ext fun a => e.symm_apply_apply a
      inv_hom_id := EquivariantCStarAlgebra.Hom.ext fun a => e.apply_symm_apply a }
  · intro f
    exact ((hnorm (e.symm f)).symm.trans (congrArg norm (e.apply_symm_apply f))).le
  · intro g f
    apply e.injective
    change e (e.symm (layerProductAction 𝕜 D n g f)) = e (zeroAtInftyAction (𝕜 := 𝕜) g (e.symm f))
    exact (e.apply_symm_apply _).trans (((heq g (e.symm f)).trans
      (congrArg (layerProductAction 𝕜 D n g) (e.apply_symm_apply f))).symm)

def orbitFiniteSubgroup (k : ℕ) (q : FlagOrbits D (k + 1)) : FiniteSubgroup G :=
  ⟨MulAction.stabilizer G (orbitFiberBase D (k + 1) q),
    letI := finite_orbitFiberStabilizer D k q
    Set.toFinite _⟩

def cellStabilizerObject (k : ℕ) (q : FlagOrbits D (k + 1)) :
    EquivariantCStarAlgebra 𝕜 (orbitFiniteSubgroup D k q).val where
  A := C₀((orbitFlag D (k + 1) q).Interior, 𝕜)
  action := IsometricAction.trivial
  action_star := ⟨fun _ _ => rfl⟩

section Localization

variable {C : Type w} [Category.{v'} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C] [HasCountableCoproducts C]
  {K : FiniteSubgroup G → Type w'} [∀ H, Category (K H)]
  (J : EquivariantCStarAlgebra.{u,u} 𝕜 G ⥤ C)
  (JH : ∀ H : FiniteSubgroup G, EquivariantCStarAlgebra.{u,u} 𝕜 H.val ⥤ K H)
  (ind : ∀ H : FiniteSubgroup G, K H ⥤ C)

theorem translatedPatch_in_inducedClosure
    (hZero : IsZero (J.obj ((ofFace D).skeletonObject 𝕜 0)))
    (hTriangle : ∀ k, ∃ δ : J.obj ((ofFace D).skeletonObject 𝕜 k) ⟶
        (J.obj ((ofFace D).openLayerObject 𝕜 (k + 1)))⟦(1 : ℤ)⟧,
      Triangle.mk (J.map ((ofFace D).openLayerIdealHom 𝕜 k))
        (J.map ((ofFace D).skeletalRestrictionHom 𝕜 k)) δ ∈ distTriang C)
    (hSum : ∀ k, Nonempty (J.obj (layerProductObject 𝕜 D (k + 1)) ≅
      ∐ (fun q : FlagOrbits D (k + 1) => J.obj (orbitLayerObject 𝕜 D (k + 1) q))))
    (hInd : ∀ k (q : FlagOrbits D (k + 1)), Nonempty
      (J.obj (orbitLayerObject 𝕜 D (k + 1) q) ≅
        (ind (orbitFiniteSubgroup D k q)).obj
          ((JH (orbitFiniteSubgroup D k q)).obj (cellStabilizerObject 𝕜 D k q)))) :
    CountableLocalizingClosure (inducedObjects ind) (J.obj ((ofFace D).patchObject 𝕜)) := by
  let X k := J.obj ((ofFace D).skeletonObject 𝕜 k)
  let cell (k : ℕ) (q : FlagOrbits D (k + 1)) :=
    (ind (orbitFiniteSubgroup D k q)).obj ((JH (orbitFiniteSubgroup D k q)).obj (cellStabilizerObject 𝕜 D k q))
  have hCell (k : ℕ) (q : FlagOrbits D (k + 1)) : inducedObjects ind (cell k q) :=
    ⟨orbitFiniteSubgroup D k q, _, rfl⟩
  have step (k : ℕ) : ∃ T : Triangle C, T ∈ distTriang C ∧
      Nonempty (T.obj₁ ≅ ∐ cell k) ∧ Nonempty (T.obj₂ ≅ X (k + 1)) ∧ Nonempty (T.obj₃ ≅ X k) := by
    obtain ⟨δ, hδ⟩ := hTriangle k
    let T := Triangle.mk (J.map ((ofFace D).openLayerIdealHom 𝕜 k))
      (J.map ((ofFace D).skeletalRestrictionHom 𝕜 k)) δ
    let e (q : FlagOrbits D (k + 1)) := (hInd k q).some
    let factors (q : FlagOrbits D (k + 1)) := J.obj (orbitLayerObject 𝕜 D (k + 1) q)
    let sumIso : (∐ factors) ≅ ∐ cell k :=
      { hom := Sigma.desc fun q => (e q).hom ≫ Sigma.ι (cell k) q
        inv := Sigma.desc fun q => (e q).inv ≫ Sigma.ι factors q
        hom_inv_id := by apply Sigma.hom_ext; intro q; simp
        inv_hom_id := by apply Sigma.hom_ext; intro q; simp }
    exact ⟨T,hδ,⟨J.mapIso (openLayerObjectIso 𝕜 D (k + 1)) ≪≫ (hSum k).some ≪≫ sumIso⟩,
      ⟨Iso.refl _⟩,⟨Iso.refl _⟩⟩
  exact .iso (J.mapIso ((ofFace D).topSkeletonObjectIso 𝕜))
    (countableLocalizingClosure_of_cellularFiltration X (fun k => FlagOrbits D (k + 1)) cell
      hZero hCell step D.card)

end Localization

end ProperPatch
end Bost.Analytic
