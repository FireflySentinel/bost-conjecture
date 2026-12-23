module

public import Bost.Criterion.Simplicial.FaceOrbitSum
public import Bost.Criterion.Simplicial.GroupTransport
public import Bost.Criterion.Simplicial.SuspensionCommute

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement MeyerNest

universe u v

section Cube

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {n m : ℕ}
  (τ : openCube m ≃ₜ openCube n)

def cubeChangeHom (X : Obj.{u} ℂ G) : EquivHom (X.suspN n) (X.suspN m) where
  toHom :=
    { toFun := fun f => ((show C₀(openCube n,X.alg.carrier) from f).comp
        ⟨⟨τ,τ.continuous⟩,τ.isClosedEmbedding.tendsto_cocompact⟩ : C₀(openCube m,X.alg.carrier))
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_mul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cubeChangeHom_bijective (X : Obj.{u} ℂ G) :
    Function.Bijective (cubeChangeHom τ X).toHom := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(cubeChangeHom τ.symm X).toHom,fun f => ?_,fun f => ?_⟩
  · change (show C₀(openCube n,X.alg.carrier) from _) = (show C₀(openCube n,X.alg.carrier) from f)
    refine ZeroAtInftyContinuousMap.ext fun t => ?_
    exact congrArg (show C₀(openCube n,X.alg.carrier) from f) (τ.apply_symm_apply t)
  · change (show C₀(openCube m,X.alg.carrier) from _) = (show C₀(openCube m,X.alg.carrier) from f)
    refine ZeroAtInftyContinuousMap.ext fun t => ?_
    exact congrArg (show C₀(openCube m,X.alg.carrier) from f) (τ.symm_apply_apply t)

def cubeChangeApp (X : Obj.{u} ℂ G) : X.suspN n ≅ X.suspN m :=
  KKCone.isoOfBijective (cubeChangeHom τ X) (cubeChangeHom_bijective τ X)

def cubeChange : suspensionN.{u,v} (𝕜 := ℂ) (G := G) n ≅ suspensionN m :=
  NatIso.ofComponents (cubeChangeApp τ) fun {X Y} x => by
    refine natural_of_ofHom (U := suspensionN.{u,v} (𝕜 := ℂ) (G := G) n) (V := suspensionN m)
      (fun X => (cubeChangeApp τ X).hom) (fun {X Y} f => ?_) x
    refine (congrArg (· ≫ (cubeChangeApp τ Y).hom) (suspClassesN_ofHom n f)).trans ?_
    refine Eq.trans ?_ (congrArg ((cubeChangeApp τ X).hom ≫ ·) (suspClassesN_ofHom m f)).symm
    exact (ofHom_comp _ _).symm.trans ((congrArg ofHom (EquivHom.ext fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl)).trans (ofHom_comp _ _))

end Cube

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V] (s : Finset V)

local instance cellSquareVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellSquareSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellSquareOpenLocallyCompact :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellSquareStabilizerLocallyCompact (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

variable (i : orbitIndex H s)

local notation "C" => faceStabilizer G s

local notation "a" => doubleCosetRep H (faceStabilizer G s) i

local notation "Vi" => doubleCosetStabilizer H (faceStabilizer G s) i

local notation "Hi" => faceStabilizer H (orbitFace H s i)

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem mem_orbitStabilizer (w : H) : w ∈ Hi ↔ a * (w : G) * a⁻¹ ∈ C := by
  constructor
  · intro h v hv
    have k := h (a⁻¹ • v) (Finset.mem_image_of_mem _ hv)
    change (w : G) • a⁻¹ • v = a⁻¹ • v at k
    rw [mul_smul,mul_smul,k,smul_inv_smul]
  · intro h u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have k := h v hv
    rw [mul_smul,mul_smul] at k
    exact (eq_inv_smul_iff.mpr k)

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitStabilizer_mem (w : Hi) :
    (⟨a * (w.val : G) * a⁻¹,(mem_orbitStabilizer H s i w.val).mp w.prop⟩ : (C).toSubgroup) ∈
      Vi := by
  change (⟨a * (w.val : G) * a⁻¹,_⟩ : (C).toSubgroup) • doubleCosetPoint H C i =
    doubleCosetPoint H C i
  rw [← mk_doubleCosetRep H C i]
  change QuotientGroup.mk (a * (w.val : G) * a⁻¹ * a) = (QuotientGroup.mk a : G ⧸ H)
  rw [inv_mul_cancel_right,QuotientGroup.mk_mul_of_mem _ w.val.prop]

def orbitPair : GroupPair Vi Hi where
  toHom :=
    { toFun := fun k => ⟨doubleCosetConjugation H C i k,
        (mem_orbitStabilizer H s i _).mpr (by
          change a * (a⁻¹ * (k.val.val : G) * a) * a⁻¹ ∈ C
          have e : a * (a⁻¹ * (k.val.val : G) * a) * a⁻¹ = k.val.val := by group
          rw [e]
          exact k.val.prop)⟩
      map_one' := Subtype.ext (map_one (doubleCosetConjugation H C i))
      map_mul' := fun x y => Subtype.ext (map_mul (doubleCosetConjugation H C i) x y) }
  invHom :=
    { toFun := fun w => ⟨⟨a * (w.val : G) * a⁻¹,(mem_orbitStabilizer H s i w.val).mp w.prop⟩,
        orbitStabilizer_mem H s i w⟩
      map_one' := by
        refine Subtype.ext (Subtype.ext ?_)
        change a * 1 * a⁻¹ = 1
        group
      map_mul' := fun x y => by
        refine Subtype.ext (Subtype.ext ?_)
        change a * ((x.val : G) * (y.val : G)) * a⁻¹ =
          (a * (x.val : G) * a⁻¹) * (a * (y.val : G) * a⁻¹)
        group }
  continuous_toHom := (continuous_doubleCosetConjugation H C i).subtype_mk _
  continuous_invHom :=
    (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const).subtype_mk _).subtype_mk _
  left_inv k := by
    refine Subtype.ext (Subtype.ext ?_)
    change a * (a⁻¹ * (k.val.val : G) * a) * a⁻¹ = k.val.val
    group
  right_inv w := by
    refine Subtype.ext (Subtype.ext ?_)
    change a⁻¹ * (a * (w.val : G) * a⁻¹) * a = (w.val : G)
    group

omit [Countable V] [LocallyCompactSpace G] [T2Space G] in
theorem isCompact_doubleCosetStabilizer [CompactSpace H] :
    CompactSpace Vi := by
  have hc : IsCompact (H : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hK : IsCompact ((fun h : G => a * h * a⁻¹) '' (H : Set G)) :=
    hc.image ((continuous_const.mul continuous_id).mul continuous_const)
  have he : IsClosedEmbedding (fun k : Vi => (k.val.val : G)) := by
    have c : IsClosed ((C).toSubgroup : Set G) := (C).isClosed
    exact c.isClosedEmbedding_subtypeVal.comp
      (doubleCosetStabilizer_isClosed H C i).isClosedEmbedding_subtypeVal
  have hr : range (fun k : Vi => (k.val.val : G)) ⊆
      (fun h : G => a * h * a⁻¹) '' (H : Set G) := by
    rintro _ ⟨k,rfl⟩
    refine ⟨_,doubleCosetConjugation_mem H C i k,?_⟩
    change a * (a⁻¹ * (k.val.val : G) * a) * a⁻¹ = k.val.val
    group
  refine ⟨?_⟩
  have h := he.isCompact_preimage (hK.of_isClosed_subset he.isClosed_range hr)
  rwa [preimage_range] at h

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitFace_mem (hs : s ∈ E.faces) : orbitFace H s i ∈ (E.restrict H).faces :=
  E.smul_face _ s hs

variable {S : Type u} [TopologicalSpace S] [MulAction G S] [ContinuousSMul G S]

def orbitShift : S ≃ₜ S := Homeomorph.smul (a⁻¹ : G)

local instance cellSquareStabilizerSpace (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellSquareSubgroupSpace (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitShift_smul (k : Vi) (x : S) :
    orbitShift H s i (k • x) = (orbitPair H s i).toHom k • orbitShift H s i x := by
  change a⁻¹ • (k.val.val : G) • x = (a⁻¹ * (k.val.val : G) * a) • a⁻¹ • x
  rw [smul_smul,smul_smul,mul_inv_cancel_right]

abbrev ambientPoint (x : (E.restrict H).Space) : E.Space := x

abbrev subgroupPoint (x : E.Space) : (E.restrict H).Space := x

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH [MulAction G S] [ContinuousSMul G S] in
theorem orbitSimplex_mem (x : (E.restrict H).Space)
    (hx : x ∈ (E.restrict H).openSimplex (orbitFace H s i)) :
    (a : G) • ambientPoint H E x ∈ E.openSimplex s := by
  have h := E.smul_mem_openSimplex a (show ambientPoint H E x ∈
    E.openSimplex (orbitFace H s i) from hx)
  change (a : G) • ambientPoint H E x ∈
    E.openSimplex ((s.image (a⁻¹ • ·)).image (a • ·)) at h
  rwa [image_smul_smul,mul_inv_cancel,image_one_smul] at h

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH [MulAction G S] [ContinuousSMul G S] in
theorem orbitSimplex_inv_mem (y : E.Space) (hy : y ∈ E.openSimplex s) :
    subgroupPoint H E ((a⁻¹ : G) • y) ∈ (E.restrict H).openSimplex (orbitFace H s i) :=
  E.smul_mem_openSimplex a⁻¹ hy

def orbitSimplex :
    (E.restrict H).openSimplex (orbitFace H s i) ≃ₜ E.openSimplex s where
  toFun x := ⟨(a : G) • ambientPoint H E x.val,orbitSimplex_mem H E s i x.val x.prop⟩
  invFun y := ⟨subgroupPoint H E ((a⁻¹ : G) • y.val),orbitSimplex_inv_mem H E s i y.val y.prop⟩
  left_inv x := Subtype.ext (inv_smul_smul a (ambientPoint H E x.val))
  right_inv y := Subtype.ext (smul_inv_smul a y.val)
  continuous_toFun := ((continuous_const_smul (a : G)).comp
    (show Continuous fun x : (E.restrict H).openSimplex (orbitFace H s i) =>
      ambientPoint H E x.val from continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    have k : Continuous fun y : E.openSimplex s => ((a⁻¹ : G) • y.val : E.Space) :=
      (continuous_const_smul (a⁻¹ : G)).comp continuous_subtype_val
    exact Continuous.subtype_mk k _

def orbitCube (hs : s ∈ E.faces) :
    openCube ((orbitFace H s i).card - 1) ≃ₜ openCube (s.card - 1) :=
  (((E.restrict H).openSimplexCube (orbitFace_mem H E s i hs)).trans
    (orbitSimplex H E s i)).trans (E.openSimplexCube hs).symm

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitCube_point (hs : s ∈ E.faces) (t : openCube ((orbitFace H s i).card - 1)) :
    ((E.openSimplexCube hs (orbitCube H E s i hs t)).val : E.Space) =
      (a : G) • ambientPoint H E
        ((E.restrict H).openSimplexCube (orbitFace_mem H E s i hs) t).val :=
  congrArg Subtype.val ((E.openSimplexCube hs).apply_symm_apply
    (orbitSimplex H E s i ((E.restrict H).openSimplexCube (orbitFace_mem H E s i hs) t)))

end Bost.Simplicial
