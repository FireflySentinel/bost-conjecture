module

public import Bost.Amenable.HigsonKasparovStageAction
public import Bost.LocallyCompact.C0DiagonalAction
public import Bost.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {Y : Type*} [TopologicalSpace Y] {m : ℕ}

theorem continuous_basis_operator {E F I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Fintype I] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (b : Module.Basis I ℂ E) (L : Y → E →L[ℂ] F)
    (h : ∀ i, Continuous fun y => L y (b i)) : Continuous L := by
  let K : (I → F) →ₗ[ℂ] (E →L[ℂ] F) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℂ).toLinearMap
  have hK : Continuous K := K.continuous_of_finiteDimensional
  have hL (y : Y) : K (fun i => L y (b i)) = L y := by
    apply ContinuousLinearMap.coe_injective
    exact b.ext fun i => Module.Basis.constr_basis _ _ _ _
  simpa only [Function.comp_def,hL] using hK.comp (continuous_pi h)

theorem continuous_exterior_basis (u : Y → Vec m →ₗ[ℂ] Vec m)
    (hu : ∀ i, Continuous fun y => col (u y) i) (I : Finset (Fin m)) :
    Continuous fun y => lamV (u y) I := by
  let C : Vec m →ₗ[ℂ] SpinOps m := LinearMap.toContinuousLinearMap.toLinearMap.comp crv
  have hC : Continuous C := C.continuous_of_finiteDimensional
  induction I using Finset.induction_on_min with
  | empty => simp only [lamV_empty]; exact continuous_const
  | insert i I hi h =>
    simp only [lamV_insert _ hi]
    exact (hC.comp (hu i)).clm_apply h

theorem continuous_fockAction (u : Y → Vec m ≃ₗᵢ[ℂ] Vec m)
    (hu : ∀ i, Continuous fun y => u y (EuclideanSpace.single i 1)) :
    Continuous fun y => (fockAction (u y)).toContinuousLinearMap := by
  apply continuous_basis_operator (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis
  intro I
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change Continuous fun y => lam (u y).toLinearEquiv.toLinearMap (eK I)
  simp only [lam_eK]
  exact continuous_exterior_basis _ hu I

theorem continuous_real_fockAction (u : Y → RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (hu : ∀ i, Continuous fun y => u y (EuclideanSpace.single i 1)) :
    Continuous fun y => (fockAction (complexifyCoordinates (u y))).toContinuousLinearMap := by
  apply continuous_fockAction
  intro i
  have h (y : Y) : complexifyCoordinates (u y) (EuclideanSpace.single i 1) =
      realVectorEmbed m (u y (EuclideanSpace.single i 1)) :=
    complexifyLinear_single (u y).toLinearEquiv.toLinearMap i
  simp only [h]
  exact (realVectorEmbed m).continuous_of_finiteDimensional.comp (hu i)

variable {G : Type*} [Group G] (A : AffineData (RealVec m) G)

@[instance_reducible]
def stageSpaceMulAction : MulAction G (StageSpace m) where
  smul g x := stageAffineHomeo (A.linear g) (A.cocycle g) x
  one_smul x := by
    change (x.1,A.linear 1 x.2.1,A.linear 1 x.2.2 + A.cocycle 1) = x
    rw [cocycle_one,map_one,LinearIsometryEquiv.coe_one]
    simp
  mul_smul g h x := by
    change (x.1,A.linear (g*h) x.2.1,A.linear (g*h) x.2.2 + A.cocycle (g*h)) =
      (x.1,A.linear g (A.linear h x.2.1),A.linear g (A.linear h x.2.2 + A.cocycle h) + A.cocycle g)
    rw [A.cocycle_mul,map_mul,LinearIsometryEquiv.coe_mul,map_add,add_assoc]
    rfl

theorem stageAffineHomeo_inv (g : G) :
    stageAffineHomeo (A.linear g⁻¹) (A.cocycle g⁻¹) =
      (stageAffineHomeo (A.linear g) (A.cocycle g)).symm := by
  let _ : MulAction G (StageSpace m) := stageSpaceMulAction A
  apply Homeomorph.ext
  intro x
  apply (stageAffineHomeo (A.linear g) (A.cocycle g)).injective
  change g • (g⁻¹ • x) = _
  rw [smul_inv_smul]
  exact ((stageAffineHomeo (A.linear g) (A.cocycle g)).apply_symm_apply x).symm

def stageFiberIsometricAction : Bost.IsometricAction ℂ G (SpinOps m) where
  toMonoidHom :=
    { toFun := fun g => (stageFiberAction (A.linear g)).toRingEquiv
      map_one' := by simp only [map_one,stageFiberAction_one]; rfl
      map_mul' g h := by
        apply RingEquiv.ext
        intro T
        exact (congrArg (fun u : RealVec m ≃ₗᵢ[ℝ] RealVec m => stageFiberAction u T)
          (map_mul A.linear g h)).trans (stageFiberAction_mul_apply (A.linear g) (A.linear h) T) }
  norm_toMonoidHom g T := by
    let F := stageFiberAction (A.linear g)
    change ‖F T‖ = ‖T‖
    apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le (A:=SpinOps m) (B:=SpinOps m)
      F.toNonUnitalStarAlgHom T)
    have h := NonUnitalStarAlgHom.norm_apply_le (A:=SpinOps m) (B:=SpinOps m) F.symm.toNonUnitalStarAlgHom (F T)
    change ‖F.symm (F T)‖ ≤ ‖F T‖ at h
    rwa [StarAlgEquiv.symm_apply_apply] at h
  smul_toMonoidHom g c T := (stageFiberAction (A.linear g)).toAlgEquiv.toLinearEquiv.map_smul c T

instance : (stageFiberIsometricAction A).PreservesStar where
  map_star g T := map_star ((stageFiberAction (A.linear g)).toStarAlgHom : SpinOps m →⋆ₐ[ℂ] SpinOps m) T

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem stronglyContinuous_stageFiberIsometricAction
    (hlinear : ∀ x, Continuous fun g => A.linear g x) :
    (stageFiberIsometricAction A).StronglyContinuous where
  continuous_orbit T := by
    let U (g : G) := fockAction (complexifyCoordinates (A.linear g))
    have hU : Continuous fun g => (U g).toContinuousLinearMap :=
      continuous_real_fockAction A.linear (fun i => hlinear _)
    have hV : Continuous fun g => (U g).symm.toContinuousLinearMap := by
      have he (g : G) : U g⁻¹ = (U g).symm := by
        change (fockRepresentation m) (complexifyCoordinates (A.linear g⁻¹)) = _
        have h : complexifyCoordinates (A.linear g⁻¹) = (complexifyCoordinates (A.linear g))⁻¹ := by
          rw [map_inv]
          exact left_inv_eq_right_inv (by rw [← complexifyCoordinates_mul,inv_mul_cancel,
            complexifyCoordinates_one]) (mul_inv_cancel _)
        rw [h,map_inv]
        rfl
      simpa only [Function.comp_def,he] using hU.comp continuous_inv
    change Continuous fun g => (U g).conjStarAlgEquiv T
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    exact hU.clm_comp (continuous_const.clm_comp hV)

omit [IsTopologicalGroup G] in
theorem continuousSMul_stageSpace (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) :
    letI : MulAction G (StageSpace m) := stageSpaceMulAction A
    ContinuousSMul G (StageSpace m) := by
  let _ : MulAction G (StageSpace m) := stageSpaceMulAction A
  constructor
  have h : Continuous fun y : G × RealVec m => A.linear y.1 y.2 :=
    Bost.Analytic.continuous_uncurry_isometric (fun g x => A.linear g x)
      (fun g => (A.linear g).isometry) hlinear
  exact continuous_snd.fst.prodMk
    ((h.comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk
      ((h.comp (continuous_fst.prodMk continuous_snd.snd.snd)).add
        (hcocycle.comp continuous_fst)))

def finiteStageAction : Bost.IsometricAction ℂ G (Stage m) :=
  letI : MulAction G (StageSpace m) := stageSpaceMulAction A
  letI : ContinuousConstSMul G (StageSpace m) := ⟨fun g => (stageAffineHomeo (A.linear g) (A.cocycle g)).continuous⟩
  Bost.LocallyCompact.diagonalC0Action (stageFiberIsometricAction A)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem finiteStageAction_apply (g : G) (f : Stage m) :
    finiteStageAction A g f = stageAffineFunction (A.linear g) (A.cocycle g) f := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change stageFiberAction (A.linear g) (f (stageAffineHomeo (A.linear g⁻¹) (A.cocycle g⁻¹) x)) = _
  rw [stageAffineHomeo_inv]
  rfl

theorem stronglyContinuous_finiteStageAction [LocallyCompactSpace G]
    (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle) :
    (finiteStageAction A).StronglyContinuous := by
  let _ : MulAction G (StageSpace m) := stageSpaceMulAction A
  let _ : ContinuousSMul G (StageSpace m) := continuousSMul_stageSpace A hlinear hcocycle
  let _ : (stageFiberIsometricAction A).StronglyContinuous := stronglyContinuous_stageFiberIsometricAction A hlinear
  exact inferInstanceAs (Bost.LocallyCompact.diagonalC0Action
    (X:=StageSpace m) (stageFiberIsometricAction A)).StronglyContinuous

end Bost.Amenable.HigsonKasparov
