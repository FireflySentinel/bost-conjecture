module

public import Bost.Amenable.HigsonKasparovAmbientCoordinates
public import Bost.Amenable.HigsonKasparovCenterLimit
public import Bost.Amenable.HigsonKasparovCenterApprox
public import Bost.Amenable.HigsonKasparovCenterDensity

@[expose] public noncomputable section

open Set Topology
open scoped ZeroAtInfty InnerProductSpace lp CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

abbrev AmbientCenter := C₀(Center AmbientHilbert,ℂ)

def ambientCenterStage (i : ℕ) := pullCenterAlgHom (ambientIncl i)

theorem ambientCenterStage_step (i : ℕ) (f : CenterStage i) :
    ambientCenterStage (i+1) (centerSuccessor i f) = ambientCenterStage i f := by
  change pullCenterFunction (ambientIncl (i+1)) (pullCenterFunction (leftCoordinateIncl i 1) f) =
    pullCenterFunction (ambientIncl i) f
  rw [← pullCenterFunction_comp,ambientIncl_comp_leftCoordinateIncl]

theorem ambientCenterStage_maps {i j : ℕ} (h : i ≤ j) (f : CenterStage i) :
    ambientCenterStage j (CenterSystem i j h f) = ambientCenterStage i f :=
  IsometricSequence.maps_compatible (A:=CenterStage) centerSuccessor
    (fun i f => ambientCenterStage i f) ambientCenterStage_step h f

theorem weakVector_ext_ambientBasis {p q : WeakVectors AmbientHilbert}
    (h : ∀ i, p (ambientBasis i) = q (ambientBasis i)) : p = q := by
  rw [← weakVector_strongVector AmbientHilbert p,← weakVector_strongVector AmbientHilbert q]
  congr 1
  apply ambientBasis.repr.injective
  apply lp.ext
  funext i
  rw [ambientBasis.repr_apply_apply,ambientBasis.repr_apply_apply]
  calc
    _ = ⟪strongVector AmbientHilbert p,ambientBasis i⟫_ℝ := real_inner_comm _ _
    _ = p (ambientBasis i) := strongVector_inner _ _ _
    _ = q (ambientBasis i) := h i
    _ = ⟪strongVector AmbientHilbert q,ambientBasis i⟫_ℝ := (strongVector_inner _ _ _).symm
    _ = _ := real_inner_comm _ _

theorem ambientCenterProjection_separates {z w : Center AmbientHilbert} (h : z ≠ w) :
    ∃ i, centerProjection (ambientIncl i) z ≠ centerProjection (ambientIncl i) w := by
  by_contra! e
  apply h
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply weakVector_ext_ambientBasis
      intro i
      have hi := congrArg (fun x : Center (RealVec (i+1)) => x.val.1.1 (EuclideanSpace.single (Fin.last i) 1)) (e (i+1))
      change z.val.1.1 (ambientIncl (i+1) (EuclideanSpace.single (Fin.last i) 1)) =
        w.val.1.1 (ambientIncl (i+1) (EuclideanSpace.single (Fin.last i) 1)) at hi
      simpa only [ambientIncl_single,Fin.val_last] using hi
    · apply weakVector_ext_ambientBasis
      intro i
      have hi := congrArg (fun x : Center (RealVec (i+1)) => x.val.1.2 (EuclideanSpace.single (Fin.last i) 1)) (e (i+1))
      change z.val.1.2 (ambientIncl (i+1) (EuclideanSpace.single (Fin.last i) 1)) =
        w.val.1.2 (ambientIncl (i+1) (EuclideanSpace.single (Fin.last i) 1)) at hi
      simpa only [ambientIncl_single,Fin.val_last] using hi
  · exact congrArg (height (RealVec 0)) (e 0)

theorem exists_centerFunction_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z : Center H) : ∃ f : C₀(Center H,ℂ), f z = 1 := by
  obtain ⟨φ,hφ,_,hφc,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x:=z)) isClosed_empty (disjoint_empty _)
  let f : C₀(Center H,ℂ) :=
    ⟨⟨fun y => (φ y : ℂ),Complex.continuous_ofReal.comp φ.continuous⟩,
      (hφc.comp_left (by simp : Complex.ofReal (0:ℝ) = 0)).is_zero_at_infty⟩
  have h : φ z = 1 := hφ rfl
  refine ⟨f,?_⟩
  change (φ z : ℂ) = 1
  rw [h,Complex.ofReal_one]

def ambientCenterAlgebra : NonUnitalStarSubalgebra ℂ AmbientCenter :=
  ⨆ m, (ambientCenterStage m).range

theorem ambientCenterAlgebra_directed : Directed (· ≤ ·) (fun m => (ambientCenterStage m).range) := by
  apply Monotone.directed_le
  intro i j hij f hf
  obtain ⟨g,rfl⟩ := (NonUnitalStarAlgHom.mem_range (ambientCenterStage i)).mp hf
  exact ⟨CenterSystem i j hij g,ambientCenterStage_maps hij g⟩

theorem ambientCenterAlgebra_dense : Dense (ambientCenterAlgebra : Set AmbientCenter) := by
  apply dense_nonunitalStarSubalgebra
  · intro z w h
    obtain ⟨m,hm⟩ := ambientCenterProjection_separates h
    obtain ⟨g,hg⟩ := exists_c0_center_separation hm
    exact ⟨ambientCenterStage m g,le_iSup (fun n => (ambientCenterStage n).range) m
      ((ambientCenterStage m).mem_range_self g),hg⟩
  · intro z
    obtain ⟨g,hg⟩ := exists_centerFunction_one (centerProjection (ambientIncl 0) z)
    refine ⟨ambientCenterStage 0 g,le_iSup (fun n => (ambientCenterStage n).range) 0
      ((ambientCenterStage 0).mem_range_self g),?_⟩
    change g (centerProjection (ambientIncl 0) z) ≠ 0
    rw [hg]
    exact one_ne_zero

def ambientCenterPrelimitHom :=
  IsometricLimit.liftStageHom CenterSystem ambientCenterStage (fun _ _ => ambientCenterStage_maps)

def ambientCenterHom :=
  AlgebraCompletion.extendHom ambientCenterPrelimitHom
    (AlgebraCompletion.continuous_of_contracting ambientCenterPrelimitHom
      (IsometricLimit.norm_liftStageHom_le CenterSystem ambientCenterStage (fun _ _ => ambientCenterStage_maps)))

theorem ambientCenterHom_stage (i : ℕ) (f : CenterStage i) :
    ambientCenterHom (centerStageInclude i f) = ambientCenterStage i f := by
  change AlgebraCompletion.extendHom ambientCenterPrelimitHom _
    ((⟦⟨i,f⟩⟧ : IsometricLimit.Carrier CenterSystem) : CenterInductiveLimit) = _
  rw [AlgebraCompletion.extendHom_coe]
  rfl

theorem ambientCenterHom_isometry : Isometry ambientCenterHom := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  have hc : IsClosed {z : CenterInductiveLimit | ‖ambientCenterHom z‖ = ‖z‖} :=
    isClosed_eq (map_continuous ambientCenterHom).norm continuous_norm
  refine UniformSpace.Completion.induction_on x hc ?_
  intro a
  obtain ⟨i,f,rfl⟩ := DirectLimit.exists_eq_mk CenterSystem a
  change ‖ambientCenterHom (centerStageInclude i f)‖ = _
  rw [ambientCenterHom_stage,UniformSpace.Completion.norm_coe,IsometricLimit.norm_mk]
  exact norm_pullCenterFunction (ambientIncl i) (surj_ambientCenterProjection i) f

theorem ambientCenterHom_surjective : Function.Surjective ambientCenterHom := by
  have hr : (ambientCenterAlgebra : Set AmbientCenter) ⊆ range ambientCenterHom := by
    rw [ambientCenterAlgebra,NonUnitalStarSubalgebra.coe_iSup_of_directed ambientCenterAlgebra_directed]
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨f,rfl⟩ := (ambientCenterStage i).mem_range.mp hi
    exact ⟨centerStageInclude i f,ambientCenterHom_stage i f⟩
  have hc := ambientCenterHom_isometry.isClosedEmbedding.isClosed_range
  have hd := closure_minimal hr hc
  rw [ambientCenterAlgebra_dense.closure_eq] at hd
  exact fun _ => hd (mem_univ _)

def ambientCenterEquiv : CenterInductiveLimit ≃⋆ₐ[ℂ] AmbientCenter :=
  StarAlgEquiv.ofBijective ambientCenterHom ⟨ambientCenterHom_isometry.injective,ambientCenterHom_surjective⟩

def ambientCentralHom := centerLimitInclude.comp ambientCenterEquiv.symm.toNonUnitalStarAlgHom

theorem ambientCentralHom_commute (f : AmbientCenter) (a : CoordinateInductiveLimit) :
    Commute (ambientCentralHom f) a := centerLimitInclude_central _ _

theorem ambientCentralHom_nonDegenerate :
    Dense {a : CoordinateInductiveLimit | ∃ f b, ambientCentralHom f * b = a} := by
  apply centerLimit_nonDegenerate.mono
  rintro a ⟨f,b,rfl⟩
  refine ⟨ambientCenterEquiv f,b,?_⟩
  change centerLimitInclude (ambientCenterEquiv.symm (ambientCenterEquiv f)) * b = centerLimitInclude f*b
  rw [StarAlgEquiv.symm_apply_apply]

end Bost.Amenable.HigsonKasparov
