module

public import Bost.Amenable.HigsonKasparovBottPoint
public import Bost.Amenable.HigsonKasparovBottNormalizedStage
public import Bost.Amenable.HigsonKasparovAffineCenterDensity

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

def shiftBottStage (b : RealVec m) (x : StageSpace m) : StageSpace m :=
  (x.1,x.2.1,x.2.2-b)

theorem bottRadius_linear (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (x : StageSpace m) :
    bottRadius (x.1,u x.2.1,u x.2.2) = bottRadius x := by
  rw [bottRadius,bottRadius,u.norm_map,u.norm_map]

theorem stageAffineFunction_bottApproximant (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (n : ℕ) (x : StageSpace m) :
    stageAffineFunction u b (bottFunction (bottApproximant n)) x =
      bottCutoff n (bottRadius (shiftBottStage b x)) • normalizedBott (shiftBottStage b x) := by
  change stageFiberAction u (bottFunction (bottApproximant n) (x.1,u.symm x.2.1,u.symm (x.2.2-b))) = _
  rw [bottFunction_approximant]
  let a := bottCutoff n (bottRadius (x.1,u.symm x.2.1,u.symm (x.2.2-b)))
  let T := normalizedBott (x.1,u.symm x.2.1,u.symm (x.2.2-b))
  have he : stageFiberAction u (a • T) = a • stageFiberAction u T := by
    calc
      _ = stageFiberAction u ((a:ℂ) • T) :=
        congrArg (stageFiberAction u) (RCLike.real_smul_eq_coe_smul (K:=ℂ) a T)
      _ = (a:ℂ) • stageFiberAction u T := (stageFiberAction u).toAlgEquiv.toLinearEquiv.map_smul _ _
      _ = _ := (RCLike.real_smul_eq_coe_smul (K:=ℂ) a (stageFiberAction u T)).symm
  rw [he]
  dsimp only [T,a]
  rw [normalizedBott_linear_covariance,u.apply_symm_apply,u.apply_symm_apply]
  have hr := bottRadius_linear u (x.1,u.symm x.2.1,u.symm (x.2.2-b))
  rw [u.apply_symm_apply,u.apply_symm_apply] at hr
  rw [← hr]
  rfl

theorem stageOfAffineIso_bottApproximant_point (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (hn : ℕ)
    (x : StageSpace n) :
    stageOfAffineIso e (bottFunction (bottApproximant hn)) x =
      bottCutoff hn (bottRadius (shiftBottStage (e 0) x)) • normalizedBott (shiftBottStage (e 0) x) := by
  have he := dim_eq_of_affineIso e
  subst n
  rw [stageOfAffineIso_same,stageAffineFunction_bottApproximant]

theorem stageOfAffineIso_bottFunction_point (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (hm : m=0)
    (f : C₀(ℝ,ℂ)) :
    stageOfAffineIso e (bottFunction f) = bottFunction f := by
  have he := dim_eq_of_affineIso e
  subst n
  subst m
  have hu : e.linearIsometryEquiv = 1 := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [realVec_zero x,map_zero]
    rfl
  rw [stageOfAffineIso_same,hu,realVec_zero (e 0),stageAffineFunction_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pointStage (a : H) : FiniteAffineStage H :=
  ⟨affineSpan ℝ ({a}:Set H),⟨⟨⟨a,mem_affineSpan ℝ (mem_singleton _)⟩⟩,inferInstance⟩⟩

theorem pointStage_origin (a : H) : (finiteAffineOrigin H (pointStage a) : H) = a :=
  (AffineSubspace.mem_affineSpan_singleton ℝ H).mp (finiteAffineOrigin H (pointStage a)).property

theorem pointStage_dim (a : H) : finiteAffineDim H (pointStage a) = 0 := by
  change Module.finrank ℝ (affineSpan ℝ ({a}:Set H)).direction = 0
  rw [AffineSubspace.affineSpan_singleton,AffineSubspace.direction_singleton,finrank_bot]

theorem pointStage_origin_eq : pointStage (0:H) = affineOriginStage H := rfl

theorem pointStage_le_iff (a : H) (P : FiniteAffineStage H) : pointStage a ≤ P ↔ a ∈ P.val := by
  change affineSpan ℝ ({a} : Set H) ≤ P.val ↔ _
  rw [affineSpan_le,Set.singleton_subset_iff]
  rfl

theorem finiteAffineTransition_bottApproximant_zeroDim {P Q : FiniteAffineStage H}
    (h : P ≤ Q) (hP : finiteAffineDim H P = 0) (n : ℕ) (x : StageSpace (finiteAffineDim H Q)) :
    finiteAffineTransition h (bottFunction (bottApproximant n)) x =
      bottCutoff n (bottRadius (shiftBottStage (finiteStageOffset h) x)) • normalizedBott (shiftBottStage (finiteStageOffset h) x) := by
  let e := adaptedToStandardCoordinates P Q h
  change stageOfAffineIso e (stageTransition (finiteAffineDim H P) (finiteAffineComplementDim H P Q)
    (bottFunction (bottApproximant n))) x = _
  rw [stageTransition_bottFunction_point _ _ hP,stageOfAffineIso_bottApproximant_point]
  rfl

theorem finiteAffineTransition_bottApproximant_point (a : H) {P : FiniteAffineStage H}
    (h : pointStage a ≤ P) (n : ℕ) (x : StageSpace (finiteAffineDim H P)) :
    finiteAffineTransition h (bottFunction (bottApproximant n)) x =
      bottCutoff n (bottRadius (shiftBottStage (finiteStageOffset h) x)) • normalizedBott (shiftBottStage (finiteStageOffset h) x) :=
  finiteAffineTransition_bottApproximant_zeroDim h (pointStage_dim a) n x

variable {G : Type*} [Group G] (A : AffineData H G)

theorem finiteAffineMove_pointStage (g : G) (a : H) :
    finiteAffineMove A g (pointStage a) = pointStage (affineIsometry A g a) := by
  apply Subtype.ext
  change (affineSpan ℝ ({a}:Set H)).map (affineIsometry A g).toAffineEquiv.toAffineMap =
    affineSpan ℝ ({affineIsometry A g a}:Set H)
  rw [AffineSubspace.map_span,Set.image_singleton]
  rfl

theorem finiteAffineMove_pointStage_dim (g : G) (a : H) :
    finiteAffineDim H (finiteAffineMove A g (pointStage a)) = 0 := by rw [finiteAffineMove_pointStage,pointStage_dim]

theorem finiteAffineMove_bottFunction_point (g : G) (a : H) (f : C₀(ℝ,ℂ)) :
    finiteAffineMoveAlgEquiv A g (pointStage a) (bottFunction f) = bottFunction f := by
  change stageOfAffineIso (finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g (pointStage a))) (bottFunction f) = _
  rw [stageOfAffineIso_bottFunction_point _ (pointStage_dim a)]

end Bost.Amenable.HigsonKasparov
