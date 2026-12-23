module

public import Bost.Amenable.HigsonKasparovExcitedScale
public import Bost.Amenable.HigsonKasparovStageEquivariance

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace Metric
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace unitInterval

namespace Bost.Amenable.HigsonKasparov

open FockSpace ContinuousField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {h : CompactWeight H}

variable {G : Type*} [Group G] {A : AffineData H G}

def originRotation (A : AffineData H G) (g : G) : OriginNormal H ≃ₗᵢ[ℝ] OriginNormal H :=
  originNormalIso.trans ((A.linear g).trans originNormalIso.symm)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem originRotation_val (g : G) (x : OriginNormal H) :
    (originRotation A g x : H) = A.linear g x.val := rfl

theorem exists_norm_rotate_excitedPoint_le (hA : h.Adapted A) (g : G) (f : C₀(ℝ, ℂ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ (l : I) (s : OpenTime) (x : ℝ), (s : ℝ) < δ →
      ‖(secondQuantizationEquiv (originRotation A g)).conjStarAlgEquiv (excitedPoint h l s f x) -
        excitedPoint h l s f x‖ ≤ ε := by
  obtain ⟨T, hT, hb⟩ := hA.bounded g
  let E := normalWeight h (affineOriginStage H)
  let U := originRotation A g
  let t : OriginNormal H →L[ℝ] OriginNormal H :=
    originNormalIso.symm.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp originNormalIso.toLinearIsometry.toContinuousLinearMap)
  have ht : IsSelfAdjoint t := by
    refine (isSelfAdjoint_iff' (A := t)).mpr (ContinuousLinearMap.ext fun u => ?_)
    refine ext_inner_right ℝ fun v => ?_
    rw [adjoint_inner_left]
    change ⟪u.val, T v.val⟫_ℝ = ⟪T u.val, v.val⟫_ℝ
    exact (hT.isSymmetric u.val v.val).symm
  have hU : ∀ x ∈ (h.compress (affineOriginStage H).val.direction).domain,
      U x ∈ (h.compress (affineOriginStage H).val.direction).domain := fun x hx => by
    rw [h.mem_compress_domain] at hx ⊢
    exact hA.linear_mem g _ hx
  have hU' : ∀ x ∈ (h.compress (affineOriginStage H).val.direction).domain,
      U.symm x ∈ (h.compress (affineOriginStage H).val.direction).domain := fun x hx => by
    rw [h.mem_compress_domain] at hx ⊢
    exact hA.symm_mem g hx
  have hcoe (y : (h.compress (affineOriginStage H).val.direction).domain)
      (hy : y.val.val ∈ h.domain) :
      ((h.compress (affineOriginStage H).val.direction).weight y).val =
        h.weight ⟨y.val.val, hy⟩ := by
    rw [h.compress_weight (affineOriginStage H).val.direction y hy]
    have hz : (affineOriginStage H).val.direction.starProjection (h.weight ⟨y.val.val, hy⟩) = 0 :=
      Submodule.starProjection_apply_eq_zero_iff _ |>.mpr (mem_originNormal _)
    rw [hz, sub_zero]
  have hd (x : (h.compress (affineOriginStage H).val.direction).domain) :
      U ((h.compress (affineOriginStage H).val.direction).weight
          ⟨U.symm x.val, hU' x.val x.property⟩) =
        (h.compress (affineOriginStage H).val.direction).weight x + t x.val := by
    refine Subtype.ext ?_
    have hx : x.val.val ∈ h.domain := (h.mem_compress_domain _ x.val).mp x.property
    have hx' := hA.symm_mem g hx
    change A.linear g ((h.compress (affineOriginStage H).val.direction).weight
        ⟨U.symm x.val, hU' x.val x.property⟩).val =
      ((h.compress (affineOriginStage H).val.direction).weight x).val + T x.val.val
    rw [hcoe _ hx', hcoe x hx]
    exact hb _ hx hx'
  let D₁ (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) := (E.perturb p.1.val p.2.val).oddTransform
  let D₂ (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
    ((E.perturb p.1.val p.2.val).rotate U hU hU').oddTransform
  let F := comap (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => p.2.val) (𝓝 0)
  have hF : Tendsto (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => p.2.val * ‖t‖) F (𝓝 0) := by
    have h₁ := (tendsto_comap (f := fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => p.2.val)
      (x := 𝓝 0)).mul_const ‖t‖
    rwa [zero_mul] at h₁
  have hcomp (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
      OddTransform.Comparable (D₁ p) (D₂ p) (p.2.val * ‖t‖) := by
    refine Diagonalization.comparable (E.perturb p.1.val p.2.val)
      ((E.perturb p.1.val p.2.val).rotate U hU hU') p.1.property p.2.property
      (E.le_abs_perturb_weight (normalWeight_nonneg h _) p.1.property p.2.property) t ht
      fun x => ?_
    change U (p.1.val • (U.symm x.val + p.2.val •
        (h.compress (affineOriginStage H).val.direction).weight
          ⟨U.symm x.val, hU' x.val x.property⟩)) =
      p.1.val • (x.val + p.2.val • (h.compress (affineOriginStage H).val.direction).weight x) +
        (p.1.val * p.2.val) • t x.val
    rw [map_smul, map_add, map_smul, U.apply_symm_apply, hd, smul_add p.2.val, ← add_assoc,
      smul_add p.1.val, smul_smul]
  have hlim := OddTransform.tendsto_fieldHom_sub (l := F) D₁ D₂ (fun p => p.2.val * ‖t‖) hF
    (Eventually.of_forall fun p => mul_nonneg (le_of_lt p.2.property) (opNorm_nonneg t))
    (Eventually.of_forall hcomp) f
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_comap.mp (hlim.eventually (eventually_lt_nhds hε)))
  refine ⟨δ, hδ, fun l s x hs => ?_⟩
  by_cases hl : 0 < (l : ℝ)
  swap
  · rw [excitedPoint_of_not_pos h hl, map_zero, sub_zero, norm_zero]
    exact hε.le
  let p : Ioi (0 : ℝ) × Ioi (0 : ℝ) :=
    (⟨Real.sqrt s / l, div_pos (Real.sqrt_pos.mpr s.property.1) hl⟩, ⟨s, s.property.1⟩)
  have hsmall : ‖(D₁ p).fieldHom f - (D₂ p).fieldHom f‖ < ε := by
    refine hδ' (y := (s : ℝ)) ?_ p rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos s.property.1]
  let V := secondQuantizationEquiv U
  have hP : V.conjStarAlgEquiv (rankOne ℂ FockSpace.vacuum FockSpace.vacuum) =
      rankOne ℂ FockSpace.vacuum FockSpace.vacuum := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : V FockSpace.vacuum = FockSpace.vacuum := secondQuantization_vacuum U
    change V (⟪FockSpace.vacuum, V.symm v⟫_ℂ • FockSpace.vacuum) =
      ⟪FockSpace.vacuum, v⟫_ℂ • FockSpace.vacuum
    rw [map_smul, hv, ← V.inner_map_map, V.apply_symm_apply, hv]
  have hrot : V.conjStarAlgEquiv ((D₁ p).fieldHom f x) = (D₂ p).fieldHom f x :=
    ((E.perturb p.1.val p.2.val).rotate_fieldAt U hU hU' x f).symm
  have e : V.conjStarAlgEquiv (excitedPoint h l s f x) - excitedPoint h l s f x =
      ((D₂ p).fieldHom f x - (D₁ p).fieldHom f x) *
        (1 - rankOne ℂ FockSpace.vacuum FockSpace.vacuum) := by
    rw [excitedPoint_of_pos h hl, map_mul, map_sub, map_one, hP, sub_mul]
    exact congrArg₂ (· - ·) (congrArg (· * _) hrot) rfl
  rw [e]
  have hn : ‖(1 - rankOne ℂ FockSpace.vacuum FockSpace.vacuum :
      Fock (OriginNormal H) →L[ℂ] Fock (OriginNormal H))‖ ≤ 1 :=
    (OddTransform.isStarProjection_complement FockSpace.norm_vacuum).norm_le
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans ?_)
  have h₁ := ((D₂ p).fieldHom f - (D₁ p).fieldHom f).toBCF.norm_coe_le_norm x
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, norm_sub_rev ((D₂ p).fieldHom f)] at h₁
  exact h₁.trans hsmall.le

end Bost.Amenable.HigsonKasparov
