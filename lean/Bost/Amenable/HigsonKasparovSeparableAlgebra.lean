module

public import Bost.Amenable.HigsonKasparovFrameAction
public import Bost.Amenable.HigsonKasparovAffineStrongContinuity
public import Bost.Amenable.HigsonKasparovAffineCenter
public import Bost.KK.SuspensionAlgebra

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Group G]
  (A : AffineData H G)

theorem near_hilbertStage_orbit (P : FiniteAffineStage H) (f : finiteAffineAlg P) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : G,
      ‖affineIsometry A g (finiteAffineOrigin H P)-finiteAffineOrigin H P‖ < δ →
      (∀ i : Fin (finiteAffineDim H P),
        ‖A.linear g (finiteAffineLinearChart H P (EuclideanSpace.single i 1) : H) -
          (finiteAffineLinearChart H P (EuclideanSpace.single i 1) : H)‖ < δ) →
      dist (hilbertAlgebraAction A g (hilbertStageInclude H P f)) (hilbertStageInclude H P f) < ε := by
  let m := finiteAffineDim H P
  have hs (n : Fin (m+2)) := near_affineFunction (stageTransition m n.val f) ε hε
  choose δ hδ hnear using hs
  have ht (n : Fin (m+2)) := near_frame_extension (m:=m) (n:=n.val) (δ n) (hδ n)
  choose η hη hframe using ht
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m+2))) (fun n => min (δ n) (η n))
    Finset.univ_nonempty
  refine ⟨min (δ a) (η a),lt_min (hδ a) (hη a),?_⟩
  intro g hg hg'
  let n : Fin (m+2) := ⟨finiteAffineComplementDim H P (orbitJoin A g P),by
    have h := orbitComplement_bound A g P
    omega⟩
  have hmin : min (δ a) (η a) ≤ min (δ n) (η n) := ha n (Finset.mem_univ _)
  obtain ⟨u,hu,hue⟩ := hframe n (orbitFrame A g P) (fun i => by
    rw [orbitFrame_norm_difference]
    exact (hg' i).trans_le (hmin.trans (min_le_right _ _)))
  have hb : ‖orbitOffset A g P‖ < δ n := by
    rw [orbitOffset_norm]
    exact hg.trans_le (hmin.trans (min_le_left _ _))
  rw [orbit_distance_common_stage A g P f,orbit_distance_extension A g P f u hue]
  let v : RealVec (m+n.val) ≃ₗᵢ[ℝ] RealVec (m+n.val) := u
  let b : RealVec (m+n.val) := orbitOffset A g P
  have hv : ‖v.toLinearIsometry.toContinuousLinearMap-1‖ < δ n := hu
  have hb' : ‖b‖ < δ n := hb
  have he := hnear n v b hv hb'
  rw [orbitStageDistance,orbitTransition,stageDist]
  simp only [OrbitDim]
  dsimp only [n,m,v,b] at he
  exact he

variable (H) [SeparableSpace H]

def denseAffineStage (n : ℕ) : FiniteAffineStage H :=
  ⟨(denseFiniteSpan H n).toAffineSubspace,⟨⟨⟨0,(denseFiniteSpan H n).zero_mem⟩⟩,
    by rw [Submodule.toAffineSubspace_direction]; infer_instance⟩⟩

theorem denseAffineStage_mono : Monotone (denseAffineStage H) := denseFiniteSpan_mono H

theorem exists_denseAffineStage_approx (P : FiniteAffineStage H) (f : finiteAffineAlg P) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ b : finiteAffineAlg (denseAffineStage H n),
      dist (hilbertStageInclude H (denseAffineStage H n) b) (hilbertStageInclude H P f) < ε := by
  let A := universalAffineData H
  obtain ⟨δ,hδ,hnear⟩ := near_hilbertStage_orbit A P f ε hε
  let m := finiteAffineDim H P
  let v (i : Fin m) := finiteAffineIncl H P (EuclideanSpace.single i 1)
  have hv : Orthonormal ℝ v := EuclideanSpace.orthonormal_single.comp_linearIsometry (finiteAffineIncl H P)
  obtain ⟨n,w,hw,hwmem,hwnear⟩ := exists_orthonormal_frame_denseFiniteSpan v hv δ hδ
  obtain ⟨U,hU⟩ := exists_orthogonal_isometry_of_frames v w hv hw
  obtain ⟨j,hj⟩ := (denseRange_denseSeq H).exists_dist_lt (finiteAffineOrigin H P : H) hδ
  let a := denseSeq H j
  let N := max n (j+1)
  have ha : a ∈ denseFiniteSpan H N :=
    Submodule.subset_span ⟨⟨j,lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right n (j+1))⟩,rfl⟩
  let g := U.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (a-U (finiteAffineOrigin H P)))
  have hgon : affineIsometry A g (finiteAffineOrigin H P) = a := by
    rw [universalAffineData_apply]
    change U (finiteAffineOrigin H P : H)+(a-U (finiteAffineOrigin H P)) = a
    abel
  have hlinear : A.linear g = U := rfl
  have hmove : finiteAffineMove A g P ≤ denseAffineStage H N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := (AffineSubspace.mem_map.mp hx)
    let y := (finiteAffineChart H P).symm ⟨p,hp⟩
    have he : (finiteAffineChart H P y : H) = p :=
      congrArg Subtype.val ((finiteAffineChart H P).apply_symm_apply ⟨p,hp⟩)
    have hmem : U (finiteAffineIncl H P y) ∈ denseFiniteSpan H N := by
      have hy := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.sum_repr y
      rw [← hy,map_sum,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul,map_smul]
      apply Submodule.smul_mem
      rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
      change U (v i) ∈ denseFiniteSpan H N
      rw [hU]
      exact denseFiniteSpan_mono H (le_max_left n (j+1)) (hwmem i)
    change affineIsometry A g p ∈ denseFiniteSpan H N
    rw [← he,finiteAffineChart_apply,affineIsometry_apply,hlinear,map_add]
    have hgC : A.cocycle g = a-U (finiteAffineOrigin H P : H) := by
      change U 0+(a-U (finiteAffineOrigin H P : H)) = _
      rw [map_zero,zero_add]
    rw [hgC]
    change U (finiteAffineIncl H P y)+U (finiteAffineOrigin H P : H)+(a-U (finiteAffineOrigin H P : H)) ∈ _
    have hh : U (finiteAffineIncl H P y)+U (finiteAffineOrigin H P : H)+(a-U (finiteAffineOrigin H P : H)) =
      U (finiteAffineIncl H P y)+a := by abel
    rw [hh]
    exact Submodule.add_mem _ hmem ha
  have hnear' : dist (hilbertAlgebraAction A g (hilbertStageInclude H P f)) (hilbertStageInclude H P f) < ε := by
    apply hnear g
    · rw [hgon,← dist_eq_norm]
      exact (dist_comm _ _).trans_lt hj
    · intro i
      rw [hlinear]
      change ‖U (v i)-v i‖ < δ
      rw [hU]
      exact hwnear i
  rw [hilbertAlgebraAction_stage] at hnear'
  refine ⟨N,finiteAffineTransition hmove (finiteAffineMoveAlgEquiv A g P f),?_⟩
  rwa [hilbertStageInclude_map]

theorem dense_denseAffineStageIncludes :
    Dense (⋃ n, range (hilbertStageInclude H (denseAffineStage H n)) : Set (HilbertAlgebra H)) := by
  have hs : (⋃ P, range (hilbertStageInclude H P) : Set (HilbertAlgebra H)) ⊆
      closure (⋃ n, range (hilbertStageInclude H (denseAffineStage H n))) := by
    intro x hx
    obtain ⟨P,f,rfl⟩ := mem_iUnion.mp hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,b,hb⟩ := exists_denseAffineStage_approx H P f ε hε
    exact ⟨hilbertStageInclude H (denseAffineStage H n) b,mem_iUnion.mpr ⟨n,b,rfl⟩,by simpa only [dist_comm] using hb⟩
  intro x
  exact closure_minimal hs isClosed_closure (dense_hilbertStageIncludes H x)

theorem stage_separable (m : ℕ) : SeparableSpace (Stage m) := by
  change SeparableSpace C₀(StageSpace m,SpinOps m)
  let _ : SecondCountableTopology (SpinOps m) := inferInstanceAs (SecondCountableTopology (Fock m →L[ℂ] Fock m))
  let _ : SecondCountableTopology (StageSpace m) := inferInstanceAs (SecondCountableTopology (ℝ × (RealVec m × RealVec m)))
  let _ : SecondCountableTopology C₀(StageSpace m,SpinOps m) := Bost.KK.Suspension.secondCountableTopology_c0
  infer_instance

instance hilbertAlgebra_separable : SeparableSpace (HilbertAlgebra H) := by
  have hs : IsSeparable (⋃ n, range (hilbertStageInclude H (denseAffineStage H n)) : Set (HilbertAlgebra H)) := by
    apply IsSeparable.iUnion
    intro n
    have hC : Continuous (hilbertStageInclude H (denseAffineStage H n)) :=
      (AlgebraCompletion.continuous_of_contracting (A:=finiteAffineAlg (denseAffineStage H n)) (B:=HilbertAlgebra H) _
        (fun a => (norm_hilbertStageInclude H _ a).le))
    let _ : SeparableSpace (finiteAffineAlg (denseAffineStage H n)) := stage_separable (finiteAffineDim H (denseAffineStage H n))
    exact isSeparable_range hC
  have h := hs.closure
  rw [(dense_denseAffineStageIncludes H).closure_eq] at h
  exact isSeparable_univ_iff.mp h

end Bost.Amenable.HigsonKasparov
