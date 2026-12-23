module

public import Bost.Amenable.HigsonKasparovAffineOrbitCoordinates

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

theorem parameterOrthogonal_coordinateOperator {d : ℕ} (u : RealVec d ≃ₗᵢ[ℝ] RealVec d) (b : RealVec d) :
    parameterOrthogonal (⟨u.toLinearIsometry.toContinuousLinearMap,u.norm_map⟩,b) = u := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

theorem near_affineFunction {d : ℕ} (f : Stage d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u : RealVec d ≃ₗᵢ[ℝ] RealVec d) (b : RealVec d),
      ‖u.toLinearIsometry.toContinuousLinearMap-1‖ < δ → ‖b‖ < δ →
      dist (stageAffineFunction u b f) f < ε := by
  let p₀ : AffineParameters d := (⟨1,fun _ => rfl⟩,0)
  have hp₀ : parameterOrthogonal p₀ = 1 := by
    apply LinearIsometryEquiv.ext
    intro x
    rfl
  have hc : ContinuousAt (fun p : AffineParameters d => stageAffineFunction (parameterOrthogonal p) p.2 f) p₀ :=
    (continuous_parameterAffineFunction f).continuousAt
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ,hδ,?_⟩
  intro u b hu hb
  let p : AffineParameters d := (⟨u.toLinearIsometry.toContinuousLinearMap,u.norm_map⟩,b)
  have hp : dist p p₀ < δ := by
    rw [Prod.dist_eq]
    change max (dist u.toLinearIsometry.toContinuousLinearMap 1) (dist b 0) < δ
    rw [dist_eq_norm,dist_zero_right]
    exact max_lt hu hb
  have he := hnear hp
  change dist (stageAffineFunction (parameterOrthogonal p) b f) (stageAffineFunction (parameterOrthogonal p₀) 0 f) < ε at he
  rwa [parameterOrthogonal_coordinateOperator,hp₀,stageAffineFunction_one] at he

def stageDist (n : ℕ) (f g : Stage n) : ℝ := dist f g

theorem coordinate_orbit_stageDist {m n k l d : ℕ} (p : RealVec m ≃ᵃⁱ[ℝ] RealVec k)
    (q : RealVec (k+l) ≃ᵃⁱ[ℝ] RealVec (m+n)) (a : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec d)
    (u : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n)) (b : RealVec (m+n))
    (he : ∀ x : RealVec m, q (leftCoordinateIncl k l (p x)) = u (leftCoordinateIncl m n x)+b)
    (f : Stage m) :
    stageDist d (stageOfAffineIso (q.trans a) (stageTransition k l (stageOfAffineIso p f)))
      (stageOfAffineIso a (stageTransition m n f)) =
      stageDist (m+n) (stageAffineFunction u b (stageTransition m n f)) (stageTransition m n f) :=
  coordinate_orbit_distance p q a u b he f

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Group G] (A : AffineData H G)

abbrev OrbitDim (g : G) (P : FiniteAffineStage H) :=
  finiteAffineDim H P+finiteAffineComplementDim H P (orbitJoin A g P)

def orbitTransition (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P) : Stage (OrbitDim A g P) :=
  stageTransition (finiteAffineDim H P) (finiteAffineComplementDim H P (orbitJoin A g P)) f

def orbitStageDistance (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P)
    (u : RealVec (OrbitDim A g P) ≃ₗᵢ[ℝ] RealVec (OrbitDim A g P)) : ℝ :=
  stageDist (OrbitDim A g P) (stageAffineFunction u (orbitOffset A g P) (orbitTransition A g P f)) (orbitTransition A g P f)

theorem hilbertStageInclude_dist (R : FiniteAffineStage H) (v w : finiteAffineAlg R) :
    dist (hilbertStageInclude H R v) (hilbertStageInclude H R w) = dist v w := by
  rw [dist_eq_norm (hilbertStageInclude H R v) (hilbertStageInclude H R w),dist_eq_norm v w,
    ← map_sub (hilbertStageInclude H R),norm_hilbertStageInclude]

theorem orbit_distance_common_stage (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    dist (hilbertAlgebraAction A g (hilbertStageInclude H P f)) (hilbertStageInclude H P f) =
      dist (finiteAffineTransition (orbitRight A g P) (finiteAffineMoveAlgEquiv A g P f))
        (finiteAffineTransition (orbitLeft A g P) f) := by
  let Q := finiteAffineMove A g P
  let R := orbitJoin A g P
  have h₁ : hilbertAlgebraAction A g (hilbertStageInclude H P f) =
      hilbertStageInclude H R (finiteAffineTransition (orbitRight A g P) (finiteAffineMoveAlgEquiv A g P f)) :=
    (hilbertAlgebraAction_stage A g P f).trans
      (hilbertStageInclude_map H Q R (orbitRight A g P) (finiteAffineMoveAlgEquiv A g P f)).symm
  have h₂ : hilbertStageInclude H P f = hilbertStageInclude H R (finiteAffineTransition (orbitLeft A g P) f) :=
    (hilbertStageInclude_map H P R (orbitLeft A g P) f).symm
  rw [h₁,h₂,hilbertStageInclude_dist]

theorem orbitCoordinates_trans (g : G) (P : FiniteAffineStage H) :
    (orbitAffineCoordinates A g P).trans
      (adaptedToStandardCoordinates P (orbitJoin A g P) (orbitLeft A g P)) =
      adaptedToStandardCoordinates (finiteAffineMove A g P) (orbitJoin A g P) (orbitRight A g P) := by
  let Q := finiteAffineMove A g P
  let R := orbitJoin A g P
  let a := adaptedToStandardCoordinates P R (orbitLeft A g P)
  let a' := adaptedToStandardCoordinates Q R (orbitRight A g P)
  apply AffineIsometryEquiv.ext
  intro x
  change a (a.symm (a' x)) = a' x
  exact a.apply_symm_apply _

theorem orbit_distance_coordinate (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P)
    (u : RealVec (OrbitDim A g P) ≃ₗᵢ[ℝ] RealVec (OrbitDim A g P))
    (hu : ∀ x, u (leftCoordinateIncl _ _ x) = orbitFrame A g P x) :
    stageDist (finiteAffineDim H (orbitJoin A g P)) (stageOfAffineIso ((orbitAffineCoordinates A g P).trans
      (adaptedToStandardCoordinates P (orbitJoin A g P) (orbitLeft A g P)))
      (stageTransition (finiteAffineDim H (finiteAffineMove A g P))
        (finiteAffineComplementDim H (finiteAffineMove A g P) (orbitJoin A g P))
        (stageOfAffineIso (finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P)) f)))
      (stageOfAffineIso (adaptedToStandardCoordinates P (orbitJoin A g P) (orbitLeft A g P))
        (orbitTransition A g P f)) = orbitStageDistance A g P f u := by
  let Q := finiteAffineMove A g P
  let R := orbitJoin A g P
  let m := finiteAffineDim H P
  let n := finiteAffineComplementDim H P R
  let k := finiteAffineDim H Q
  let l := finiteAffineComplementDim H Q R
  let p := finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P)
  let q := orbitAffineCoordinates A g P
  let a := adaptedToStandardCoordinates P R (orbitLeft A g P)
  have he (x : RealVec m) : q (leftCoordinateIncl k l (p x)) = u (leftCoordinateIncl m n x)+orbitOffset A g P :=
    (orbit_frame_affine A g P x).trans (congrArg (fun y => y+orbitOffset A g P) (hu x).symm)
  let v : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n) := u
  let b : RealVec (m+n) := orbitOffset A g P
  let F : Stage m := f
  rw [orbitStageDistance,orbitTransition]
  simp only [OrbitDim]
  exact @coordinate_orbit_stageDist (finiteAffineDim H P) (finiteAffineComplementDim H P (orbitJoin A g P))
    (finiteAffineDim H (finiteAffineMove A g P)) (finiteAffineComplementDim H (finiteAffineMove A g P) (orbitJoin A g P))
    (finiteAffineDim H (orbitJoin A g P)) p q a v b he F

theorem orbit_distance_extension (g : G) (P : FiniteAffineStage H) (f : finiteAffineAlg P)
    (u : RealVec (OrbitDim A g P) ≃ₗᵢ[ℝ] RealVec (OrbitDim A g P))
    (hu : ∀ x, u (leftCoordinateIncl _ _ x) = orbitFrame A g P x) :
    dist (finiteAffineTransition (orbitRight A g P) (finiteAffineMoveAlgEquiv A g P f))
        (finiteAffineTransition (orbitLeft A g P) f) = orbitStageDistance A g P f u := by
  have h := orbit_distance_coordinate A g P f u hu
  rw [orbitCoordinates_trans A g P] at h
  exact h

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem continuousAt_hilbertStage_orbit_one (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    ContinuousAt (fun g : G => hilbertAlgebraAction A g (hilbertStageInclude H P f)) 1 := by
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let m := finiteAffineDim H P
  have hs (n : Fin (m+2)) := near_affineFunction (stageTransition m n.val f) ε hε
  choose δ hδ hnear using hs
  have ht (n : Fin (m+2)) := near_frame_extension (m:=m) (n:=n.val) (δ n) (hδ n)
  choose η hη hframe using ht
  have hposition (n : Fin (m+2)) :
      ∀ᶠ g in 𝓝 (1 : G), ‖affineIsometry A g (finiteAffineOrigin H P)-finiteAffineOrigin H P‖ < δ n := by
    have hC : Continuous (fun g => affineIsometry A g (finiteAffineOrigin H P)) :=
      (hlinear _).add hcocycle
    have hE : affineIsometry A 1 (finiteAffineOrigin H P) = finiteAffineOrigin H P := by rw [affineIsometry_one]; rfl
    have hCn : Continuous fun g => ‖affineIsometry A g (finiteAffineOrigin H P)-finiteAffineOrigin H P‖ :=
      (hC.sub continuous_const).norm
    have h0 : ‖affineIsometry A 1 (finiteAffineOrigin H P)-finiteAffineOrigin H P‖ < δ n := by
      rw [hE,sub_self,norm_zero]
      exact hδ n
    exact hCn.continuousAt.eventually_lt continuousAt_const h0
  have hvec (n : Fin (m+2)) (i : Fin m) :
      ∀ᶠ g in 𝓝 (1 : G), ‖A.linear g (finiteAffineLinearChart H P (EuclideanSpace.single i 1) : H)-
        (finiteAffineLinearChart H P (EuclideanSpace.single i 1) : H)‖ < η n := by
    let x := (finiteAffineLinearChart H P (EuclideanSpace.single i 1) : H)
    have hC : Continuous fun g => ‖A.linear g x-x‖ := ((hlinear x).sub continuous_const).norm
    apply hC.continuousAt.eventually_lt continuousAt_const
    change ‖A.linear 1 x-x‖ < η n
    rw [map_one,LinearIsometryEquiv.coe_one,id_eq,sub_self,norm_zero]
    exact hη n
  filter_upwards [eventually_all.mpr hposition,eventually_all.mpr (fun n => eventually_all.mpr (hvec n))] with g hg hg'
  let n : Fin (m+2) := ⟨finiteAffineComplementDim H P (orbitJoin A g P),by
    have h := orbitComplement_bound A g P
    omega⟩
  obtain ⟨u,hu,hue⟩ := hframe n (orbitFrame A g P) (fun i => by
    rw [orbitFrame_norm_difference]
    exact hg' n i)
  have hb : ‖orbitOffset A g P‖ < δ n := by
    rw [orbitOffset_norm]
    exact hg n
  rw [Bost.IsometricAction.one_apply]
  change dist (hilbertAlgebraAction A g (hilbertStageInclude H P f)) (hilbertStageInclude H P f) < ε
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

theorem continuous_hilbertStage_orbit (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    Continuous (fun g : G => hilbertAlgebraAction A g (hilbertStageInclude H P f)) := by
  let α := hilbertAlgebraAction A
  let a := hilbertStageInclude H P f
  have h := continuousAt_hilbertStage_orbit_one A hlinear hcocycle P f
  apply continuous_iff_continuousAt.mpr
  intro g
  have hm : Tendsto (fun t : G => g⁻¹*t) (𝓝 g) (𝓝 1) := by
    have hh : Continuous (fun t : G => g⁻¹*t) := continuous_const.mul continuous_id
    have he := hh.continuousAt (x:=g)
    change Tendsto (fun t : G => g⁻¹*t) (𝓝 g) (𝓝 (g⁻¹*g)) at he
    rw [inv_mul_cancel] at he
    exact he
  have h1 : Tendsto (fun t => α (g⁻¹*t) a) (𝓝 g) (𝓝 (α 1 a)) := h.tendsto.comp hm
  have h2 : Tendsto (fun t => α g (α (g⁻¹*t) a)) (𝓝 g) (𝓝 (α g (α 1 a))) :=
    (α.continuous g).continuousAt.tendsto.comp h1
  have he (t : G) : α g (α (g⁻¹*t) a) = α t a := by
    rw [← α.mul_apply,← mul_assoc,mul_inv_cancel,one_mul]
  change Tendsto (fun t => α t a) (𝓝 g) (𝓝 (α g a))
  simpa only [he,α.one_apply] using h2

theorem hilbertAlgebraAction_stronglyContinuous (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) : (hilbertAlgebraAction A).StronglyContinuous where
  continuous_orbit x := by
    let α := hilbertAlgebraAction A
    apply Bost.KK.External.continuous_of_dense_isometric (fun g x => α g x) α.isometry
      (dense_hilbertStageIncludes H) _ x
    intro y hy
    obtain ⟨P,f,rfl⟩ := mem_iUnion.mp hy
    exact continuous_hilbertStage_orbit A hlinear hcocycle P f

end Bost.Amenable.HigsonKasparov
