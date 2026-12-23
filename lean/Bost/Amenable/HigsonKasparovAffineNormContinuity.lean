module

public import Bost.Amenable.HigsonKasparovStageContinuity
public import Bost.Amenable.HigsonKasparovFrameExtension

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

theorem continuous_of_joint_norm {Y X A : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace X] [T2Space X] [NormedAddCommGroup A]
    (E : Y → X ≃ₜ X) (hE : Continuous fun z : Y × X => E z.1 z.2)
    (F : Y → C₀(X,A)) (f : C₀(X,A)) (hF : Continuous fun z : Y × X => F z.1 z.2)
    (hnorm : ∀ y x, ‖F y x‖ = ‖f ((E y).symm x)‖) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let D := {x : X | ε/4 ≤ ‖f x‖}
  have hD : IsCompact D := Bost.Analytic.isCompact_c0_superlevel f (by positivity)
  obtain ⟨K,hK,hy⟩ := exists_compact_mem_nhds y
  let L := (fun z : Y × X => E z.1 z.2) '' (K ×ˢ D)
  have hL : IsCompact L := (hK.prod hD).image hE
  have hcont : Continuous fun z : Y × X => dist (F z.1 z.2) (F y z.2) :=
    hF.dist ((F y).continuous.comp continuous_snd)
  have hnear : ∀ᶠ y' in 𝓝 y, ∀ x ∈ L, dist (F y' x) (F y x) < ε/2 := by
    apply hL.eventually_forall_of_forall_eventually
    intro x _
    apply hcont.continuousAt.eventually_lt continuousAt_const
    simpa only [dist_self] using half_pos he
  have hyK := mem_of_mem_nhds hy
  filter_upwards [hnear,hy] with y' hh hy'
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (BoundedContinuousFunction.norm_le (half_pos he).le).mpr
  intro x
  change ‖F y' x-F y x‖ ≤ ε/2
  by_cases hx : x ∈ L
  · simpa only [dist_eq_norm] using (hh x hx).le
  · have hD' (p : Y) (hp : p ∈ K) : ‖f ((E p).symm x)‖ < ε/4 := by
      apply lt_of_not_ge
      intro h
      exact hx ⟨(p,(E p).symm x),⟨hp,h⟩,(E p).apply_symm_apply x⟩
    linarith [norm_sub_le (F y' x) (F y x),(hnorm y' x).symm ▸ hD' y' hy',
      (hnorm y x).symm ▸ hD' y hyK]

abbrev AffineParameters (d : ℕ) := orthogonalOperators d × RealVec d

instance (d : ℕ) : CompactSpace (orthogonalOperators d) := isCompact_iff_compactSpace.mp (orthogonalOperators_isCompact d)

def parameterOrthogonal {d : ℕ} (p : AffineParameters d) : RealVec d ≃ₗᵢ[ℝ] RealVec d :=
  orthogonalEquivOfOperator p.1.val p.1.property

def parameterAffineHomeo {d : ℕ} (p : AffineParameters d) : StageSpace d ≃ₜ StageSpace d :=
  stageAffineHomeo (parameterOrthogonal p) p.2

theorem continuous_parameterOrthogonal_apply {d : ℕ} (x : RealVec d) :
    Continuous fun p : AffineParameters d => parameterOrthogonal p x :=
  (ContinuousLinearMap.apply ℝ _ x).continuous.comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_parameterOrthogonal_inverse {d : ℕ} (x : RealVec d) :
    Continuous fun p : AffineParameters d => (parameterOrthogonal p).symm x := by
  have he (p : AffineParameters d) : p.1.val.adjoint x = (parameterOrthogonal p).symm x := by
    apply (parameterOrthogonal p).injective
    apply ext_inner_right ℝ
    intro y
    let u := parameterOrthogonal p
    change ⟪u (p.1.val.adjoint x),y⟫_ℝ = ⟪u (u.symm x),y⟫_ℝ
    nth_rw 1 [← u.apply_symm_apply y]
    rw [u.inner_map_map,ContinuousLinearMap.adjoint_inner_left,u.apply_symm_apply]
    change ⟪x,u (u.symm y)⟫_ℝ = ⟪x,y⟫_ℝ
    rw [LinearIsometryEquiv.apply_symm_apply]
  have h : Continuous (fun p : AffineParameters d => p.1.val.adjoint x) :=
    (ContinuousLinearMap.apply ℝ (RealVec d) x).continuous.comp (ContinuousLinearMap.adjoint.continuous.comp
      (continuous_subtype_val.comp continuous_fst))
  simpa only [he] using h

theorem continuous_parameterAffineHomeo {d : ℕ} :
    Continuous fun z : AffineParameters d × StageSpace d => parameterAffineHomeo z.1 z.2 := by
  have h := Bost.Analytic.continuous_uncurry_isometric (fun (p : AffineParameters d) (x : RealVec d) => parameterOrthogonal p x)
    (fun p => (parameterOrthogonal p).isometry) continuous_parameterOrthogonal_apply
  exact continuous_snd.fst.prodMk ((h.comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk
    ((h.comp (continuous_fst.prodMk continuous_snd.snd.snd)).add continuous_fst.snd))

theorem continuous_parameterAffineHomeo_symm {d : ℕ} :
    Continuous fun z : AffineParameters d × StageSpace d => (parameterAffineHomeo z.1).symm z.2 := by
  have h := Bost.Analytic.continuous_uncurry_isometric (fun (p : AffineParameters d) (x : RealVec d) => (parameterOrthogonal p).symm x)
    (fun p => (parameterOrthogonal p).symm.isometry) continuous_parameterOrthogonal_inverse
  let q₁ (z : AffineParameters d × StageSpace d) : AffineParameters d × RealVec d := (z.1,z.2.2.1)
  have hq₁ : Continuous q₁ := continuous_fst.prodMk continuous_snd.snd.fst
  have h₁ : Continuous fun z : AffineParameters d × StageSpace d => (parameterOrthogonal z.1).symm z.2.2.1 :=
    by
      change Continuous ((fun z : AffineParameters d × RealVec d => (parameterOrthogonal z.1).symm z.2) ∘ q₁)
      exact h.comp hq₁
  let arg (z : AffineParameters d × StageSpace d) : RealVec d := z.2.2.2-z.1.2
  have harg : Continuous arg := continuous_snd.snd.snd.sub continuous_fst.snd
  let q (z : AffineParameters d × StageSpace d) : AffineParameters d × RealVec d := (z.1,arg z)
  have hq : Continuous q := continuous_fst.prodMk harg
  have h₂ : Continuous fun z : AffineParameters d × StageSpace d => (parameterOrthogonal z.1).symm (arg z) :=
    by
      change Continuous ((fun z : AffineParameters d × RealVec d => (parameterOrthogonal z.1).symm z.2) ∘ q)
      exact h.comp hq
  exact continuous_snd.fst.prodMk (h₁.prodMk h₂)

theorem continuous_parameterFiberAction {d : ℕ} :
    Continuous fun z : AffineParameters d × SpinOps d => stageFiberAction (parameterOrthogonal z.1) z.2 := by
  let U (p : AffineParameters d) := fockAction (complexifyCoordinates (parameterOrthogonal p))
  have h₁ : Continuous fun p => (U p).toContinuousLinearMap :=
    continuous_real_fockAction _ (fun _ => continuous_parameterOrthogonal_apply _)
  let V (p : AffineParameters d) := fockAction (complexifyCoordinates (parameterOrthogonal p).symm)
  have h₂ : Continuous fun p => (V p).toContinuousLinearMap :=
    continuous_real_fockAction _ (fun _ => continuous_parameterOrthogonal_inverse _)
  have hUV (p : AffineParameters d) : V p = (U p).symm := by
    apply LinearIsometryEquiv.ext
    intro x
    apply (U p).injective
    change (U p * V p) x = _
    change (fockAction (complexifyCoordinates (parameterOrthogonal p)) *
      fockAction (complexifyCoordinates (parameterOrthogonal p).symm)) x = _
    rw [← fockAction_mul,← complexifyCoordinates_mul,show parameterOrthogonal p*(parameterOrthogonal p).symm=1
      from mul_inv_cancel _,complexifyCoordinates_one,fockAction_one]
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  change Continuous fun z : AffineParameters d × SpinOps d => (U z.1).conjStarAlgEquiv z.2
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply,← hUV]
  exact ((h₁.comp continuous_fst).clm_comp (continuous_snd.clm_comp (h₂.comp continuous_fst)))

theorem continuous_parameterAffineFunction {d : ℕ} (f : Stage d) :
    Continuous fun p : AffineParameters d => stageAffineFunction (parameterOrthogonal p) p.2 f := by
  let F (p : AffineParameters d) := stageAffineFunction (parameterOrthogonal p) p.2 f
  have hEval : Continuous (fun z : AffineParameters d × StageSpace d => F z.1 z.2) := by
    change Continuous fun z : AffineParameters d × StageSpace d =>
      stageFiberAction (parameterOrthogonal z.1) (f ((parameterAffineHomeo z.1).symm z.2))
    let q (z : AffineParameters d × StageSpace d) : AffineParameters d × SpinOps d :=
      (z.1,f ((parameterAffineHomeo z.1).symm z.2))
    have hq : Continuous q := continuous_fst.prodMk (f.continuous.comp continuous_parameterAffineHomeo_symm)
    change Continuous ((fun z : AffineParameters d × SpinOps d => stageFiberAction (parameterOrthogonal z.1) z.2) ∘ q)
    exact (continuous_parameterFiberAction (d:=d)).comp hq
  have hNorm (p : AffineParameters d) (x : StageSpace d) : ‖F p x‖ = ‖f ((parameterAffineHomeo p).symm x)‖ := by
    let E := stageFiberAction (parameterOrthogonal p)
    change ‖E (f ((parameterAffineHomeo p).symm x))‖ = _
    let a := f ((parameterAffineHomeo p).symm x)
    apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le (A:=SpinOps d) (B:=SpinOps d) E.toNonUnitalStarAlgHom a)
    have hc := NonUnitalStarAlgHom.norm_apply_le (A:=SpinOps d) (B:=SpinOps d) E.symm.toNonUnitalStarAlgHom (E a)
    change ‖E.symm (E a)‖ ≤ ‖E a‖ at hc
    rwa [StarAlgEquiv.symm_apply_apply] at hc
  exact continuous_of_joint_norm (Y:=AffineParameters d) (X:=StageSpace d) (A:=SpinOps d)
    parameterAffineHomeo continuous_parameterAffineHomeo F f hEval hNorm

end Bost.Amenable.HigsonKasparov
