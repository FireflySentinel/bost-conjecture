module

public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.Amenable.Asymptotic.LinearHomotopy
public import Bost.Amenable.Asymptotic.Equivalence
public import Bost.Amenable.Asymptotic.UniformAsymptotics

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement

variable {G J M A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [NonUnitalCStarAlgebra J] [CStarAlgebra M] [NonUnitalCStarAlgebra A]

local notation "T" => Set.Ici (1 : ℝ)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem sectionAction_continuous {B : Type*} [NonUnitalCStarAlgebra B]
    (β : IsometricAction ℂ G B) [β.StronglyContinuous] :
    (sectionAction (J := I) β).StronglyContinuous := by
  refine ⟨fun b => ?_⟩
  have hβ : Continuous fun z : G × B => β z.1 z.2 := by
    refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun z : G × B => ‖z.2 - z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto z₀)
    have h2 : Tendsto (fun z : G × B => ‖β z.1 z₀.2 - β z₀.1 z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (((IsometricAction.StronglyContinuous.continuous_orbit
        (α := β) z₀.2).comp continuous_fst).tendsto z₀)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (β z.1 z₀.2) _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub, β.norm_toMonoidHom]
  let f : C(G × I, B) := ⟨fun z => β z.1 (b z.2),
    hβ.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
  exact f.curry.continuous

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem tendsto_unit_mul_sub_uniform {αJ : IsometricAction ℂ G J} {ι : J →⋆ₙₐ[ℂ] M} {S : Set M}
    (u : QuasicentralUnit αJ ι S) {K : Set J} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ k ∈ K, ‖u.unit t * k - k‖ < ε := by
  refine eventually_forall_norm_lt_of_equicontinuous (f := fun (t : T) k => u.unit t * k - k)
    ?_ hK (fun k _ => u.approximate k) hε
  intro k
  refine Metric.equicontinuousAt_iff_right.mpr fun δ hδ => ?_
  filter_upwards [Metric.ball_mem_nhds k (half_pos hδ)] with k' hk' t
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hk'
  rw [dist_eq_norm]
  have h : u.unit t * k - k - (u.unit t * k' - k') = u.unit t * (k - k') - (k - k') := by
    rw [mul_sub]
    abel
  rw [h]
  have h1 := (norm_mul_le (u.unit t) (k - k')).trans
    (mul_le_of_le_one_left (norm_nonneg _) (u.norm_le_one t))
  have h2 := norm_sub_le (u.unit t * (k - k')) (k - k')
  linarith

theorem norm_segment_apply_le {E : Type*} [NonUnitalCStarAlgebra E] (x y : E) (r : I) :
    ‖segment x y r‖ ≤ max ‖x‖ ‖y‖ :=
  (ContinuousMap.norm_coe_le_norm _ r).trans (norm_segment_le _ _)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem exists_segmentUnit {αJ : IsometricAction ℂ G J} {ι : J →⋆ₙₐ[ℂ] M} {S : Set M}
    (u u' : QuasicentralUnit αJ ι S) (ι' : C(I, J) →⋆ₙₐ[ℂ] C(I, M))
    (hι' : ∀ k r, ι' k r = ι (k r)) :
    ∃ w : QuasicentralUnit (sectionAction (J := I) αJ) ι'
        ((ContinuousMap.const I : M → C(I, M)) '' S),
      ∀ t, w.unit t = segment (u.unit t) (u'.unit t) := by
  let : PartialOrder C(I, J) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C(I, J) := CStarAlgebra.spectralOrderedRing _
  have hcont : Continuous fun t : T => segment (u.unit t) (u'.unit t) := by
    refine continuous_iff_continuousAt.mpr fun t₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (u.continuous_unit.tendsto t₀)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (u'.continuous_unit.tendsto t₀)
    have h3 := h1.max h2
    rw [max_self] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h3
    rw [segment_sub]
    exact norm_segment_le _ _
  have hpos (t : T) : ∃ b : C(I, J), segment (u.unit t) (u'.unit t) = star b * b := by
    obtain ⟨b, hb⟩ := u.positive t
    obtain ⟨c, hc⟩ := u'.positive t
    refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ?_
    let b₁ : C(I, J) := ⟨fun r => Real.sqrt (1 - r) • b,
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)).smul
        continuous_const⟩
    let b₂ : C(I, J) := ⟨fun r => Real.sqrt r • c,
      (Real.continuous_sqrt.comp continuous_subtype_val).smul continuous_const⟩
    have h : segment (u.unit t) (u'.unit t) = star b₁ * b₁ + star b₂ * b₂ := by
      refine ContinuousMap.ext fun r => ?_
      change u.unit t + (r : ℝ) • (u'.unit t - u.unit t) =
        star (Real.sqrt (1 - r) • b) * (Real.sqrt (1 - r) • b) +
          star (Real.sqrt r • c) * (Real.sqrt r • c)
      rw [star_smul, star_smul, star_trivial (Real.sqrt (1 - (r : ℝ))),
        star_trivial (Real.sqrt (r : ℝ)), smul_mul_smul_comm,
        smul_mul_smul_comm, Real.mul_self_sqrt (sub_nonneg.mpr r.property.2),
        Real.mul_self_sqrt r.property.1, ← hb, ← hc, sub_smul, one_smul, smul_sub]
      abel
    rw [h]
    exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)
  refine ⟨{ unit := fun t => segment (u.unit t) (u'.unit t)
            continuous_unit := hcont
            positive := hpos
            norm_le_one := fun t => (norm_segment_le _ _).trans
              (max_le (u.norm_le_one t) (u'.norm_le_one t))
            approximate := fun x => ?_
            central := ?_
            invariant := fun K hK => ?_ }, fun t => rfl⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hx : IsCompact (range x) := isCompact_range x.continuous
    filter_upwards [tendsto_unit_mul_sub_uniform u hx (half_pos hε),
      tendsto_unit_mul_sub_uniform u' hx (half_pos hε)] with t h1 h2
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun r => ?_)
      (half_lt_self hε)
    have h : (segment (u.unit t) (u'.unit t) * x - x) r =
        segment (u.unit t * x r - x r) (u'.unit t * x r - x r) r := by
      change (u.unit t + (r : ℝ) • (u'.unit t - u.unit t)) * x r - x r =
        (u.unit t * x r - x r) +
          (r : ℝ) • ((u'.unit t * x r - x r) - (u.unit t * x r - x r))
      rw [add_mul, smul_mul_assoc, sub_mul, sub_sub_sub_cancel_right]
      abel
    rw [h]
    exact (norm_segment_apply_le _ _ r).trans (max_le (h1 _ (mem_range_self r)).le (h2 _ (mem_range_self r)).le)
  · rintro _ ⟨m, hm, rfl⟩
    have h1 := (u.central m hm).norm
    have h2 := (u'.central m hm).norm
    have h3 := h1.max h2
    rw [norm_zero, max_self] at h3
    refine squeeze_zero_norm (fun t => ?_) h3
    refine (ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg _))).mpr fun r => ?_
    have h : (ι' (segment (u.unit t) (u'.unit t)) * ContinuousMap.const I m -
        ContinuousMap.const I m * ι' (segment (u.unit t) (u'.unit t))) r =
        segment (ι (u.unit t) * m - m * ι (u.unit t))
          (ι (u'.unit t) * m - m * ι (u'.unit t)) r := by
      change ι' (segment (u.unit t) (u'.unit t)) r * m -
        m * ι' (segment (u.unit t) (u'.unit t)) r = _
      rw [hι']
      change ι (u.unit t + (r : ℝ) • (u'.unit t - u.unit t)) * m -
        m * ι (u.unit t + (r : ℝ) • (u'.unit t - u.unit t)) =
        (ι (u.unit t) * m - m * ι (u.unit t)) + (r : ℝ) •
          ((ι (u'.unit t) * m - m * ι (u'.unit t)) - (ι (u.unit t) * m - m * ι (u.unit t)))
      rw [map_add, ← Complex.coe_smul (r : ℝ) (u'.unit t - u.unit t), map_smul, map_sub,
        Complex.coe_smul]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub]
      abel
    rw [h]
    exact norm_segment_apply_le _ _ r
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (u.invariant K hK) (ε / 2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp (u'.invariant K hK) (ε / 2) (half_pos hε)]
      with t h1 h2 g hg
    have e1 := h1 g hg
    have e2 := h2 g hg
    rw [dist_zero_left] at e1 e2 ⊢
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun r => ?_)
      (half_lt_self hε)
    have h : (sectionAction (J := I) αJ g (segment (u.unit t) (u'.unit t)) -
        segment (u.unit t) (u'.unit t)) r =
        segment (αJ g (u.unit t) - u.unit t) (αJ g (u'.unit t) - u'.unit t) r := by
      change αJ g (u.unit t + (r : ℝ) • (u'.unit t - u.unit t)) -
        (u.unit t + (r : ℝ) • (u'.unit t - u.unit t)) =
        (αJ g (u.unit t) - u.unit t) +
          (r : ℝ) • ((αJ g (u'.unit t) - u'.unit t) - (αJ g (u.unit t) - u.unit t))
      rw [map_add, ← Complex.coe_smul (r : ℝ) (u'.unit t - u.unit t), αJ.smul_toMonoidHom,
        map_sub, Complex.coe_smul]
      simp only [smul_sub]
      abel
    rw [h]
    exact (norm_segment_apply_le _ _ r).trans (max_le e1.le e2.le)

theorem eqvGen_homotopy_of_centralUnits (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (s : A → M)
    (hsc : ∀ a, Continuous fun g : G => αM g (s a))
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range ι)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range ι)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range ι)
    (αA : IsometricAction ℂ G A) (hsg : ∀ g a, αM g (s a) - s (αA g a) ∈ range ι)
    {S : Set M} (hS : range s ⊆ S) (u u' : QuasicentralUnit αJ ι S)
    (φ φ' : AsymptoticMorphism (suspensionAction αA 1) αJ)
    (h : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
      ι (φ.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (ι (u.unit t)) * s a) atTop (𝓝 0))
    (h' : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
      ι (φ'.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (ι (u'.unit t)) * s a) atTop (𝓝 0)) :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ φ' := by
  have : LocallyCompactSpace (openCube 1) := isOpen_openCube_one.locallyCompactSpace
  have : (sectionAction (J := I) αJ).StronglyContinuous := sectionAction_continuous αJ
  have : (sectionAction (J := I) αM).PreservesStar :=
    ⟨fun g f => ContinuousMap.ext fun r => IsometricAction.PreservesStar.map_star (α := αM) g (f r)⟩
  have hιn (k : J) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  have hιi : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hιn
  let ι' : C(I, J) →⋆ₙₐ[ℂ] C(I, M) :=
    { toFun := fun k => (⟨ι, hιi.continuous⟩ : C(J, M)).comp k
      map_smul' := fun c k => ContinuousMap.ext fun r => map_smul ι c (k r)
      map_zero' := ContinuousMap.ext fun _ => map_zero ι
      map_add' := fun a b => ContinuousMap.ext fun r => map_add ι (a r) (b r)
      map_mul' := fun a b => ContinuousMap.ext fun r => map_mul ι (a r) (b r)
      map_star' := fun a => ContinuousMap.ext fun r => map_star ι (a r) }
  have hι'i : Function.Injective ι' := fun a b hab =>
    ContinuousMap.ext fun r => hι (congrArg (fun f : C(I, M) => f r) hab)
  have hlift (m : C(I, M)) (hm : ∀ r, m r ∈ range ι) : m ∈ range ι' := by
    choose k hk using hm
    have hkc : Continuous k := hιi.isEmbedding.continuous_iff.mpr
      (m.continuous.congr fun r => (hk r).symm)
    exact ⟨⟨k, hkc⟩, ContinuousMap.ext hk⟩
  have hconst (m : M) (hm : m ∈ range ι) : ContinuousMap.const I m ∈ range ι' :=
    hlift _ fun _ => hm
  have hideal' (m : C(I, M)) (k : C(I, J)) : ∃ k' : C(I, J), ι' k' = m * ι' k :=
    hlift _ fun r => hideal (m r) (k r)
  have hιg' (g : G) (k : C(I, J)) :
      ι' (sectionAction (J := I) αJ g k) = sectionAction (J := I) αM g (ι' k) :=
    ContinuousMap.ext fun r => hιg g (k r)
  obtain ⟨w, hw⟩ := exists_segmentUnit u u' ι' fun _ _ => rfl
  have hwS : range (fun a => ContinuousMap.const I (s a)) ⊆
      (ContinuousMap.const I : M → C(I, M)) '' S := by
    rintro _ ⟨a, rfl⟩
    exact ⟨s a, hS (mem_range_self a), rfl⟩
  have hsc' (a : A) : Continuous fun g : G =>
      sectionAction (J := I) αM g (ContinuousMap.const I (s a)) := by
    have hc : Continuous fun m : M => ContinuousMap.const I m :=
      ContinuousMap.const'.continuous
    exact (hc.comp (hsc a)).congr fun g => ContinuousMap.ext fun _ => rfl
  obtain ⟨Φ, hΦ⟩ := exists_centralAsymptoticMorphism (sectionAction (J := I) αJ)
    (sectionAction (J := I) αM) ι' hι'i hideal' hιg' (fun a => ContinuousMap.const I (s a)) hsc'
    (fun a b => hconst _ (hmul a b)) (fun a b => hconst _ (hadd a b))
    (fun c a => hconst _ (hsmul c a)) (fun a => hconst _ (hstar a)) αA
    (fun g a => hconst _ (hsg g a)) (w.restrict hwS)
  have hend (r : I) (v : QuasicentralUnit αJ ι S) (hv : ∀ t, w.unit t r = v.unit t)
      (ψ : AsymptoticMorphism (suspensionAction αA 1) αJ)
      (hψ : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
        ι (ψ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (ι (v.unit t)) * s a) atTop (𝓝 0))
      (ev : C(I, J) →⋆ₙₐ[ℂ] J) (hev : ∀ k, ev k = k r)
      (hevg : ∀ g k, ev (sectionAction (J := I) αJ g k) = αJ g (ev k)) :
      AsymptoticEquivalent (Φ.compHom ev hevg) ψ := by
    refine asymptoticEquivalent_of_scalarSections _ _ fun f a => ?_
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun t => ι (ev (Φ.map t (scalarCoefficientSection f a))) -
        cfc (extendZero cubeCoordinate f) (ι (v.unit t)) * s a) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun t => ?_) (by
        have h := (hΦ f a).norm
        rwa [norm_zero] at h)
      have huι : IsSelfAdjoint (ι' (w.unit t)) := by
        obtain ⟨b, hb⟩ := w.positive t
        rw [hb]
        exact (IsSelfAdjoint.star_mul_self b).map ι'
      have : IsStarNormal (ι' (w.unit t)) := huι.isStarNormal
      let e : C(I, M) →⋆ₐ[ℂ] M :=
        { toFun := fun m => m r
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl
          map_star' := fun _ => rfl }
      have hec : Continuous e := continuous_eval_const r
      have heu : e (ι' (w.unit t)) = ι (v.unit t) := congrArg ι (hv t)
      have huv : IsStarNormal (ι (v.unit t)) := by
        obtain ⟨b, hb⟩ := v.positive t
        rw [hb]
        exact ((IsSelfAdjoint.star_mul_self b).map ι).isStarNormal
      have hcfc := StarAlgHom.map_cfc (S := ℂ) e (extendZero cubeCoordinate f) (ι' (w.unit t))
        (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f).continuousOn hec
        inferInstance (heu ▸ huv)
      rw [heu] at hcfc
      rw [hev, ← hcfc]
      exact ContinuousMap.norm_coe_le_norm (ι' (Φ.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (ι' (w.unit t)) * ContinuousMap.const I (s a)) r
    have h2 := (h1.sub (hψ f a)).norm
    rw [sub_zero, norm_zero] at h2
    refine h2.congr fun t => ?_
    rw [sub_sub_sub_cancel_right, ← map_sub, hιn]
    rfl
  let ev (r : I) : C(I, J) →⋆ₙₐ[ℂ] J :=
    { toFun := fun k => k r
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  have hevg (r : I) (g : G) (k : C(I, J)) :
      ev r (sectionAction (J := I) αJ g k) = αJ g (ev r k) := rfl
  have h0 := hend 0 u (fun t => by
    rw [hw]
    change u.unit t + ((0 : I) : ℝ) • (u'.unit t - u.unit t) = u.unit t
    rw [Icc.coe_zero, zero_smul, add_zero]) φ h (ev 0) (fun _ => rfl) (hevg 0)
  have h1 := hend 1 u' (fun t => by
    rw [hw]
    change u.unit t + ((1 : I) : ℝ) • (u'.unit t - u.unit t) = u'.unit t
    rw [Icc.coe_one, one_smul, add_sub_cancel]) φ' h' (ev 1) (fun _ => rfl) (hevg 1)
  have H : Homotopy (Φ.compHom (ev 0) (hevg 0)) (Φ.compHom (ev 1) (hevg 1)) :=
    { path := Φ
      start := fun _ _ => rfl
      finish := fun _ _ => rfl }
  exact ((Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h0.nonempty_homotopy)).trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨H⟩)).trans _ _ _ (Relation.EqvGen.rel _ _ h1.nonempty_homotopy)

end Bost.Asymptotic
