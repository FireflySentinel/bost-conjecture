module

public import Bost.LieQuotient.ProperSlice.AveragingEquivariance
public import Bost.LieQuotient.ProperSlice.OpenExtension
public import Bost.LieQuotient.Yamabe.Main
public import Bost.LieQuotient.Gleason.Weak
public import Bost.LieQuotient.Gleason.ChartOf
public import Bost.LocallyCompact.CompactQuotientPullback

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure

namespace Bost.LieQuotient

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [FirstCountableTopology X] [MulAction G X] [ProperSMul G X]

theorem nonempty_properSlice_of_almostConnected (hG : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G))
    (x : X) : Nonempty (ProperSliceAt (G:=G) x) := by
  obtain ⟨C,hCn,hCc,hNSS⟩ := exists_compact_normal_noSmallSubgroups G hG
  let : C.Normal := hCn
  let : IsClosed (C : Set G) := hCc.isClosed
  let Q := G ⧸ C
  let φ : G →* Q := QuotientGroup.mk' C
  have hφ : Continuous φ := QuotientGroup.continuous_mk
  let K : Subgroup Q := (MulAction.stabilizer G x).map φ
  have hK : IsCompact (K : Set Q) := (isCompact_proper_stabilizer (G:=G) x).image hφ
  obtain ⟨N₀⟩ := Gleason.exists_weakGleasonNorm Q hNSS
  obtain ⟨N⟩ := N₀.exists_gleasonNorm
  obtain ⟨d,⟨Φ⟩⟩ := Gleason.exists_chart N
  obtain ⟨P⟩ := Φ.nonempty_invariantProjection K hK
  obtain ⟨D⟩ := Φ.nonempty_expEstimates N
  obtain ⟨B⟩ := Gleason.Chart.nonempty_barycenterChart P D
  obtain ⟨S⟩ := B.nonempty_neighborhood hK
  have hkpre : (MulAction.stabilizer G x : Set G) ⊆ φ ⁻¹' S.U := fun g hg =>
    S.K_subset ⟨g,hg,rfl⟩
  obtain ⟨W₀,hW₀,hx₀,htrans⟩ := exists_open_transporter_set (φ ⁻¹' S.U)
    (S.open_U.preimage hφ) hkpre
  obtain ⟨c,hcx,hco,hcc,hc01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x:=x)) hW₀.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr hx₀))
  let W : Set X := {y | 0 < c y}
  have hW : IsOpen W := isOpen_lt continuous_const c.continuous
  have hx : x ∈ W := by
    change 0 < c x
    rw [hcx (mem_singleton x)]
    exact zero_lt_one
  have hWW : W ⊆ W₀ := by
    intro y hy
    by_contra h
    exact ne_of_gt hy (hco h)
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  let L : Gleason.Chart.BarycenterChart.LocalAveraging (G:=G) (X:=X) S φ μ :=
    ⟨W,c,hcc,(fun y => (hc01 y).1),(fun y => (hc01 y).2),(fun y hy => hy),
      fun g y hy hg => by
        have hgy : g⁻¹ • y ∈ W₀ := by
          by_contra h
          exact hg (hco h)
        have hyW₀ := hWW hy
        have he : g • (g⁻¹ • y)=y := smul_inv_smul g y
        exact htrans g (g⁻¹ • y) hgy (he.symm ▸ hyW₀)⟩
  let K' := K.comap φ
  have hK' : IsCompact (K' : Set G) :=
    Bost.Analytic.isCompact_preimage_compactCosetProjection C hCc hK
  let M := Bost.Analytic.comapCosetHomeomorph φ K hφ QuotientGroup.isOpenMap_coe
    (QuotientGroup.mk'_surjective C)
  let F : W → G ⧸ K' := M.symm ∘ L.coset hφ
  have hF : Continuous F := M.symm.continuous.comp (L.coset_continuous hφ)
  have hM (g : G) (q₀ : G ⧸ K') : M (g • q₀)=φ g • M q₀ := by
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q₀
    change (QuotientGroup.mk (φ (g*h)) : Q ⧸ K)=QuotientGroup.mk (φ g*φ h)
    rw [map_mul]
  apply ProperSliceAt.nonempty_of_local K' hK' W hW hx F hF
  intro g y hgy
  apply M.injective
  change M (M.symm (L.coset hφ ⟨g • (y:X),hgy⟩)) =
    M (g • M.symm (L.coset hφ y))
  rw [hM,M.apply_symm_apply,M.apply_symm_apply]
  exact L.coset_equivariant hφ g y hgy

theorem nonempty_properSlice (x : X) : Nonempty (ProperSliceAt (G:=G) x) := by
  obtain ⟨H,hH,hC⟩ := Bost.Analytic.exists_almostConnectedOpenSubgroup_overgroup
    (MulAction.stabilizer G x) (isCompact_proper_stabilizer (G:=G) x)
  have : LocallyCompactSpace H := H.isClosed.locallyCompactSpace
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have : ProperSMul H X := properSMul_of_isClosedEmbedding H.toSubgroup.subtype
    H.isClosed.isClosedEmbedding_subtypeVal (fun _ _ => rfl)
  obtain ⟨s⟩ := nonempty_properSlice_of_almostConnected (G:=H) hC x
  exact s.nonempty_extendOpen H hH

end Bost.LieQuotient
