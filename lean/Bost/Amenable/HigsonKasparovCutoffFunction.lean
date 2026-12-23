module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure

namespace Bost.Amenable.HigsonKasparov.ProperExtension

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [ProperSMul G X]

omit [IsTopologicalGroup G] [T2Space X] [LocallyCompactSpace X] [ContinuousSMul G X] in
theorem isCompact_transporter {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) :
    IsCompact {g : G | ∃ x ∈ K, g • x ∈ L} := by
  have h := ((ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isCompact_preimage
    (hL.prod hK)).image continuous_fst
  have he : Prod.fst '' ((fun gx : G × X => (gx.1 • gx.2, gx.2)) ⁻¹' L ×ˢ K) =
      {g : G | ∃ x ∈ K, g • x ∈ L} := by
    ext g
    constructor
    · rintro ⟨⟨a, x⟩, hax, rfl⟩
      exact ⟨x, hax.2, hax.1⟩
    · rintro ⟨x, hx, hgx⟩
      exact ⟨(g, x), ⟨hgx, hx⟩, rfl⟩
  rwa [he] at h

omit [T2Space X] [LocallyCompactSpace X] [ContinuousSMul G X] in
theorem isCompact_inverse_transporter {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) :
    IsCompact {g : G | ∃ x ∈ K, g⁻¹ • x ∈ L} := by
  have h := (isCompact_transporter (G := G) hK hL).image continuous_inv
  have he : Inv.inv '' {g : G | ∃ x ∈ K, g • x ∈ L} = {g : G | ∃ x ∈ K, g⁻¹ • x ∈ L} := by
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [mem_ofPred_eq, inv_inv] using ha
    · intro hg
      exact ⟨g⁻¹, hg, inv_inv g⟩
  rwa [he] at h

omit [IsTopologicalGroup G] in
theorem exists_properWeight [SecondCountableTopology X] :
    ∃ h : C(X, ℝ), (∀ x, 0 ≤ h x) ∧ (∀ x, ∃ g : G, 0 < h (g • x)) ∧
      ∀ K : Set X, IsCompact K → ∃ L : Set X, IsCompact L ∧
        ∀ (g : G), ∀ x ∈ K, h (g • x) ≠ 0 → g • x ∈ L := by
  classical
  let Q := Quotient (MulAction.orbitRel G X)
  let π : X → Q := Quotient.mk _
  have hπ : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have : LocallyCompactSpace Q := hπ.locallyCompactSpace
  have : SecondCountableTopology Q := ContinuousConstSMul.secondCountableTopology
  have hπg (g : G) (x : X) : π (g • x) = π x := Quotient.sound ⟨g, rfl⟩
  have hsec (q : Q) : ∃ V : Set X, IsCompact V ∧ q ∈ π '' interior V := by
    obtain ⟨x, rfl⟩ := hπ.surjective q
    obtain ⟨V, hV, hxV⟩ := exists_compact_mem_nhds x
    exact ⟨V, hV, x, mem_interior_iff_mem_nhds.mpr hxV, rfl⟩
  choose V hV hqV using hsec
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun q => π '' interior (V q)) (fun q => hπ.isOpenMap _ isOpen_interior)
    (fun q _ => mem_iUnion.mpr ⟨q, hqV q⟩)
  have hbump (q : Q) : ∃ f : C(X, ℝ), EqOn f 1 (V q) ∧ HasCompactSupport f ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨f, h1, _, hc, h01⟩ := exists_continuous_one_zero_of_isCompact (hV q) isClosed_empty
      (disjoint_empty _)
    exact ⟨f, h1, hc, h01⟩
  choose f hf1 hfc hf01 using hbump
  let term (q : Q) (x : X) : ℝ := ρ q (π x) * f q x
  have hfin : LocallyFinite fun q => Function.support (term q) := by
    refine (ρ.locallyFinite.preimage_continuous hπ.continuous).subset fun q x hx => ?_
    exact left_ne_zero_of_mul hx
  have hcont : Continuous fun x => ∑ᶠ q, term q x :=
    continuous_finsum (fun q => ((ρ q).continuous.comp hπ.continuous).mul (f q).continuous) hfin
  have hfs (x : X) : (Function.support fun q => term q x).Finite := hfin.point_finite x
  have h0 (q : Q) (x : X) : 0 ≤ term q x := mul_nonneg (ρ.nonneg q _) (hf01 q x).1
  refine ⟨⟨fun x => ∑ᶠ q, term q x, hcont⟩, fun x => finsum_nonneg fun q => h0 q x,
    fun x => ?_, fun K hK => ?_⟩
  · obtain ⟨q, hq⟩ := ρ.exists_pos (mem_univ (π x))
    have hqs : π x ∈ π '' interior (V q) := hρ q (subset_tsupport _ hq.ne')
    obtain ⟨y, hy, hyx⟩ := hqs
    obtain ⟨g, hg⟩ := Quotient.exact hyx
    have hg' : g • x = y := hg
    refine ⟨g, ?_⟩
    change 0 < ∑ᶠ q, term q (g • x)
    refine lt_of_lt_of_le ?_ (single_le_finsum q (hfs _) fun r => h0 r _)
    change 0 < ρ q (π (g • x)) * f q (g • x)
    rw [hπg, hg', hf1 q (interior_subset hy), Pi.one_apply, mul_one]
    exact hq
  · have hfinK : {q : Q | (Function.support (ρ q) ∩ π '' K).Nonempty}.Finite :=
      ρ.locallyFinite.finite_nonempty_inter_compact (hK.image hπ.continuous)
    refine ⟨⋃ q ∈ hfinK.toFinset, tsupport (f q),
      hfinK.toFinset.isCompact_biUnion fun q _ => hfc q, fun g x hx hg => ?_⟩
    obtain ⟨q, hq⟩ := not_forall.mp (mt finsum_eq_zero_of_forall_eq_zero hg)
    have h1 : ρ q (π x) ≠ 0 := by
      rw [← hπg g x]
      exact left_ne_zero_of_mul hq
    refine mem_iUnion₂.mpr ⟨q, hfinK.mem_toFinset.mpr ⟨π x, h1, x, hx, rfl⟩, ?_⟩
    exact subset_tsupport _ (right_ne_zero_of_mul hq)

variable [MeasurableSpace G] [BorelSpace G]

theorem exists_properCutoff [SecondCountableTopology X] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] :
    ∃ c : C(X, ℝ), (∀ x, 0 ≤ c x) ∧ (∀ K : Set X, IsCompact K → ∃ L : Set X, IsCompact L ∧
      ∀ (g : G), ∀ x ∈ K, c (g • x) ≠ 0 → g • x ∈ L) ∧ ∀ x, ∫ g, c (g⁻¹ • x) ∂μ = 1 := by
  obtain ⟨h, h0, hpos, hsupp⟩ := exists_properWeight (G := G) (X := X)
  have hc (x : X) : Continuous fun g : G => h (g⁻¹ • x) :=
    h.continuous.comp (continuous_inv.smul continuous_const)
  have hzero {K L : Set X} (hL : ∀ (g : G), ∀ x ∈ K, h (g • x) ≠ 0 → g • x ∈ L) {x : X}
      (hx : x ∈ K) {g : G} (hg : g ∉ {g : G | ∃ x ∈ K, g⁻¹ • x ∈ L}) : h (g⁻¹ • x) = 0 := by
    by_contra hne
    exact hg ⟨x, hx, hL g⁻¹ x hx hne⟩
  have hcs (x : X) : HasCompactSupport fun g : G => h (g⁻¹ • x) := by
    obtain ⟨L, hL, h'⟩ := hsupp {x} isCompact_singleton
    exact HasCompactSupport.intro (isCompact_inverse_transporter isCompact_singleton hL)
      fun g hg => hzero h' (mem_singleton x) hg
  let H (x : X) : ℝ := ∫ g, h (g⁻¹ • x) ∂μ
  have hHpos (x : X) : 0 < H x := by
    obtain ⟨g, hg⟩ := hpos x
    refine (hc x).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := g⁻¹) (hcs x)
      (fun a => h0 _) ?_
    rw [inv_inv]
    exact hg.ne'
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    obtain ⟨V, hV, hxV⟩ := exists_compact_mem_nhds x₀
    obtain ⟨L, hL, h'⟩ := hsupp V hV
    have hS := isCompact_inverse_transporter (G := G) hV hL
    have he : Continuous fun x => ∫ g in {g : G | ∃ x ∈ V, g⁻¹ • x ∈ L}, h (g⁻¹ • x) ∂μ :=
      continuous_parametric_integral_of_continuous
        (f := fun (x : X) (g : G) => h (g⁻¹ • x))
        (h.continuous.comp ((continuous_inv.comp continuous_snd).smul continuous_fst)) hS
    refine he.continuousAt.congr ?_
    filter_upwards [hxV] with x hx
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => hzero h' hx hg
  have hHi (k : G) (x : X) : H (k • x) = H x := by
    change ∫ g, h (g⁻¹ • k • x) ∂μ = ∫ g, h (g⁻¹ • x) ∂μ
    rw [← integral_mul_left_eq_self (fun g => h (g⁻¹ • k • x)) k]
    congr 1
    funext g
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨⟨fun x => h x / H x, h.continuous.div hHc fun x => (hHpos x).ne'⟩,
    fun x => div_nonneg (h0 x) (hHpos x).le, fun K hK => ?_, fun x => ?_⟩
  · obtain ⟨L, hL, h'⟩ := hsupp K hK
    exact ⟨L, hL, fun g x hx hg => h' g x hx (div_ne_zero_iff.mp hg).1⟩
  · change ∫ g, h (g⁻¹ • x) / H (g⁻¹ • x) ∂μ = 1
    simp only [hHi]
    rw [integral_div]
    exact div_self (hHpos x).ne'

end Bost.Amenable.HigsonKasparov.ProperExtension
