module

public import Bost.LieQuotient.ProperSlice.WeightedBarycenter

@[expose] public noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Bost.LieQuotient.Gleason.Chart.BarycenterChart

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] {d : ℕ}
    {Φ : Chart Q d} {K : Subgroup Q} {hK : IsClosed (K : Set Q)}
    {P : InvariantProjection Φ K hK} (B : BarycenterChart P)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential
local notation "q" => (QuotientGroup.mk : Q → Q ⧸ K)
local notation "qe" => (q ∘ e)

structure Neighborhood where
  ε : ℝ
  ε_small : ε ≤ B.r / 2
  M : ℝ
  M_nonneg : 0 ≤ M
  bound_Ad : ∀ k : K, ‖Φ.Ad (k : Q)‖ ≤ M
  Ad_small : M * (9 / 2 * ε) ≤ B.C.radius
  U : Set Q
  open_U : IsOpen U
  K_subset : (K : Set Q) ⊆ U
  small : ∀ g ∈ U, ∃ b ∈ transversal P ε, q g = qe b
  moved : ∀ g ∈ U, ∀ a : E, ‖a‖ ≤ 2 * ε → ∃ a' ∈ transversal P B.r, q (g * e a) = qe a'

theorem nonempty_neighborhood (hcompact : IsCompact (K : Set Q)) : Nonempty (B.Neighborhood) := by
  obtain ⟨M₀, hM₀⟩ := hcompact.exists_bound_of_continuousOn Φ.continuous_Ad.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have had (k : K) : ‖Φ.Ad (k : Q)‖ ≤ M := (hM₀ k k.property).trans (le_max_left _ _)
  let D := (B.C.restrictRadius B.r B.r_pos B.r_le).domain
  have hD : q 1 ∈ interior D := mem_interior_iff_mem_nhds.mpr (B.smallDomain B.r B.r_pos B.r_le)
  let T : Set (Q × E) := (fun z : Q × E => q (z.1 * e z.2)) ⁻¹' interior D
  have hT : IsOpen T := isOpen_interior.preimage
    (QuotientGroup.continuous_mk.comp (continuous_fst.mul (Φ.continuous_exponential.comp continuous_snd)))
  have hsub : (K : Set Q) ×ˢ ({0} : Set E) ⊆ T := by
    rintro ⟨k,a⟩ ⟨hk,ha⟩
    have ha' : a = 0 := ha
    change q (k * e a) ∈ interior D
    rw [ha', Φ.exponential_zero, mul_one]
    have hek : q k = q 1 := QuotientGroup.eq.mpr (by simpa using K.inv_mem hk)
    rwa [hek]
  obtain ⟨U,V,hU,hV,hKU,hV₀,hUV⟩ := generalized_tube_lemma hcompact isCompact_singleton hT hsub
  have hVmem : V ∈ 𝓝 (0:E) := hV.mem_nhds (hV₀ (mem_singleton 0))
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp hVmem
  let ε := min (B.r / 2) (min (δ / 4) (B.C.radius / (10 * (M + 1))))
  have hε : 0 < ε := lt_min (half_pos B.r_pos)
    (lt_min (by linarith) (div_pos B.C.radius_pos (by positivity)))
  have hεr : ε ≤ B.r / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : ε ≤ B.C.radius / (10 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hAdε : M * (9 / 2 * ε) ≤ B.C.radius := by
    have h := (le_div_iff₀ (show 0 < 10 * (M + 1) by positivity)).mp hεM
    nlinarith [mul_nonneg hM hε.le]
  have hεC : ε ≤ B.C.radius := by linarith [B.r_le,B.r_pos]
  let S := (B.C.restrictRadius ε hε hεC).domain
  have hSmem : q 1 ∈ interior S := mem_interior_iff_mem_nhds.mpr (B.smallDomain ε hε hεC)
  let U' := U ∩ q ⁻¹' interior S
  have hU' : IsOpen U' := hU.inter (isOpen_interior.preimage QuotientGroup.continuous_mk)
  have hKU' : (K : Set Q) ⊆ U' := by
    intro k hk
    refine ⟨hKU hk,?_⟩
    change q k ∈ interior S
    have he : q k = q 1 := QuotientGroup.eq.mpr (by simpa using K.inv_mem hk)
    rw [he]
    exact hSmem
  refine ⟨⟨ε,hεr,M,hM,had,hAdε,U',hU',hKU',?_,?_⟩⟩
  · intro g hg
    have hm : q g ∈ S := interior_subset hg.2
    obtain ⟨b,hb,he⟩ := hm
    exact ⟨b,hb,he.symm⟩
  · intro g hg a ha
    have hva : a ∈ V := hδV (by rw [Metric.mem_ball,dist_zero_right]; linarith)
    have hTa : (g,a) ∈ T := hUV ⟨hg.1,hva⟩
    have hD' : q (g * e a) ∈ D := interior_subset hTa
    obtain ⟨a',ha',he⟩ := hD'
    exact ⟨a',ha',he.symm⟩

namespace Neighborhood

variable {B} (S : B.Neighborhood)

theorem rel_norm_Ad (k : K) {a b : E} (ha : a ∈ transversal P B.r)
    (han : ‖a‖ ≤ 2 * S.ε) (hb : b ∈ transversal P S.ε) :
    ‖Φ.Ad (k : Q) (B.rel a (qe b))‖ ≤ B.C.radius := by
  have hbr : b ∈ transversal P B.r := ⟨hb.1,by linarith [hb.2,S.ε_small,B.r_pos]⟩
  have hn := B.rel_norm ha hbr
  have hrel : ‖B.rel a (qe b)‖ ≤ 9 / 2 * S.ε := by linarith [hb.2]
  calc
    _ ≤ ‖Φ.Ad (k : Q)‖ * ‖B.rel a (qe b)‖ := (Φ.Ad (k : Q)).le_opNorm _
    _ ≤ S.M * (9 / 2 * S.ε) := mul_le_mul (S.bound_Ad k) hrel (norm_nonneg _) S.M_nonneg
    _ ≤ B.C.radius := S.Ad_small

theorem rel_translate {g : Q} {a a' b : E}
    (ha : a ∈ transversal P B.r) (han : ‖a‖ ≤ 2 * S.ε)
    (hb : b ∈ transversal P S.ε)
    (k : K) (hk : e (-a') * g * e a = (k : Q)) :
    B.rel a' (g • qe b) = Φ.Ad (k : Q) (B.rel a (qe b)) := by
  have hbr : b ∈ transversal P B.r := ⟨hb.1,by linarith [hb.2,S.ε_small,B.r_pos]⟩
  have hmem : e (-a) • qe b ∈ B.C.domain := B.relative_mem a b ha.2 hbr.2
  have he : e (-a') * g = (k : Q) * e (-a) := by
    exact (eq_mul_inv_of_mul_eq hk).trans (congrArg ((k : Q) * ·) (Φ.exponential_neg a).symm)
  unfold BarycenterChart.rel
  rw [smul_smul,he,mul_smul]
  exact B.C.coordinate_Ad k hmem (S.rel_norm_Ad k ha han hb)

end Neighborhood
end Bost.LieQuotient.Gleason.Chart.BarycenterChart
