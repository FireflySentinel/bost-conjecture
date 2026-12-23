module

public import Bost.LieQuotient.Yamabe.FiniteTrapping
public import Bost.LieQuotient.PeterWeyl.Main

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace Bost.LieQuotient

universe u

namespace SubgroupTrapping

variable {G : Type*} [Group G]

theorem smallSubgroupUnion_subset (V : Set G) : smallSubgroupUnion V ⊆ V := by
  intro x hx
  simp only [smallSubgroupUnion, mem_iUnion] at hx
  obtain ⟨S, hS, hx⟩ := hx
  exact hS hx

theorem smallSubgroupUnion_mono {V W : Set G} (h : V ⊆ W) :
    smallSubgroupUnion V ⊆ smallSubgroupUnion W := by
  intro x hx
  simp only [smallSubgroupUnion, mem_iUnion] at hx ⊢
  obtain ⟨S, hS, hx⟩ := hx
  exact ⟨S, hS.trans h, hx⟩

theorem one_mem_smallSubgroupUnion {V : Set G} (h : (1 : G) ∈ V) :
    (1 : G) ∈ smallSubgroupUnion V := by
  simp only [smallSubgroupUnion, mem_iUnion]
  exact ⟨⊥, by simpa using h, (⊥ : Subgroup G).one_mem⟩

theorem smallSubgroupUnion_inv (V : Set G) :
    (smallSubgroupUnion V)⁻¹ = smallSubgroupUnion V := by
  ext x
  simp only [Set.mem_inv, smallSubgroupUnion, mem_iUnion]
  constructor
  · rintro ⟨S, hS, hx⟩
    exact ⟨S, hS, by simpa using S.inv_mem hx⟩
  · rintro ⟨S, hS, hx⟩
    exact ⟨S, hS, S.inv_mem hx⟩

theorem exists_mem_pow_of_mem_closure {Q : Set G} (hQ : Q⁻¹ ⊆ Q) {x : G}
    (hx : x ∈ Subgroup.closure Q) : ∃ m : ℕ, x ∈ Q ^ m := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, by simpa using hx⟩
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [pow_add]; exact Set.mul_mem_mul ha hb⟩
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, Set.pow_subset_pow_left hQ ?_⟩
    rw [inv_pow, Set.mem_inv, inv_inv]
    exact ha

theorem exists_pow_boundary {Q W : Set G} (hW : (1 : G) ∈ W)
    (h : ∃ n : ℕ, ¬ Q ^ (n + 1) ⊆ W) :
    ∃ n : ℕ, Q ^ n ⊆ W ∧ ¬ Q ^ (n + 1) ⊆ W ∧ (Q ⊆ W → 1 ≤ n) ∧
      ∀ m : ℕ, ¬ Q ^ (m + 1) ⊆ W → n ≤ m := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun hQW => ?_, fun m hm => Nat.find_min' h hm⟩
  · cases hk : Nat.find h with
    | zero => rw [pow_zero, Set.one_subset]; exact hW
    | succ k => exact not_not.mp (Nat.find_min h (show k < Nat.find h by omega))
  · by_contra h0
    have h0' : Nat.find h = 0 := by omega
    rw [Nat.find_eq_zero] at h0'
    exact h0' (by simpa using hQW)

theorem exists_isOpen_zpow_mem {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (N : Subgroup H) [N.Normal] (hN : NoSmallSubgroups (H ⧸ N)) :
    ∃ O : Set H, IsOpen O ∧ (N : Set H) ⊆ O ∧ ∀ g : H, (∀ j : ℤ, g ^ j ∈ O) → g ∈ N := by
  obtain ⟨O, hO, hS⟩ := hN
  refine ⟨(QuotientGroup.mk : H → H ⧸ N) ⁻¹' interior O,
    isOpen_interior.preimage QuotientGroup.continuous_mk, ?_, ?_⟩
  · intro x hx
    simp only [mem_preimage, (QuotientGroup.eq_one_iff x).mpr hx]
    exact mem_interior_iff_mem_nhds.mpr hO
  · intro g hg
    rw [← QuotientGroup.eq_one_iff]
    refine Subgroup.zpowers_eq_bot.mp (hS _ ?_)
    intro y hy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← QuotientGroup.mk_zpow]
    exact interior_subset (hg j)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_open_sq_subset {K A : Set G} (hK : IsCompact K) (hA : IsOpen A)
    (hKA : K * K ⊆ A) : ∃ B : Set G, IsOpen B ∧ K ⊆ B ∧ B * B ⊆ A := by
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK
    (hA.preimage continuous_mul) (fun p hp => hKA (Set.mul_mem_mul hp.1 hp.2))
  refine ⟨u ∩ v, hu.inter hv, subset_inter hKu hKv, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact huv (show (x, y) ∈ u ×ˢ v from ⟨hx.1, hy.2⟩)

theorem exists_open_nhds_compact_pow_four [LocallyCompactSpace G] [T2Space G]
    {K O : Set G} (hK : IsCompact K) (hKK : K * K ⊆ K) (hKi : K⁻¹ ⊆ K) (hK1 : (1 : G) ∈ K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ P : Set G, IsOpen P ∧ (1 : G) ∈ P ∧ P⁻¹ = P ∧ IsCompact (closure P) ∧ K ⊆ P ∧
      closure (P ^ 4) ⊆ O := by
  obtain ⟨O4, hO4, hKO4, hO4O, hO4c⟩ :=
    exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨B1, hB1, hKB1, hB1B1⟩ := exists_open_sq_subset hK hO4 (hKK.trans hKO4)
  obtain ⟨B2, hB2, hKB2, hB2B2⟩ := exists_open_sq_subset hK hB1 (hKK.trans hKB1)
  have hKB2i : K ⊆ B2⁻¹ := fun x hx => hKB2 (hKi (by simpa using hx))
  have h2 : (B2 ∩ B2⁻¹) * (B2 ∩ B2⁻¹) ⊆ B1 :=
    (Set.mul_subset_mul inter_subset_left inter_subset_left).trans hB2B2
  have hP4 : (B2 ∩ B2⁻¹) ^ 4 ⊆ O4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq]
    exact (Set.mul_subset_mul h2 h2).trans hB1B1
  have hP1 : (1 : G) ∈ B2 ∩ B2⁻¹ := ⟨hKB2 hK1, hKB2i hK1⟩
  refine ⟨B2 ∩ B2⁻¹, hB2.inter hB2.inv, hP1, ?_, ?_, subset_inter hKB2 hKB2i, ?_⟩
  · rw [Set.inter_inv, inv_inv, inter_comm]
  · exact hO4c.of_isClosed_subset isClosed_closure
      (closure_mono ((Set.subset_pow hP1 (by norm_num)).trans hP4))
  · exact (closure_mono hP4).trans hO4O

end SubgroupTrapping

theorem subgroup_trapping {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), (Subgroup.closure (smallSubgroupUnion V) : Set G) ⊆ U := by
  obtain ⟨U0, hU0o, hU01, hU0s, hU0c, -, hU0U⟩ :=
    SubgroupTrapping.exists_open_nhds_compact_pow_four (G := G) isCompact_singleton (by simp)
      (by simp) (Set.mem_singleton _) isOpen_interior
      (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU))
  have hU0sub : U0 ⊆ U := ((Set.subset_pow hU01 (by norm_num)).trans subset_closure).trans
    (hU0U.trans interior_subset)
  by_contra hcon
  have hex : ∀ V ∈ 𝓝 (1 : G), ∃ n : ℕ, ¬ smallSubgroupUnion V ^ (n + 1) ⊆ U0 := by
    intro V hV
    by_contra h
    push Not at h
    refine hcon ⟨V, hV, fun x hx => hU0sub ?_⟩
    obtain ⟨m, hm⟩ := SubgroupTrapping.exists_mem_pow_of_mem_closure
      (SubgroupTrapping.smallSubgroupUnion_inv V).subset hx
    cases m with
    | zero =>
      rw [pow_zero, Set.mem_one] at hm
      rw [hm]
      exact hU01
    | succ m => exact h m hm
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hsmall : ∀ s ∈ 𝓝 (1 : G), ∀ᶠ i in (𝒰 : Filter ℕ), V i ⊆ s :=
    fun s hs => h𝒰 (tendsto_smallSets_iff.mp hV.tendsto_smallSets s hs)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Set G, Q = fun i => smallSubgroupUnion (V i) := ⟨_, rfl⟩
  have hQV : ∀ i, Q i ⊆ V i := fun i => by
    rw [hQ]; exact SubgroupTrapping.smallSubgroupUnion_subset _
  have hQ1 : ∀ i, (1 : G) ∈ Q i := fun i => by
    rw [hQ]; exact SubgroupTrapping.one_mem_smallSubgroupUnion (mem_of_mem_nhds (hV.mem i))
  have hQinv : ∀ i, (Q i)⁻¹ = Q i := fun i => by
    rw [hQ]; exact SubgroupTrapping.smallSubgroupUnion_inv _
  have hQmono : ∀ i {W : Set G}, V i ⊆ W → Q i ⊆ smallSubgroupUnion W := fun i _ h => by
    rw [hQ]; exact SubgroupTrapping.smallSubgroupUnion_mono h
  have hexU : ∀ i, ∃ n : ℕ, ¬ Q i ^ (n + 1) ⊆ U0 := fun i => by
    rw [hQ]; exact hex _ (hV.mem i)
  choose n hQn hQn1 hn1 _ using fun i => SubgroupTrapping.exists_pow_boundary hU01 (hexU i)
  have hn1' : ∀ᶠ i in (𝒰 : Filter ℕ), 1 ≤ n i := by
    filter_upwards [hsmall U0 (hU0o.mem_nhds hU01)] with i hi
    exact hn1 i ((hQV i).trans hi)
  have hFT : ∀ m : ℕ, ∀ᶠ i in (𝒰 : Filter ℕ), Q i ^ (m * n i) ⊆ U0 ^ 4 := by
    intro m
    obtain ⟨W, hW, hWt⟩ := finite_trapping hU0o hU01 hU0s hU0c m
    filter_upwards [hsmall W hW, hn1'] with i hi hi1
    exact hWt (Q i) (hQmono i hi) (hQinv i) (hQ1 i) (n i) hi1 (hQn i)
  obtain ⟨E, hE⟩ : ∃ E : Set G,
      E = {x | ∀ W ∈ 𝓝 x, ∀ᶠ i in (𝒰 : Filter ℕ), (W ∩ Q i ^ n i).Nonempty} := ⟨_, rfl⟩
  have hEpow : ∀ m : ℕ, ∀ x ∈ E ^ m, ∀ W ∈ 𝓝 x,
      ∀ᶠ i in (𝒰 : Filter ℕ), (W ∩ Q i ^ (m * n i)).Nonempty := by
    intro m
    induction m with
    | zero =>
      intro x hx W hW
      rw [pow_zero, Set.mem_one] at hx
      subst hx
      exact Eventually.of_forall fun i => ⟨1, mem_of_mem_nhds hW, by simp⟩
    | succ m ih =>
      intro x hx W hW
      rw [pow_succ] at hx
      obtain ⟨y, hy, e, he, rfl⟩ := hx
      obtain ⟨t1, ht1, t2, ht2, ht⟩ :=
        mem_nhds_prod_iff.mp
          ((continuous_mul.continuousAt (x := (y, e))).preimage_mem_nhds hW)
      rw [hE] at he
      filter_upwards [ih y hy t1 ht1, he t2 ht2] with i h1 h2
      obtain ⟨b, hb1, hb2⟩ := h1
      obtain ⟨c, hc1, hc2⟩ := h2
      refine ⟨b * c, ht (mk_mem_prod hb1 hc1), ?_⟩
      rw [add_mul, one_mul, pow_add]
      exact Set.mul_mem_mul hb2 hc2
  have hEm : ∀ m : ℕ, E ^ m ⊆ closure (U0 ^ 4) := by
    intro m x hx
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨i, ⟨z, hzW, hz⟩, hi⟩ := ((hEpow m x hx W hW).and (hFT m)).exists
    exact ⟨z, hzW, hi hz⟩
  have hEinv : E⁻¹ ⊆ E := by
    intro x hx
    simp only [Set.mem_inv, hE, Set.mem_ofPred_eq] at hx ⊢
    intro W hW
    filter_upwards [hx W⁻¹ (by rw [nhds_inv]; exact Filter.inv_mem_inv hW)] with i hi
    obtain ⟨z, hzW, hz⟩ := hi
    refine ⟨z⁻¹, hzW, ?_⟩
    rw [← Set.mem_inv, ← inv_pow, hQinv i]
    exact hz
  have hC4 : IsCompact (closure (U0 ^ 4)) :=
    (trapIsCompact_pow hU0c 4).of_isClosed_subset isClosed_closure
      (closure_minimal (Set.pow_subset_pow_left subset_closure)
        (trapIsCompact_pow hU0c 4).isClosed)
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, H = (Subgroup.closure E).topologicalClosure := ⟨_, rfl⟩
  have hHsub : (H : Set G) ⊆ closure (U0 ^ 4) := by
    rw [hH, Subgroup.topologicalClosure_coe]
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    obtain ⟨m, hm⟩ := SubgroupTrapping.exists_mem_pow_of_mem_closure hEinv hx
    exact hEm m hm
  have hHc : IsCompact (H : Set G) :=
    hC4.of_isClosed_subset (hH ▸ Subgroup.isClosed_topologicalClosure _) hHsub
  have hEH : E ⊆ H := fun x hx => by
    rw [hH]; exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  obtain ⟨N, hNn, hNc, hNU, hNSS⟩ := compact_exists_normal_noSmallSubgroups H
    (Subtype.val ⁻¹' U0) ((hU0o.preimage continuous_subtype_val).mem_nhds hU01)
  obtain ⟨O, hOo, hNO, hO⟩ := SubgroupTrapping.exists_isOpen_zpow_mem N hNSS
  obtain ⟨O', hO'o, hO'⟩ := isOpen_induced_iff.mp hOo
  have hNGc : IsCompact (Subtype.val '' (N : Set H)) :=
    hNc.isCompact.image continuous_subtype_val
  have hNGmul : Subtype.val '' (N : Set H) * Subtype.val '' (N : Set H) ⊆
      Subtype.val '' (N : Set H) := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, N.mul_mem ha hb, rfl⟩
  have hNGinv : (Subtype.val '' (N : Set H))⁻¹ ⊆ Subtype.val '' (N : Set H) := by
    rintro x ⟨a, ha, hax⟩
    exact ⟨a⁻¹, N.inv_mem ha, by simp [hax]⟩
  have hNGO : Subtype.val '' (N : Set H) ⊆ U0 ∩ O' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨hNU ha, ?_⟩
    have h : a ∈ Subtype.val ⁻¹' O' := hO' ▸ hNO ha
    exact h
  obtain ⟨P, hPo, hP1, hPs, hPc, hNP, hP4⟩ :=
    SubgroupTrapping.exists_open_nhds_compact_pow_four hNGc hNGmul hNGinv ⟨1, N.one_mem, rfl⟩
      (hU0o.inter hO'o) hNGO
  have hPcl : P ⊆ closure (P ^ 4) := (Set.subset_pow hP1 (by norm_num)).trans subset_closure
  have hPU0 : P ⊆ U0 := hPcl.trans (hP4.trans inter_subset_left)
  have hkey : ∀ g ∈ (H : Set G), g ∉ P → ∃ j : ℕ, g ^ (j + 1) ∉ closure (P ^ 4) := by
    intro g hg hgP
    by_contra hall
    push Not at hall
    have hsymm : ∀ y ∈ closure (P ^ 4), y⁻¹ ∈ closure (P ^ 4) := by
      intro y hy
      rw [← Set.mem_inv, inv_closure, ← inv_pow, hPs]
      exact hy
    have hz : ∀ j : ℤ, g ^ j ∈ closure (P ^ 4) := by
      intro j
      rcases j with (_ | j) | j
      · simpa using hPcl hP1
      · have h := hall j
        rw [← zpow_natCast g (j + 1)] at h
        exact h
      · rw [zpow_negSucc]
        exact hsymm _ (hall j)
    have hgN : (⟨g, hg⟩ : H) ∈ N := hO ⟨g, hg⟩ fun j => by
      rw [← hO']
      show ((⟨g, hg⟩ ^ j : H) : G) ∈ O'
      rw [SubgroupClass.coe_zpow]
      exact (hP4 (hz j)).2
    exact hgP (hNP ⟨⟨g, hg⟩, hgN, rfl⟩)
  obtain ⟨t, ht⟩ := (hHc.diff hPo).elim_finite_subcover
    (fun j : ℕ => (fun g : G => g ^ (j + 1)) ⁻¹' (closure (P ^ 4))ᶜ)
    (fun j => isClosed_closure.isOpen_compl.preimage (continuous_pow (j + 1)))
    (fun g hg => mem_iUnion.mpr (hkey g hg.1 hg.2))
  obtain ⟨VP, hVP, hVPt⟩ := finite_trapping hPo hP1 hPs hPc (2 * (t.sup id + 1))
  have hexP : ∀ i, ∃ m : ℕ, ¬ Q i ^ (m + 1) ⊆ P :=
    fun i => ⟨n i, fun h => hQn1 i (h.trans hPU0)⟩
  choose f hQf hQf1 hf1 hfmin using fun i => SubgroupTrapping.exists_pow_boundary hP1 (hexP i)
  have hfn : ∀ i, f i ≤ n i := fun i => hfmin i (n i) (fun h => hQn1 i (h.trans hPU0))
  choose g hgQ hgP using fun i => Set.not_subset.mp (hQf1 i)
  have had : ∀ i, ∃ a ∈ Q i ^ n i, ∃ q ∈ Q i, a * q = g i := by
    intro i
    have h : g i ∈ Q i ^ n i * Q i := by
      rw [← pow_succ]
      exact Set.pow_subset_pow_right (hQ1 i) (Nat.succ_le_succ (hfn i)) (hgQ i)
    exact h
  choose a ha q hq hagq using had
  obtain ⟨x, -, hxa⟩ := hU0c.ultrafilter_le_nhds (𝒰.map a)
    (le_principal_iff.mpr (Ultrafilter.mem_map.mpr
      (Filter.univ_mem' fun i => subset_closure (hQn i (ha i)))))
  have hta : Tendsto a 𝒰 (𝓝 x) := hxa
  have htq : Tendsto q 𝒰 (𝓝 1) := by
    rw [tendsto_def]
    intro s hs
    filter_upwards [hsmall s hs] with i hi
    exact hi (hQV i (hq i))
  have htg : Tendsto g 𝒰 (𝓝 x) := by
    have h := hta.mul htq
    rw [mul_one] at h
    exact h.congr hagq
  have hxE : x ∈ E := by
    rw [hE]
    intro s hs
    filter_upwards [hta.eventually_mem hs] with i hi
    exact ⟨a i, hi, ha i⟩
  have hxP : x ∉ P := by
    intro hxP
    obtain ⟨i, hi⟩ := (htg.eventually_mem (hPo.mem_nhds hxP)).exists
    exact hgP i hi
  obtain ⟨j, hjt, hxj⟩ := mem_iUnion₂.mp (ht ⟨hEH hxE, hxP⟩)
  have hxj' : x ^ (j + 1) ∉ closure (P ^ 4) := hxj
  refine hxj' (mem_closure_of_tendsto (htg.pow (j + 1)) ?_)
  filter_upwards [hsmall VP hVP, hsmall P (hPo.mem_nhds hP1)] with i hiW hiP
  have hf1' : 1 ≤ f i := hf1 i ((hQV i).trans hiP)
  have hjK : j + 1 ≤ t.sup id + 1 := Nat.succ_le_succ (Finset.le_sup (f := id) hjt)
  have hle : (f i + 1) * (j + 1) ≤ 2 * (t.sup id + 1) * f i := by
    calc (f i + 1) * (j + 1) ≤ (f i + 1) * (t.sup id + 1) := Nat.mul_le_mul_left _ hjK
      _ ≤ (2 * f i) * (t.sup id + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (t.sup id + 1) * f i := by ring
  have hmem : g i ^ (j + 1) ∈ Q i ^ ((f i + 1) * (j + 1)) := by
    rw [pow_mul]
    exact Set.pow_mem_pow (hgQ i)
  exact hVPt (Q i) (hQmono i hiW) (hQinv i) (hQ1 i) (f i) hf1' (hQf i)
    (Set.pow_subset_pow_right (hQ1 i) hle hmem)

end Bost.LieQuotient
