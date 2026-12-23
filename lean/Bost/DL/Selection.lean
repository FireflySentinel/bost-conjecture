module

public import Bost.DL.Margin

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable {V : Type*} [MetricSpace V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type*} (S : A → Set E) (m : V → A → ℝ) (K : V → Set E)

open Filter

def feasible (z : V) : Set ℝ :=
  {r | 0 < r ∧ r ≤ 1 ∧ ∃ d : ℝ, r < d ∧ ∃ x, ∀ᶠ y in 𝓝 z,
    x ∈ K y ∧ ∀ a, x ∉ S a → d ≤ m y a}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem feasible_convex (z : V) : Convex ℝ (feasible S m K z) := by
  apply convex_iff_ordConnected.mpr
  constructor
  rintro s hs t ⟨_,ht,d,hd,x,hx⟩ r ⟨hsr,hrt⟩
  exact ⟨lt_of_lt_of_le hs.1 hsr, hrt.trans ht, d, lt_of_le_of_lt hrt hd, x, hx⟩

theorem select_with_clearance (hS : ∀ a, Convex ℝ (S a)) (hK : ∀ z, Convex ℝ (K z))
    (hm : ∀ a, Continuous fun z => m z a)
    (h : ∀ z, ∃ x, (∀ᶠ y in 𝓝 z, x ∈ K y) ∧ {a | x ∉ S a}.Finite ∧
      ∀ a, x ∉ S a → 0 < m z a) :
    ∃ (δ : C(V,ℝ)) (b : C(V,E)), ∀ z, 0 < δ z ∧ δ z ≤ 1 ∧ b z ∈ K z ∧
      ∀ a, b z ∉ S a → δ z ≤ m z a := by
  have hf : ∀ z, ∃ r, ∀ᶠ y in 𝓝 z, r ∈ feasible S m K y := by
    intro z
    obtain ⟨x,hx,hs,hp⟩ := h z
    have he : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ a, x ∉ S a → d < m z a :=
      (hs.eventually_all).mpr fun a ha => gt_mem_nhds (hp a ha)
    obtain ⟨d,⟨h1,h2⟩,h3⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).and
      ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds) |>.exists
    have h4 : ∀ᶠ y in 𝓝 z, ∀ a, x ∉ S a → d ≤ m y a :=
      hs.eventually_all.mpr fun a ha =>
        ((hm a).continuousAt.eventually (lt_mem_nhds (h1 a ha))).mono fun _ h => le_of_lt h
    refine ⟨d / 2,?_⟩
    filter_upwards [(hx.and h4).eventually_nhds] with y hy
    exact ⟨half_pos h2,((half_lt_self h2).trans h3).le,d,half_lt_self h2,x,hy⟩
  obtain ⟨δ,hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (feasible_convex S m K) hf
  let U := fun z => K z ∩ ⋂ a, ⋂ (_ : m z a < δ z), S a
  have hU : ∀ z, Convex ℝ (U z) := fun z =>
    (hK z).inter (convex_iInter fun a => convex_iInter fun _ => hS a)
  have hl : ∀ z, ∃ x, ∀ᶠ y in 𝓝 z, x ∈ U y := by
    intro z
    obtain ⟨_,_,d,hd,x,hx⟩ := hδ z
    refine ⟨x,?_⟩
    filter_upwards [hx,δ.continuous.continuousAt.eventually (gt_mem_nhds hd)] with y hy hd'
    refine ⟨hy.1,Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun ha => ?_⟩
    by_contra hn
    exact (lt_trans ha hd').not_ge (hy.2 a hn)
  obtain ⟨b,hb⟩ := exists_continuous_forall_mem_convex_of_local_const hU hl
  exact ⟨δ,b,fun z => ⟨(hδ z).1,(hδ z).2.1,(hb z).1,fun a ha => le_of_not_gt fun h' =>
    ha (Set.mem_iInter.mp (Set.mem_iInter.mp (hb z).2 a) h')⟩⟩

end Bost.DL
