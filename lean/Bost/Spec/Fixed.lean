module

public import Bost.Spec.Canonical

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

open scoped Matrix.Norms.Operator

def pointedNear (p₀ p : FinPair 𝕜 G ι) : Set (Mats 𝕜 G ι) :=
  nearSet p ∩ {b | p = p₀ → b = p₀.1.1}

theorem pointedNear_convex (p₀ p : FinPair 𝕜 G ι) : Convex ℝ (pointedNear p₀ p) := by
  refine (nearSet_convex p).inter ?_
  intro x hx y hy r s _ _ hrs h
  rw [hx h,hy h,← add_smul,hrs,one_smul]
theorem smoothing_at (p₀ : FinPair 𝕜 G ι) : ∃ S : Smoothing 𝕜 G ι, S.b p₀ = p₀.1.1 := by
  have hc : Continuous fun p : FinPair 𝕜 G ι => p.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have he := select_with_clearance (zeroAt (𝕜 := 𝕜)) (margin frame) (pointedNear p₀)
    zeroAt_convex (pointedNear_convex p₀) (continuous_margin _) (by
      intro p
      refine ⟨p.1.1,?_,?_,?_⟩
      · have he : ∀ᶠ q : FinPair 𝕜 G ι in 𝓝 p, q.1.1.1 = q.1.1.2 → p.1.1.1 = p.1.1.2 := by
          by_cases h : p.1.1.1 = p.1.1.2
          · exact Filter.Eventually.of_forall fun _ _ => h
          filter_upwards [(isClosed_eq hc.fst hc.snd).isOpen_compl.mem_nhds h] with y hy
          exact fun hn => (hy hn).elim
        have hf : ∀ᶠ q : FinPair 𝕜 G ι in 𝓝 p, q = p₀ → p.1.1 = p₀.1.1 := by
          by_cases h : p = p₀
          · exact Filter.Eventually.of_forall fun _ _ => by rw [h]
          filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show p ∉ ({p₀} : Set _) from h)]
            with q hq
          exact fun e => (hq e).elim
        exact (((near_self hc.fst p).and (near_self hc.snd p)).and he).and hf
      · exact p.2.subset fun a ha => (mem_supp p.1 a).mpr ha
      · intro a ha
        apply margin_pos
        have ho := (zeroAt_closed a).isOpen_compl.preimage hc
        filter_upwards [ho.mem_nhds ha] with y hy
        exact fun _ hs => hs ((mem_supp y.1 a).mpr hy))
  obtain ⟨δ,b,hb⟩ := he
  refine ⟨⟨b,⟨_,continuous_scaled frame δ.continuous (fun z => (hb z).1)⟩,
    fun z => flag_scaled _ (hb z).1 (hb z).2.1 z,
    fun z a h => scaled_mem _ (hb z).1 h,?_,fun z => (hb z).2.2.1.1⟩,(hb p₀).2.2.1.2 rfl⟩
  intro z a h
  exact le_min le_rfl ((le_div_iff₀ (hb z).1).mpr (by rw [one_mul]; exact (hb z).2.2.2 a h))

end Bost.DL
