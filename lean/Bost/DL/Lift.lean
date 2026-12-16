import Bost.DL.Near
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

open scoped Matrix.Norms.Operator

/-- Idempotent pairs occurring over points with finite stabilizers. -/
abbrev FinPair (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  {p : Pair 𝕜 G ι // (supp p).Finite}

def frame (p : FinPair 𝕜 G ι) := span (supp p.1)

theorem mem_supp (p : Pair 𝕜 G ι) (a : Arrow G ι) :
    a ∈ supp p ↔ p.1 ∉ zeroAt a := by
  simp only [supp,zeroAt,Set.mem_ofPred_eq]
  tauto

def nearSet (p : FinPair 𝕜 G ι) : Set (Mats 𝕜 G ι) :=
  ({x | Small p.1.1.1 x} ×ˢ {y | Small p.1.1.2 y}) ∩
    {b | p.1.1.1 = p.1.1.2 → b.1 = b.2}

theorem nearSet_convex (p : FinPair 𝕜 G ι) : Convex ℝ (nearSet p) := by
  refine ((small_convex _).prod (small_convex _)).inter ?_
  intro x hx y hy r s _ _ _ h
  change r • x.1 + s • y.1 = r • x.2 + s • y.2
  rw [hx h,hy h]

structure Smoothing (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] where
  b : C(FinPair 𝕜 G ι,Mats 𝕜 G ι)
  w : C(FinPair 𝕜 G ι,Heights G ι)
  flag : ∀ p, Flag (w p)
  bounded : ∀ p a, 0 < w p a → a ∈ (frame p).arrows
  full : ∀ p a, b p ∉ zeroAt a → 1 ≤ w p a
  small : ∀ p, b p ∈ nearSet p

theorem smoothing : Nonempty (Smoothing 𝕜 G ι) := by
  have hc : Continuous fun p : FinPair 𝕜 G ι => p.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have he := select_with_clearance (zeroAt (𝕜 := 𝕜)) (margin frame) (nearSet (𝕜 := 𝕜) (ι := ι) (G := G))
    zeroAt_convex nearSet_convex (continuous_margin _) (by
      intro p
      refine ⟨p.1.1,?_,?_,?_⟩
      · have he : ∀ᶠ q : FinPair 𝕜 G ι in 𝓝 p, q.1.1.1 = q.1.1.2 → p.1.1.1 = p.1.1.2 := by
          by_cases h : p.1.1.1 = p.1.1.2
          · exact Filter.Eventually.of_forall fun _ _ => h
          filter_upwards [(isClosed_eq hc.fst hc.snd).isOpen_compl.mem_nhds h] with y hy
          exact fun hn => (hy hn).elim
        exact ((near_self hc.fst p).and (near_self hc.snd p)).and he
      · exact p.2.subset fun a ha => (mem_supp p.1 a).mpr ha
      · intro a ha
        apply margin_pos
        have ho := (zeroAt_closed a).isOpen_compl.preimage hc
        filter_upwards [ho.mem_nhds ha] with y hy
        exact fun _ hs => hs ((mem_supp y.1 a).mpr hy))
  obtain ⟨δ,b,hb⟩ := he
  refine ⟨⟨b,⟨_,continuous_scaled frame δ.continuous (fun z => (hb z).1)⟩,
    fun z => flag_scaled _ (hb z).1 (hb z).2.1 z,
    fun z a h => scaled_mem _ (hb z).1 h,?_,fun z => (hb z).2.2.1⟩⟩
  intro z a h
  exact le_min le_rfl ((le_div_iff₀ (hb z).1).mpr (by rw [one_mul]; exact (hb z).2.2.2 a h))

end Bost.DL
