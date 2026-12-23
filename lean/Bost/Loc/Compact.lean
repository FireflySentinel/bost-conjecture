module

public import Bost.Loc.Simplex
public import Bost.KLemmas

@[expose] public section

open scoped Topology unitInterval
noncomputable section

namespace Bost
namespace EFin
variable {G : Type*} [Group G]

omit [Group G] in
theorem exists_pos (x : EFin G) : ∃ g, 0 < x.1 g := by
  by_contra! h
  have he : x.1 = 0 := funext fun g => le_antisymm (h g) (x.nonneg g)
  have hs := x.sum_eq
  simp [he] at hs

omit [Group G] in
theorem threshold {K : Set (EFin G)} (hK : IsCompact K) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, ∃ g, a < x.1 g := by
  let U := fun a : Set.Ioi (0 : ℝ) => ⋃ g : G, {x : EFin G | a.1 < x.1 g}
  have ho : ∀ a, IsOpen (U a) := fun a => isOpen_iUnion fun g =>
    isOpen_lt continuous_const (continuous_apply' continuous_id g)
  have hc : K ⊆ ⋃ a, U a := by
    intro x _
    obtain ⟨g,hg⟩ := x.exists_pos
    exact Set.mem_iUnion.mpr ⟨⟨x.1 g / 2, by change 0 < x.1 g / 2; positivity⟩,
      Set.mem_iUnion.mpr ⟨g, by change x.1 g / 2 < x.1 g; linarith⟩⟩
  have hd : Directed (· ⊆ ·) U := by
    intro a b
    have hm : Antitone U := by
      intro i j hij x hx
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨g, lt_of_le_of_lt (show i.1 ≤ j.1 from hij) hg⟩
    exact ⟨min a b, hm (min_le_left _ _), hm (min_le_right _ _)⟩
  obtain ⟨a,ha⟩ := hK.elim_directed_cover U ho hc hd
  exact ⟨a.1, a.2, fun x hx => Set.mem_iUnion.mp (ha hx)⟩

omit [Group G] in
theorem uniform_tail {K : Set (EFin G)} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ s : Finset G, ∀ x ∈ K, ∀ g, a < x.1 g → g ∈ s := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun y : EFin G => {x | dist1 x y < a})
    (fun y => isOpen_lt (continuous_dist1 continuous_id continuous_const) continuous_const)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, by change dist1 x x < a; simpa⟩)
  refine ⟨t.biUnion (fun x => x.finite_supp.toFinset), ?_⟩
  intro x hx g hg
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine Finset.mem_biUnion.mpr ⟨y, hy, (Set.Finite.mem_toFinset _).mpr ?_⟩
  intro h
  have h' := (abs_le.mp (abs_sub_le_dist1 x y g)).2
  change dist1 x y < a at hd
  change y.1 g = 0 at h
  linarith

def cut (a : ℝ) (x : EFin G) (g : G) := max 0 (x.1 g - a)
def trim (a : ℝ) (x : EFin G) := ofFun (cut a x) x

theorem trim_smul (a : ℝ) (g : G) (x : EFin G) : trim a (g • x) = g • trim a x := by
  rw [trim, trim, smul_ofFun]; rfl

omit [Group G] in
theorem compact_trim {K : Set (EFin G)} (hK : IsCompact K) :
    ∃ a : ℝ, ∃ s : Finset G, (∀ x ∈ K, (trim a x).1.support ⊆ s) ∧
      ContinuousOn (trim a) K := by
  classical
  obtain ⟨a,ha,hpos⟩ := threshold hK
  obtain ⟨s,hs⟩ := uniform_tail hK ha
  have hsup (x : EFin G) (hx : x ∈ K) : (cut a x).support ⊆ s := by
    intro g hg
    exact hs x hx g (lt_of_not_ge fun h => hg (max_eq_left (sub_nonpos.mpr h)))
  have hp (x : EFin G) (hx : x ∈ K) : 0 < ∑ g ∈ s, cut a x g := by
    obtain ⟨g,hg⟩ := hpos x hx
    exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
      ⟨g,hs x hx g hg,lt_of_lt_of_le (sub_pos.mpr hg) (le_max_right _ _)⟩
  have he (x : EFin G) (hx : x ∈ K) (g : G) : (trim a x).1 g = cut a x g / ∑ i ∈ s, cut a x i := by
    have hf := finsum_eq_sum_of_support_subset _ (hsup x hx)
    rw [trim, ofFun_apply (F := cut a x) (fun _ => le_max_left _ _) (s.finite_toSet.subset (hsup x hx))
      (by rw [hf]; exact hp x hx), hf]
  refine ⟨a,s,?_,continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  · intro x hx g hg
    exact hsup x hx (show cut a x g ≠ 0 from fun h => hg (by rw [he x hx, h, zero_div]))
  · apply continuous_mk'
    intro g
    have hc (i : G) : Continuous fun x : K => cut a x.1 i :=
      continuous_const.max ((continuous_apply' continuous_subtype_val i).sub continuous_const)
    simp only [Set.domRestrict_apply, he _ (Subtype.property _)]
    exact (hc g).div (continuous_finsetSum _ fun i _ => hc i) fun x => (hp x.1 x.2).ne'

end EFin

namespace Fam
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type*} [Fintype ι]
  {V : Type*} [TopologicalSpace V]

omit [BottData 𝕜] in
theorem finite_labels (c : Fam 𝕜 G (EFin G) V ι)
    {K : Set (EFin G)} (hK : IsCompact K) (h : ∀ i z, c.lab i z ∈ K) :
    ∃ (d : Fam 𝕜 G (EFin G) V ι) (s : Finset G),
      d.p = c.p ∧ d.q = c.q ∧ d.cls = c.cls ∧ ∀ i z, (d.lab i z).1.support ⊆ s := by
  obtain ⟨a,s,hs,ha⟩ := EFin.compact_trim hK
  let L (i : ι) (z : V × I) := EFin.mix z.2 (c.lab i z.1) (EFin.trim a (c.lab i z.1))
  have hl (i : ι) : Continuous (L i) :=
    EFin.continuous_mix continuous_snd ((c.cont_lab i).comp continuous_fst)
      (ha.comp_continuous ((c.cont_lab i).comp continuous_fst) fun z => h i z.1)
  have hc (z : V × I) (A : Matrix ι ι (Ell1 G 𝕜)) (hA : Ctrl (fun i => c.lab i z.1) A) :
      Ctrl (fun i => L i z) A := by
    intro i j g hg
    simp only [L, hA i j g hg, EFin.smul_mix, EFin.trim_smul]
  let H : Fam 𝕜 G (EFin G) (V × I) ι :=
    { p := fun z => c.p z.1
      q := fun z => c.q z.1
      lab := L
      cont_p := c.cont_p.comp continuous_fst
      cont_q := c.cont_q.comp continuous_fst
      cont_lab := hl
      idem_p := fun z => c.idem_p z.1
      idem_q := fun z => c.idem_q z.1
      ctrl_p := fun z => hc z _ (c.ctrl_p z.1)
      ctrl_q := fun z => hc z _ (c.ctrl_q z.1)
      agree := by
        obtain ⟨D,hD,hD'⟩ := c.agree
        exact ⟨D ×ˢ Set.univ, hD.prod isCompact_univ, fun z hz =>
          hD' _ fun h' => hz ⟨h', Set.mem_univ _⟩⟩ }
  refine ⟨H.at' 1, s, rfl, rfl, ?_, ?_⟩
  · have h0 : H.at' 0 = c := by
      refine Fam.ext rfl rfl ?_
      funext i z
      exact EFin.mix_zero _ _
    rw [← cls_htpy H, h0]
  · intro i z
    change (EFin.mix 1 _ _).1.support ⊆ _
    rw [EFin.mix_one]
    exact hs _ (h i z)

end Fam
end Bost
