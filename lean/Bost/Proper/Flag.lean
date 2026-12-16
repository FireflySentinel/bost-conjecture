import Bost.Proper.Unique

/-! # Standard simplices in the nerve of the poset of finite nonempty subsets -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

/-- A finite chain of nonempty finite subsets of `G`, a simplex of the nerve. -/
structure Flag (G : Type*) where
  sets : Finset (Finset G)
  inhabited : ∀ F ∈ sets, F.Nonempty
  chain : ∀ A ∈ sets, ∀ B ∈ sets, A ⊆ B ∨ B ⊆ A

namespace Flag

@[ext] theorem ext {S T : Flag G} (h : S.sets = T.sets) : S = T := by cases S; cases T; congr

/-- The standard simplex whose vertices are the members of the chain. -/
abbrev Points (S : Flag G) := {x : ↥S.sets → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

instance compactPoints (S : Flag G) : CompactSpace S.Points := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed {x : ↥S.sets → ℝ | ∀ i, 0 ≤ x i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have he : IsClosed {x : ↥S.sets → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  apply (isCompact_Icc (a:=(0 : ↥S.sets → ℝ)) (b:=1)).of_isClosed_subset (hc.inter he)
  intro x hx
  refine ⟨hx.1,fun i => ?_⟩
  exact (Finset.single_le_sum (f:=x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2

variable (S : Flag G) (z : S.Points)

def coef (F : Finset G) : ℝ := if h : F ∈ S.sets then z.val ⟨F,h⟩ / F.card else 0

theorem card_pos (F : Finset G) (hF : F ∈ S.sets) : 0 < (F.card : ℝ) :=
  Nat.cast_pos.mpr (S.inhabited _ hF).card_pos

theorem coef_nn (F : Finset G) : 0 ≤ S.coef z F := by
  unfold coef
  split
  · exact div_nonneg (z.property.1 _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem coef_eq (F : ↥S.sets) : (F.val.card : ℝ) * S.coef z F.val = z.val F := by
  rw [coef,dite_eq_left F.property,mul_div_cancel₀ _ (S.card_pos _ F.property).ne']

def layers : Layers G where
  sets := S.sets.filter fun F => 0 < S.coef z F
  weight := S.coef z
  pos _ ha := (Finset.mem_filter.mp ha).2
  zero := by
    intro F h
    by_cases hf : F ∈ S.sets
    · exact le_antisymm (not_lt.mp (fun he => h (Finset.mem_filter.mpr ⟨hf,he⟩))) (S.coef_nn z F)
    exact dite_eq_right hf
  inhabited _ h := S.inhabited _ (Finset.mem_filter.mp h).1
  chain _ h _ k := S.chain _ (Finset.mem_filter.mp h).1 _ (Finset.mem_filter.mp k).1

theorem active : (S.layers z).sets ⊆ S.sets := Finset.filter_subset _ _

theorem profile (g : G) :
    (S.layers z).profile g = ∑ F ∈ S.sets, if g ∈ F then S.coef z F else 0 := by
  apply Finset.sum_subset (S.active z)
  intro F _ h
  simp [(S.layers z).zero F h]

def vertices := S.sets.biUnion id

theorem le_vertices {F : Finset G} (hF : F ∈ S.sets) : F ⊆ S.vertices :=
  fun _ h => Finset.mem_biUnion.mpr ⟨F,hF,h⟩

theorem support : (S.layers z).profile.support ⊆ (S.vertices : Set G) :=
  (S.layers z).supp_le (fun _ h => S.le_vertices (S.active z h))

theorem mass :
    ∑ᶠ g, (S.layers z).profile g = 1 := by
  rw [finsum_eq_sum_of_support_subset _ (S.support z)]
  simp only [S.profile]
  rw [Finset.sum_comm,Finset.sum_subtype S.sets (p:=fun i => i ∈ S.sets) (fun _ => Iff.rfl)]
  refine Eq.trans (Finset.sum_congr rfl ?_) z.property.2
  intro F _
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (S.le_vertices F.property),Finset.sum_const,nsmul_eq_mul,S.coef_eq]

variable [Group G]

def point (z : S.Points) : Simplex G :=
  ⟨⟨(S.layers z).profile,(S.layers z).nonneg,S.vertices.finite_toSet.subset (S.support z),S.mass z⟩⟩

theorem point_injective : Function.Injective S.point := by
  intro p q h
  have he : S.layers p = S.layers q :=
    Layers.profile_injective (congrArg (fun y : Simplex G => y.val.val) h)
  apply Subtype.ext
  funext F
  rw [← S.coef_eq p F,← S.coef_eq q F]
  exact congrArg (fun u : Layers G => (F.val.card:ℝ)*u.weight F.val) he

omit [Group G] in
theorem cont_coef (F : Finset G) : Continuous fun z => S.coef z F := by
  by_cases h : F ∈ S.sets
  · simp only [coef,dite_eq_left h]
    exact ((continuous_apply _).comp continuous_subtype_val).div_const _
  simp only [coef,dite_eq_right h]
  exact continuous_const

theorem cont_point : Continuous S.point := by
  refine through_face (f:=fun z => (S.point z).val) ?_ S.vertices S.support
  apply EFin.continuous_mk'
  intro g
  change Continuous fun z => (S.layers z).profile g
  simp only [S.profile]
  apply continuous_finsetSum
  intro A _
  by_cases h : g ∈ A
  · simp only [ite_eq_left h]; exact S.cont_coef _
  simp only [ite_eq_right h]; exact continuous_const

end Flag
end Bost.Proper
