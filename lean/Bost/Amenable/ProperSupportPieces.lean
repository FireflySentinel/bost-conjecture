module

public import Bost.Amenable.ProperSupportFibers

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty ENNReal Classical

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement Bost.LocallyCompact

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

variable {ι : Type} (U : ι → SubMulAction G P.space)

def unionSupport : SubMulAction G X where
  carrier := ⋃ i, (U i : Set X)
  smul_mem' g _ hx := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(U i).smul_mem' g hi⟩

theorem unionSupport_open (hU : ∀ i, IsOpen (U i : Set X)) :
    IsOpen (P.unionSupport U : Set X) := isOpen_iUnion hU

theorem le_unionSupport (i : ι) : U i ≤ P.unionSupport U :=
  fun _ hx => mem_iUnion.mpr ⟨i,hx⟩

def pieceFiber (i : ι) (a : A) : P.FiberProduct := by
  classical
  exact ⟨fun x => if x∈U i then P.pointQuot x a else 0,memℓp_infty ⟨‖a‖,by
    rintro _ ⟨x,rfl⟩
    dsimp only
    split
    · exact (P.pointIdeal x).fiberHom_norm_le a
    · rw [norm_zero]
      exact norm_nonneg _⟩⟩

theorem pieceFiber_apply (i : ι) (a : A) (x : X) :
    P.pieceFiber U i a x = if x∈U i then P.pointQuot x a else 0 := by
  classical
  rfl

variable (hd : PairwiseDisjoint (univ : Set ι) (fun i => (U i : Set P.space)))
    (hU : ∀ i, IsOpen (U i : Set P.space))

include hd hU in
theorem pieceFiber_mem_range (i : ι) (a : A) (ha : a ∈ P.supportIdeal (P.unionSupport U)) :
    P.pieceFiber U i a ∈ range P.fiberProductHom := by
  classical
  apply P.fiberProductHom_closedRange.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K := {x : X | ε/4≤‖P.pointQuot x a‖}
  have hK : IsCompact K := P.pointQuot_superlevel_compact a (by positivity)
  have hKU : K ⊆ P.unionSupport U := by
    intro x hx
    by_contra hn
    have he := P.pointQuot_eq_zero_of_supportIdeal _ ha x hn
    change ε/4≤‖P.pointQuot x a‖ at hx
    rw [he,norm_zero] at hx
    linarith
  let V := ⋃ j : {j // j≠i}, (U j.val : Set X)
  have he : K ∩ (U i : Set X) = K ∩ Vᶜ := by
    ext x
    constructor
    · rintro ⟨hxK,hxi⟩
      exact ⟨hxK,fun hxV => by
        obtain ⟨j,hxj⟩ := mem_iUnion.mp hxV
        exact disjoint_left.mp (hd (mem_univ j.val) (mem_univ i) j.prop) hxj hxi⟩
    · rintro ⟨hxK,hxV⟩
      obtain ⟨j,hxj⟩ := mem_iUnion.mp (hKU hxK)
      by_cases hj : j=i
      · exact ⟨hxK,hj ▸ hxj⟩
      · exact (hxV (mem_iUnion.mpr ⟨⟨j,hj⟩,hxj⟩)).elim
  have hKi : IsCompact (K ∩ (U i : Set X)) := by
    rw [he]
    exact hK.inter_right (isOpen_iUnion (fun j : {j // j≠i} => hU j.val)).isClosed_compl
  obtain ⟨f,hf,_,hfs,hfn⟩ := P.cutoff (U i) hKi (hU i) inter_subset_right
  refine ⟨P.fiberProductHom (P.centerHom f*a),⟨_,rfl⟩,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  change ‖P.pieceFiber U i a x-P.pointQuot x (P.centerHom f*a)‖≤ε/2
  rw [P.pieceFiber_apply,P.pointQuot_center_mul]
  by_cases hi : x∈U i
  · rw [ite_eq_left hi]
    by_cases hk : x∈K
    · rw [hf x ⟨hk,hi⟩,one_smul,sub_self,norm_zero]
      exact (half_pos hε).le
    · have hsmall : ‖P.pointQuot x a‖<ε/4 := lt_of_not_ge hk
      calc
        _ ≤ ‖P.pointQuot x a‖+‖f x • P.pointQuot x a‖ := norm_sub_le _ _
        _ ≤ ‖P.pointQuot x a‖+‖P.pointQuot x a‖ := by
          rw [norm_smul]
          exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hfn x))
        _ ≤ ε/2 := by linarith
  · rw [ite_eq_right hi,image_eq_zero_of_notMem_tsupport (fun hz=>hi (hfs hz)),zero_smul,sub_self,norm_zero]
    exact (half_pos hε).le

def piece (i : ι) (a : A) (ha : a ∈ P.supportIdeal (P.unionSupport U)) : A :=
  Classical.choose (P.pieceFiber_mem_range U hd hU i a ha)

theorem piece_apply (i : ι) (a : A) (ha : a ∈ P.supportIdeal (P.unionSupport U)) (x : X) :
    P.pointQuot x (P.piece U hd hU i a ha) = if x∈U i then P.pointQuot x a else 0 := by
  classical
  have e := congrArg (fun z : P.FiberProduct => z x)
    (Classical.choose_spec (P.pieceFiber_mem_range U hd hU i a ha))
  exact e.trans (P.pieceFiber_apply U i a x)

theorem piece_mem (i : ι) (a : A) (ha : a ∈ P.supportIdeal (P.unionSupport U)) :
    P.piece U hd hU i a ha ∈ P.supportIdeal (U i) := by
  apply P.supportIdeal_of_pointQuot_eq_zero (U i) (hU i)
  intro x hx
  rw [P.piece_apply,ite_eq_right hx]

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
