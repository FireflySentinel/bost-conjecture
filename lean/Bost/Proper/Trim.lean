module

public import Bost.Proper.Weak
public import Bost.Loc.Label

@[expose] public section

noncomputable section
open scoped unitInterval Topology Classical
open Topology Filter
namespace Bost.Proper
variable {G : Type*} [Group G]
open EFin

omit [Group G] in
theorem has_peak (x : EFin G) : ∃ i, 0 < x.val i ∧ ∀ j, x.val j ≤ x.val i := by
  obtain ⟨g,hg⟩ := x.exists_pos
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image x.finite_supp.toFinset x.val
    ⟨g,(Set.Finite.mem_toFinset _).mpr hg.ne'⟩
  have hp := hg.trans_le (hi g ((Set.Finite.mem_toFinset _).mpr hg.ne'))
  refine ⟨i,hp,fun j => ?_⟩
  by_cases hj : x.val j = 0
  · exact hj.le.trans hp.le
  exact hi j ((Set.Finite.mem_toFinset _).mpr hj)

def peak (x : EFin G) := x.val (has_peak x).choose

omit [Group G] in
theorem peak_pos (x : EFin G) : 0 < peak x := (has_peak x).choose_spec.1

omit [Group G] in
theorem le_peak (x : EFin G) (j : G) : x.val j ≤ peak x := (has_peak x).choose_spec.2 j

theorem peak_smul (g : G) (x : EFin G) : peak (g • x) = peak x := by
  apply le_antisymm
  · exact le_peak x _
  · have h := le_peak (g • x) (g * (has_peak x).choose)
    rwa [EFin.smul_apply,inv_mul_cancel_left] at h

omit [Group G] in
theorem cont_peak : Continuous (peak (G:=G)) := by
  apply continuous_of_dist1_le continuous_id peak 1
  intro x y
  rw [one_mul,abs_le]
  have he (x y : EFin G) : peak x - peak y ≤ dist1 x y :=
    (sub_le_sub_left (le_peak y (has_peak x).choose) _).trans
      (abs_le.mp (abs_sub_le_dist1 x y _)).2
  exact ⟨by linarith [he y x,dist1_comm x y],he x y⟩

def narrow (x : EFin G) : Simplex G := ⟨trim (peak x / 2) x⟩

theorem narrow_smul (g : G) (x : EFin G) : narrow (g • x) = g • narrow x := by
  apply val_injective
  simp only [narrow,peak_smul,trim_smul,val_smul]

def core (x : EFin G) (g : G) := cut (peak x / 2) x g

omit [Group G] in
theorem cont_core (g : G) : Continuous fun x : EFin G => core x g :=
  continuous_const.max ((continuous_apply' continuous_id g).sub (cont_peak.div_const _))

omit [Group G] in
theorem core_pos {x : EFin G} {i : G} : 0 < core x i ↔ peak x / 2 < x.val i := by
  simp [core,cut,sub_pos]

omit [Group G] in
theorem core_subset (x : EFin G) : (core x).support ⊆ x.val.support := by
  intro g hg
  have hp := (core_pos.mp (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hg)))
  exact (lt_trans (half_pos (peak_pos x)) hp).ne'

omit [Group G] in
theorem core_total (x : EFin G) : 0 < ∑ᶠ g, core x g := by
  have hf := x.finite_supp.subset (core_subset x)
  have hg : 0 < core x (has_peak x).choose := core_pos.mpr (half_lt_self (peak_pos x))
  rw [finsum_eq_sum_of_support_subset _ (s:=hf.toFinset) (fun _ h => (Set.Finite.mem_toFinset _).mpr h)]
  exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
    ⟨_,(Set.Finite.mem_toFinset _).mpr hg.ne',hg⟩

theorem narrow_apply (x : EFin G) (g : G) :
    (narrow x).val.val g = core x g / ∑ᶠ i, core x i :=
  ofFun_apply (F:=core x) (fun _ => le_max_left _ _) (x.finite_supp.subset (core_subset x))
    (core_total x) x g

theorem narrow_subset (x : EFin G) : (narrow x).val.val.support ⊆ (core x).support := by
  intro g hg h
  exact hg (by rw [narrow_apply,show core x g = 0 from h,zero_div])

def window (x : EFin G) := {y | dist1 y x < peak y / 2}

omit [Group G] in
theorem near (x : EFin G) : window x ∈ 𝓝 x := by
  apply (isOpen_lt (continuous_dist1 continuous_id continuous_const) (cont_peak.div_const _)).mem_nhds
  simpa using half_pos (peak_pos x)

omit [Group G] in
theorem window_support (x : EFin G) (y : window x) :
    (core y.val).support ⊆ (x.finite_supp.toFinset : Set G) := by
  intro g hg
  apply (Set.Finite.mem_toFinset _).mpr
  intro he
  have h := (abs_le.mp (abs_sub_le_dist1 y.val x g)).2
  rw [show x.val g = 0 from he,sub_zero] at h
  exact hg (max_eq_left (sub_nonpos.mpr (h.trans (le_of_lt y.property))))

theorem cont_narrow_on (x : EFin G) : ContinuousOn narrow (window x) := by
  have e (y : window x) :
      ∑ᶠ i, core y.val i = ∑ i ∈ x.finite_supp.toFinset, core y.val i :=
    finsum_eq_sum_of_support_subset _ (window_support x y)
  rw [continuousOn_iff_continuous_domRestrict]
  apply through_face (f:=fun y : window x => (narrow y.val).val) _ x.finite_supp.toFinset
    (fun y => (narrow_subset y.val).trans (window_support x y))
  apply continuous_mk'
  intro g
  simp only [narrow_apply,e]
  exact ((cont_core g).comp continuous_subtype_val).div
    (continuous_finsetSum _ fun i _ => (cont_core i).comp continuous_subtype_val)
    (fun y => by rw [← e]; exact (core_total _).ne')

theorem cont_narrow : Continuous (narrow (G:=G)) :=
  continuous_iff_continuousAt.mpr fun x => (cont_narrow_on x).continuousAt (near x)

end Bost.Proper
