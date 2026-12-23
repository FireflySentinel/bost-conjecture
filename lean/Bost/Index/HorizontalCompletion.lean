module

public import Bost.Index.ResidualHorizontal
public import Bost.Index.SeriesEvaluation

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact

variable {X D : Type*} [NormedRing D] [NormedAlgebra ℝ D]

theorem horizontal_old_eq {f g : Form X D} (hF : HorizontalOnOpenCuts f) (hG : HorizontalOnOpenCuts g)
    (hf : ∀ b v I, (∃ i ∈ I, (0:ℤ) < i) → f b v I = 0)
    (hg : ∀ b v I, (∃ i ∈ I, (0:ℤ) < i) → g b v I = 0)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v)
    (he : ∀ I, (∀ i ∈ I, i < (0:ℤ)) → f b v I = g b v I) :
    f b v = g b v := by
  ext I
  by_cases hI : ∀ i ∈ I, i ≤ (0:ℤ)
  · by_cases h0 : (0:ℤ) ∈ I
    · let J := I.erase 0
      have hJ : ∀ i ∈ J, i < (0:ℤ) := fun i hi => lt_of_le_of_ne (hI i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
      obtain ⟨U,hU⟩ := eventually_atTop.mp ((hF b v hb hv).and (hG b v hb hv))
      let T := insert 0 U
      have h := hU T (Finset.subset_insert 0 U)
      have hh : (∑ i ∈ T, Gr.ins i (f b v) J) = ∑ i ∈ T, Gr.ins i (g b v) J := by
        have h₁ := congrArg (fun F : Gr D => F J) h.1
        have h₂ := congrArg (fun F : Gr D => F J) h.2
        simp only [Gr.interior_apply,Gr.sum_apply] at h₁ h₂
        exact h₁.trans h₂.symm
      have hT : (0:ℤ) ∈ T := Finset.mem_insert_self _ _
      rw [← Finset.add_sum_erase _ _ hT,← Finset.add_sum_erase _ _ hT] at hh
      have hh' : (∑ i ∈ T.erase 0, Gr.ins i (f b v) J) = ∑ i ∈ T.erase 0, Gr.ins i (g b v) J := by
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases hp : 0 < i
        · simp only [Gr.ins_apply,hf b v (insert i J) ⟨i,Finset.mem_insert_self _ _,hp⟩,
            hg b v (insert i J) ⟨i,Finset.mem_insert_self _ _,hp⟩,smul_zero,ite_self]
        · have H : i < 0 := lt_of_le_of_ne (not_lt.mp hp) (Finset.ne_of_mem_erase hi)
          have hEq := he (insert i J) fun j hj => by rcases Finset.mem_insert.mp hj with rfl | hj; exact H; exact hJ j hj
          simp only [Gr.ins_apply,hEq]
      rw [hh'] at hh
      have hEq := add_right_cancel hh
      have h0' : (0:ℤ) ∉ J := Finset.notMem_erase _ _
      simp only [Gr.ins_apply,ite_eq_right h0',J,Finset.insert_erase h0] at hEq
      have hsign := congrArg (fun x : D => (-1:ℤ)^((I.filter (· < (0:ℤ))).card) • x) hEq
      simpa only [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul] using hsign
    · exact he I (fun i hi => lt_of_le_of_ne (hI i hi) (fun h => h0 (h ▸ hi)))
  · push Not at hI
    exact (hf b v I hI).trans (hg b v I hI).symm

theorem horizontal_add {f g : Form X D} (hF : HorizontalOnOpenCuts f) (hG : HorizontalOnOpenCuts g) :
    HorizontalOnOpenCuts (f+g) := by
  intro b v hb hv
  filter_upwards [hF b v hb hv,hG b v hb hv] with U h₁ h₂
  rw [Pi.add_apply,Pi.add_apply,map_add,h₁,h₂,add_zero]

theorem horizontal_sum {ι : Type*} (J : Finset ι) {f : ι → Form X D}
    (h : ∀ i ∈ J, HorizontalOnOpenCuts (f i)) :
    HorizontalOnOpenCuts (∑ i ∈ J, f i) := by
  induction J using Finset.induction_on with
  | empty => exact fun _ _ _ _ => Eventually.of_forall (fun U => map_zero _)
  | insert i J hi ih =>
    rw [Finset.sum_insert hi]
    exact horizontal_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Bost.Index.Setting
