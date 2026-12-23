module

public import Bost.Index.WindowLocal
public import Bost.Index.HorizontalCompletion

@[expose] public section

noncomputable section
open Set Function Filter
open scoped Classical

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.Index.Concat Bost.LocallyCompact

variable {X D : Type*} [NormedRing D] [NormedAlgebra ℝ D]

theorem horizontal_eq_at {a b : Gr D}
    (ha : ∀ᶠ U : Finset ℤ in atTop, Gr.interior U a = 0)
    (hb : ∀ᶠ U : Finset ℤ in atTop, Gr.interior U b = 0)
    (hA : ∀ I, (∃ i ∈ I, (0:ℤ) < i) → a I = 0)
    (hB : ∀ I, (∃ i ∈ I, (0:ℤ) < i) → b I = 0)
    (he : ∀ I, (∀ i ∈ I, i < (0:ℤ)) → a I = b I) :
    a = b := by
  let f : Form Unit D := fun _ _ => a
  let g : Form Unit D := fun _ _ => b
  have hv : OpenCuts (fun i : ℤ => (i:ℝ)) := ⟨fun i j h => by exact_mod_cast h,⟨-2,by norm_num⟩⟩
  have hl : FiniteJumps (fun _ : ℤ => ()) := Set.finite_empty.subset (fun i h => (h rfl).elim)
  exact horizontal_old_eq (f:=f) (g:=g) (fun _ _ _ _ => ha) (fun _ _ _ _ => hb)
    (fun _ _ => hA) (fun _ _ => hB) hl hv he

theorem WindowLocal.of_negativeEq {f r : Form X D} (hH : HorizontalOnOpenCuts f)
    (hf : WindowLocal r) (hDeg : ∀ b v I, (∃ i ∈ I, 0 < i) → f b v I = 0)
    (he : ∀ b v I, FiniteJumps b → OpenCuts v → (∀ i ∈ I, i < 0) → f b v I = r b v I) :
    WindowLocal f := by
  intro b b' v v' j hb hb' hv hv' hj h0 h0' hl ht
  apply horizontal_eq_at (hH b v hb hv) (hH b' v' hb' hv') (hDeg b v) (hDeg b' v')
  intro I hI
  rw [he b v I hb hv hI,he b' v' I hb' hv' hI,hf b b' v v' j hb hb' hv hv' hj h0 h0' hl ht]

theorem TranslatedOnOpenCuts.of_negativeEq {f r : Form X D} (hH : HorizontalOnOpenCuts f)
    (hf : TranslatedOnOpenCuts r) (hDeg : ∀ b v I, (∃ i ∈ I, 0 < i) → f b v I = 0)
    (he : ∀ b v I, FiniteJumps b → OpenCuts v → (∀ i ∈ I, i < 0) → f b v I = r b v I) :
    TranslatedOnOpenCuts f := by
  intro b v hb hv t
  have hv' := openCuts_translate hv t
  apply horizontal_eq_at (hH b _ hb hv') (hH b _ hb hv) (hDeg b _) (hDeg b _)
  intro I hI
  rw [he b _ I hb hv' hI,he b _ I hb hv hI,hf b v hb hv t]

theorem RecentOnOpenCuts.of_negativeEq {f r : Form X D} (hH : HorizontalOnOpenCuts f)
    (hf : RecentOnOpenCuts r) (hDeg : ∀ b v I, (∃ i ∈ I, 0 < i) → f b v I = 0)
    (he : ∀ b v I, FiniteJumps b → OpenCuts v → (∀ i ∈ I, i < 0) → f b v I = r b v I) :
    RecentOnOpenCuts f := by
  intro b v I hb hv i hi hOld
  by_cases hI : ∀ j ∈ I, j ≤ 0
  · by_cases h0 : (0:ℤ) ∈ I
    · let J := I.erase 0
      have hi₀ : i < 0 := hv.strict.lt_iff_lt.mp (show v i < v 0 by linarith)
      have hiJ : i ∈ J := Finset.mem_erase.mpr ⟨hi₀.ne,hi⟩
      obtain ⟨U,hU⟩ := eventually_atTop.mp (hH b v hb hv)
      let T := insert 0 U
      have hT : (0:ℤ) ∈ T := Finset.mem_insert_self _ _
      have hZ := congrArg (fun F : Gr D => F J) (hU T (Finset.subset_insert 0 U))
      simp only [Gr.interior_apply,Gr.sum_apply,Gr.zero_apply] at hZ
      rw [Finset.sum_eq_single_of_mem 0 hT] at hZ
      · rw [ins_apply,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase h0] at hZ
        have hh := congrArg (((-1:ℤ)^(I.filter (· < (0:ℤ))).card) • ·) hZ
        simpa only [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul,smul_zero] using hh
      · intro j hj hj₀
        have hz : f b v (insert j J) = 0 := by
          by_cases hPos : 0 < j
          · exact hDeg _ _ _ ⟨j,Finset.mem_insert_self _ _,hPos⟩
          · have hh : ∀ l ∈ insert j J, l < 0 := by
              intro l hl
              rcases Finset.mem_insert.mp hl with rfl|hl
              · exact lt_of_le_of_ne (le_of_not_gt hPos) hj₀
              · exact lt_of_le_of_ne (hI l (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
            rw [he _ _ _ hb hv hh]
            exact hf b v _ hb hv i (Finset.mem_insert_of_mem hiJ) hOld
        simp only [ins_apply,hz,smul_zero,ite_self]
    · have hh : ∀ j ∈ I, j < 0 := fun j hj => lt_of_le_of_ne (hI j hj) (fun e => h0 (e ▸ hj))
      rw [he _ _ _ hb hv hh]
      exact hf b v I hb hv i hi hOld
  · push Not at hI
    exact hDeg b v I hI

end Bost.Index.Setting
