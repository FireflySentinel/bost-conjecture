import Bost.An.Ops.Test
import Bost.An.Ops.Minors

/-! # Restricting to time zero and extending by the smooth cutoff -/
noncomputable section
namespace Bost.An.Kernel
open Gr
theorem terminal_diag (m : ℤ) {J : Finset ℤ} (hm : m ∉ J) : terminal m J J = 1 := by
  have aux (L : List ℤ) (hs : L.Pairwise (· < ·)) (hn : m ∉ L) :
      (((L.map fun j => dv j - dv m).prod : Gr ℝ) L.toFinset) = 1 := by
    induction L with
    | nil => simp [one_apply]
    | cons i L ih =>
      rw [List.pairwise_cons] at hs
      simp only [List.mem_cons,not_or] at hn
      have hi : i ∉ L.toFinset := by
        simp only [List.mem_toFinset]; exact fun h => lt_irrefl _ (hs.1 _ h)
      have he : ((insert i L.toFinset : Finset ℤ).filter (· < i)) = ∅ := by
        ext k
        simp only [Finset.mem_filter,Finset.mem_insert,List.mem_toFinset,
          Finset.notMem_empty,iff_false,not_and]
        rintro (rfl|hk)
        · simp
        exact (hs.1 k hk).not_gt
      rw [List.map_cons,List.prod_cons,List.toFinset_cons,sub_mul,Gr.sub_apply,
        dv_mul_apply,dv_mul_apply,ite_eq_left (Finset.mem_insert_self _ _),he,
        Finset.erase_insert hi,ih hs.2 hn.2]
      simp [hn.1,hn.2]
  simpa [terminal] using aux (J.sort (· ≤ ·)) (J.sortedLT_sort.pairwise) (by simpa using hm)
end Bost.An.Kernel

namespace Bost.An.Ops
open Kernel Gr
variable {H : Type} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

abbrev Column := {J : Finset ℤ // ∀ i ∈ J, i < 0}

def Row.atZero (j : Row H) (J : Column) : Row H where
  x := j.x
  c := j.c
  v i := j.v i - j.v 0
  I := J.val
  old i hi := (J.property i hi).le
  hv := by
    refine ⟨fun i hi => sub_lt_sub_right (j.hv.inc _ hi) _,?_⟩
    obtain ⟨k,hk,hv⟩ := j.hv.past
    exact ⟨k,hk,by linarith⟩

def Reset (r s : Row H → A) : Prop := ∀ j : Row H,
  HasSum (fun J : Column => (cut (j.v 0) * terminal 0 J.val j.I) • r (j.atZero J)) (s j)

def RestrictEq (r s : Row H → A) : Prop := ∀ j : Row H, j.v 0 = 0 → 0 ∉ j.I → r j = s j

namespace Reset
variable {r s t u : Row H → A}

theorem zero : Reset (0 : Row H → A) 0 := by intro j; simp

theorem sub (h : Reset r s) (h' : Reset t u) : Reset (r-t) (s-u) := by
  intro j
  simpa only [Pi.sub_apply,smul_sub] using (h j).sub (h' j)

theorem unique (h : Reset r s) (h' : Reset t u) (he : RestrictEq r t) : s = u := by
  funext j
  apply (h j).unique
  refine (h' j).congr_fun fun J => ?_
  rw [he (j.atZero J) (by simp [Row.atZero]) (fun hz => lt_irrefl _ (J.property _ hz))]

theorem restrict (h : Reset r s) : RestrictEq r s := by
  intro j hv hi
  let K : Column := ⟨j.I,fun i h => lt_of_le_of_ne (j.old i h) (fun e => hi (e ▸ h))⟩
  have he : j.atZero K = j := by simp [Row.atZero,hv,K]
  have hd : ∀ J : Column, J ≠ K → terminal 0 J.val j.I = 0 := by
    intro J hJ
    by_contra hn
    obtain ⟨hs,hc,_⟩ := terminal_minor 0 (fun h => lt_irrefl _ (J.property _ h)) hn
    apply hJ
    apply Subtype.ext
    symm
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro i h
    exact (Finset.mem_insert.mp (hs h)).resolve_left (fun e => hi (e ▸ h))
  symm
  rw [← (h j).tsum_eq,tsum_eq_single K (fun J hJ => by rw [hd J hJ,mul_zero,zero_smul]),
    he,hv,cut_one (by norm_num),show terminal 0 K.val j.I = 1 from terminal_diag 0 hi,
    one_mul,one_smul]
end Reset
end Bost.An.Ops
