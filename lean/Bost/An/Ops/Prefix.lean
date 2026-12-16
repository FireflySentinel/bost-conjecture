import Bost.An.Ops.Tree

/-! # Left exterior factors under an iterated integral -/
noncomputable section
namespace Bost.An.Ops
open Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem Transition.Iter.zsmul {H X : Type*} {T : Transition H X A} {n : ℕ} {x : X}
    {F : X → A} {a : A} (h : T.Iter n x F a) (r : ℤ) :
    T.Iter n x (fun y => r • F y) (r • a) := by
  simpa only [Int.cast_smul_eq_zsmul] using h.smul (r:ℝ)

theorem Within.bar {l : ℤ} {a : Gr ℝ} (ha : Within l a) : Within l (Gr.bar a) := by
  intro I h
  exact ha I (fun e => h (by rw [bar_apply,e,smul_zero]))

theorem Within.at_insert {l : ℤ} {a : Gr ℝ} (ha : Within l a) (b : Gr A)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ l) :
    (-1:ℤ)^I.card • (mapHom (algebraMap ℝ A) (Gr.bar a) * b) (insert (l+1) I) =
      ∑ J ∈ I.powerset, (-1:ℤ)^inv J (I \ J) • (a J •
        ((-1:ℤ)^(I \ J).card • b (insert (l+1) (I \ J)))) := by
  rw [Gr.mul_apply,Finset.smul_sum]
  have hs : I.powerset ⊆ (insert (l+1) I).powerset :=
    Finset.powerset_mono.mpr (Finset.subset_insert _ _)
  rw [← Finset.sum_subset hs (f := fun J => (-1:ℤ)^I.card •
    ((-1:ℤ)^inv J (insert (l+1) I \ J) •
      (mapHom (algebraMap ℝ A) (Gr.bar a) J * b (insert (l+1) I \ J)))) (by
    intro J hJ h
    have he : Gr.bar a J = 0 := by
      by_contra hn
      apply h
      refine Finset.mem_powerset.mpr fun i hi => ?_
      rcases Finset.mem_insert.mp (Finset.mem_powerset.mp hJ hi) with rfl|e
      · have := ha.bar _ hn _ hi
        omega
      exact e
    simp only [mapHom_apply,he,map_zero,zero_mul,smul_zero])]
  refine Finset.sum_congr rfl fun J hj => ?_
  have hJ := Finset.mem_powerset.mp hj
  have hnew : l+1 ∉ J := fun h => by have := hI _ (hJ h); omega
  have hd : Disjoint ({l+1} : Finset ℤ) (I \ J) := by
    simp only [Finset.disjoint_singleton_left]
    intro h
    have := hI _ (Finset.mem_sdiff.mp h).1
    omega
  have he : insert (l+1) I \ J = {l+1} ∪ (I \ J) := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
    by_cases h : i = l+1
    · simp [h,hnew]
    simp [h]
  have hf : J.filter (l+1 < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => by
    have := hI _ (hJ hi)
    omega
  rw [he,inv_union_right hd,inv_singleton_right,hf,Finset.card_empty,zero_add,
    Finset.singleton_union,mapHom_apply,bar_apply,map_zsmul,smul_mul_assoc,
    ← Algebra.smul_def,smul_comm (a J),smul_smul,smul_smul,smul_smul,← pow_add,← pow_add,
    ← pow_add]
  have hc := Finset.card_sdiff_add_card_eq_card hJ
  rw [show I.card + inv J (I \ J) + J.card = inv J (I \ J) + (I \ J).card +
    (J.card+J.card) by omega,pow_add,Even.neg_one_pow ⟨_,rfl⟩,mul_one]

namespace Node
variable {H : Type} [Group H] [CompleteSpace A] {C : Conn H} {p : H → A}

theorem iter_left (x : Node H) (z : Bool) (u : space C p)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) {a : Gr ℝ} (ha : Within x.l a) :
    (tree p).Iter 1 x (fun y => (-1:ℤ)^I.card •
      (mapHom (algebraMap ℝ A) (bar a) * factor C z x.l y u) (insert (x.l+1) I))
      ((mapHom (algebraMap ℝ A) a * x.read (op C p z u)) I) := by
  simp only [ha.at_insert _ _ hI]
  rw [Gr.mul_apply]
  simp only [mapHom_apply,← Algebra.smul_def]
  apply Transition.Iter.sum
  intro J _
  exact ((x.iter_step z u (I \ J) (fun i h => hI i (Finset.mem_sdiff.mp h).1)).smul
    (a J)).zsmul _

end Node
end Bost.An.Ops
