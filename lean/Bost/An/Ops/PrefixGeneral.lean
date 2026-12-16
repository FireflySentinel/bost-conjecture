import Bost.An.Ops.Reconstruct

/-! # Prefix factors for a word of arbitrary length -/
noncomputable section
namespace Bost.An.Ops
open Gr Node
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem flip_apply (n : ℕ) (a : Gr ℝ) (I : Finset ℤ) :
    flip n a I = (-1:ℤ)^(n*I.card) • a I := by
  induction n with
  | zero => simp [flip]
  | succ n ih => rw [flip,bar_apply,ih,smul_smul,Nat.succ_mul,add_comm _ I.card,pow_add]

theorem Within.extra_mul {l : ℤ} {a : Gr ℝ} (ha : Within l a) (b : Gr A)
    (n : ℕ) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ l) :
    (-1:ℤ)^(n*I.card) • (mapHom (algebraMap ℝ A) (Ops.flip n a) * b) (I ∪ extra l n) =
      ∑ J ∈ I.powerset, (-1:ℤ)^inv J (I \ J) • (a J •
        ((-1:ℤ)^(n*(I \ J).card) • b ((I \ J) ∪ extra l n))) := by
  rw [Gr.mul_apply,Finset.smul_sum]
  have hs : I.powerset ⊆ (I ∪ extra l n).powerset :=
    Finset.powerset_mono.mpr Finset.subset_union_left
  rw [← Finset.sum_subset hs (f := fun J => (-1:ℤ)^(n*I.card) •
    ((-1:ℤ)^inv J ((I ∪ extra l n) \ J) •
      (mapHom (algebraMap ℝ A) (Ops.flip n a) J * b ((I ∪ extra l n) \ J)))) (by
    intro J hJ h
    have he : Ops.flip n a J = 0 := by
      by_contra hn
      apply h
      refine Finset.mem_powerset.mpr fun i hi => ?_
      rcases Finset.mem_union.mp (Finset.mem_powerset.mp hJ hi) with e|e
      · exact e
      exact (not_lt.mpr (ha.flip n _ hn _ hi) (Finset.mem_Ioc.mp e).1).elim
    simp only [mapHom_apply,he,map_zero,zero_mul,smul_zero])]
  refine Finset.sum_congr rfl fun J hj => ?_
  have hJ := Finset.mem_powerset.mp hj
  have hd : Disjoint (I \ J) (extra l n) := Finset.disjoint_left.mpr fun i hi he =>
    not_lt.mpr (hI i (Finset.mem_sdiff.mp hi).1) (Finset.mem_Ioc.mp he).1
  have he : (I ∪ extra l n) \ J = (I \ J) ∪ extra l n := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    by_cases h : i ∈ J
    · simp [h,extra,not_lt.mpr (hI i (hJ h))]
    simp [h]
  have hf : inv J (extra l n) = 0 := by
    rw [inv_eq_sum]
    exact Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi =>
      ite_eq_right (not_lt.mpr ((hI _ (hJ hj)).trans (Finset.mem_Ioc.mp hi).1.le))
  rw [he,inv_union_right hd,hf,add_zero,mapHom_apply,flip_apply,map_zsmul,smul_mul_assoc,
    ← Algebra.smul_def,smul_comm (a J),smul_smul,smul_smul,smul_smul,← pow_add,← pow_add,
    ← pow_add]
  have hc := congrArg (n * ·) (Finset.card_sdiff_add_card_eq_card hJ)
  rw [Nat.mul_add] at hc
  rw [show n*I.card + inv J (I \ J) + n*J.card = inv J (I \ J) + n*(I \ J).card +
    (n*J.card+n*J.card) by omega,pow_add,Even.neg_one_pow ⟨_,rfl⟩,mul_one]

variable {H : Type} [Group H] {p : H → A} {n : ℕ} {x : Node H}

theorem Node.Integrates.left {F : Node H → Gr A} {f : Gr A} (h : Integrates p n x F f)
    (a : Gr ℝ) (ha : Within x.l a) :
    Integrates p n x (fun y => mapHom (algebraMap ℝ A) (flip n a) * F y)
      (mapHom (algebraMap ℝ A) a * f) := by
  intro I hi
  simp only [ha.extra_mul _ n I hi]
  rw [Gr.mul_apply]
  simp only [mapHom_apply,← Algebra.smul_def]
  apply Transition.Iter.sum
  intro J _
  exact ((h (I \ J) (fun i hm => hi i (Finset.mem_sdiff.mp hm).1)).smul (a J)).zsmul _

variable [CompleteSpace A] {C : Conn H} {T : AddMonoid.End (space.relative C p)} {F : Field H}

theorem relativeWord_iff : RelativeWord n T F ↔
    ∀ x : Node H, x.Tail → ∀ u : space.relative C p,
      Integrates p n x (fun y => integrand C x.l n u (F x.l y) y) (x.center (T u)) := by
  constructor
  · intro h x hx u I hi
    simpa only [flip_one,map_one,one_mul] using h x hx u I hi 1 (Within.one _)
  intro h x hx u I hi a ha
  refine ((h x hx u).left a ha I hi).congr fun y _ => ?_
  simp only [integrand,map_mul,mul_smul_comm,mul_assoc]

end Bost.An.Ops
