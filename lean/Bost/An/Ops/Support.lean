import Bost.An.Ops.Node

/-! # Exterior forms measurable at a given cut -/
noncomputable section
open Function Filter
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {x y : Node H}

def Within (l : ℤ) (a : Gr ℝ) := ∀ I : Finset ℤ, a I ≠ 0 → ∀ i ∈ I, i ≤ l

namespace Within
variable {l : ℤ} {a b : Gr ℝ}

theorem mul (ha : Within l a) (hb : Within l b) : Within l (a*b) := by
  intro I hn i hi
  by_contra he
  apply hn
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases h : i ∈ J
  · rw [show a J = 0 from by_contra fun h' => he (ha _ h' i h),zero_mul,smul_zero]
  rw [show b (I \ J) = 0 from by_contra fun h' => he
    (hb _ h' i (Finset.mem_sdiff.mpr ⟨hi,h⟩)),mul_zero,smul_zero]

theorem sub (ha : Within l a) (hb : Within l b) : Within l (a-b) := by
  intro I hn i hi
  by_contra he
  exact hn (by rw [Gr.sub_apply,show a I = 0 from by_contra fun h => he (ha I h i hi),
    show b I = 0 from by_contra fun h => he (hb I h i hi),sub_zero])

theorem one (l : ℤ) : Within l 1 := by
  intro I hn i hi
  rw [one_apply] at hn
  split at hn
  · subst I; simp at hi
  contradiction

theorem scalar (l : ℤ) (a : ℝ) : Within l (Gr.scalar a) := by
  intro I hn i hi
  rw [scalar_apply] at hn
  split at hn
  · subst I; simp at hi
  contradiction

theorem mono (ha : Within l a) {k : ℤ} (hk : l ≤ k) : Within k a :=
  fun I hn i hi => (ha I hn i hi).trans hk

end Within

def PastForm (F : (ℤ → H) → (ℤ → ℝ) → Gr ℝ) (l : ℤ) : Prop :=
  ∀ x : Node H, l ≤ x.l → Within x.l (F x.b x.v) ∧
    ∀ y, x.Prefix y → F y.b y.v = F x.b x.v

namespace PastForm
variable {F : (ℤ → H) → (ℤ → ℝ) → Gr ℝ} {l : ℤ}

def vary (x : Node H) (v : ℤ → ℝ) (hv : OpenCuts v) : Node H := {x with v := v, cuts := hv}

omit [Group H] in
theorem after (hf : PastForm F l) (hl : l ≤ x.l) {i : ℤ} (hi : x.l < i) (I : Finset ℤ) :
    pd i (fun z => F x.b z I) x.v = 0 := by
  have he : (fun t => F x.b (update x.v i t) I) =ᶠ[nhds (x.v i)] fun _ => F x.b x.v I := by
    filter_upwards [x.cuts.perturb i] with t ht
    exact congrArg (fun a : Gr ℝ => a I) ((hf x hl).2 (vary x _ ht)
      ⟨le_rfl,fun j hj => update_of_ne (by omega : j ≠ i) _ _,fun _ _ => rfl⟩)
  exact he.deriv_eq.trans (deriv_const _ _)

omit [Group H] in
theorem d (hf : PastForm F l) : PastForm (fun b => Gr.d (F b)) l := by
  intro x hl
  constructor
  · intro I hn i hi
    by_contra he
    apply hn
    rw [d_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hji : j = i
    · subst j; rw [hf.after hl (lt_of_not_ge he),smul_zero]
    have hz : (fun t => F x.b (update x.v j t) (I.erase j)) =ᶠ[nhds (x.v j)] fun _ => 0 := by
      filter_upwards [x.cuts.perturb j] with t ht
      by_contra h
      exact he ((hf (vary x _ ht) hl).1 _ h i (Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩))
    rw [Gr.pd,hz.deriv_eq,deriv_const,smul_zero]
  intro y h
  ext I
  rw [d_apply,d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases hi : i ≤ x.l
  · unfold Gr.pd
    rw [h.cuts i hi]
    apply EventuallyEq.deriv_eq
    have ht := y.cuts.perturb i
    rw [h.cuts i hi] at ht
    filter_upwards [x.cuts.perturb i,ht] with t hx hy
    have hp : (vary x _ hx).Prefix (vary y _ hy) := by
      refine ⟨h.le,?_,h.labels⟩
      intro j hj
      change update y.v i t j = update x.v i t j
      by_cases he : j = i
      · simp [he]
      rw [update_of_ne he,update_of_ne he,h.cuts _ hj]
    exact congrArg (fun a : Gr ℝ => a (I.erase i)) ((hf (vary x _ hx) hl).2 _ hp)
  rw [hf.after hl (lt_of_not_ge hi)]
  have hz : (fun t => F y.b (update y.v i t) (I.erase i)) =ᶠ[nhds (y.v i)]
      fun _ => F x.b x.v (I.erase i) := by
    filter_upwards [y.cuts.perturb i] with t ht
    exact congrArg (fun a : Gr ℝ => a (I.erase i)) ((hf x hl).2 (vary y _ ht)
      ⟨h.le,fun j hj => (update_of_ne (by omega : j ≠ i) _ _).trans (h.cuts _ hj),h.labels⟩)
  exact hz.deriv_eq.trans (deriv_const _ _)

end PastForm
end Bost.An.Ops
