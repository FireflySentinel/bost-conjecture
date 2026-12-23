module

public import Bost.An.Rows.RestartFace

@[expose] public section

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr Kernel
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {x y : History H} {c d : H} {l : ℤ} {v w : ℤ → ℝ} {F : State H A}

def Early (v : ℤ → ℝ) (i : ℤ) := v i < v 0 - 7/8

theorem Early.perturb {j : ℤ} (h : Early v j) (i : ℤ) :
    ∀ᶠ t in 𝓝 (v i), Early (update v i t) j := by
  have hc (k : ℤ) : Continuous (fun t => update v i t k) := by
    by_cases e : k = i <;> simp [e] <;> fun_prop
  exact (isOpen_lt (hc j) ((hc 0).sub continuous_const)).eventually_mem (by
    simpa only [Set.mem_ofPred_eq,Early,Pi.sub_apply,update_eq_self] using h)

structure Near (x y : History H) (c d : H) (v w : ℤ → ℝ) (l : ℤ) : Prop where
  left : Ordered v
  right : Ordered w
  neg : l < 0
  past : Early v l
  past' : Early w l
  times : ∀ i, l < i → i ≤ 0 → v i = w i
  letters : ∀ i, l < i → i ≤ 0 → c⁻¹ * x.b i = d⁻¹ * y.b i

namespace Near
variable (h : Near x y c d v w l)
include h

theorem now : v 0 = w 0 := h.times _ h.neg le_rfl

theorem centreTime : Near x y c d (Ops.centreTime v) (Ops.centreTime w) l := by
  have hp := h.past
  have hq := h.past'
  unfold Early at hp hq
  refine ⟨h.left.centreTime,h.right.centreTime,h.neg,?_,?_,?_,h.letters⟩
  · unfold Early Ops.centreTime; linarith
  · unfold Early Ops.centreTime; linarith
  intro i hi ho
  simp only [Ops.centreTime,h.times i hi ho,h.now]

theorem perturb {i : ℤ} (hi : l < i) (ho : i ≤ 0) :
    ∀ᶠ t in 𝓝 (v i), Near x y c d (update v i t) (update w i t) l := by
  have hr := (h.right.perturb i ho).and (h.past'.perturb i)
  rw [← h.times i hi ho] at hr
  filter_upwards [h.left.perturb i ho,h.past.perturb i,hr] with t ht ha hb
  refine ⟨ht,hb.1,h.neg,ha,hb.2,?_,h.letters⟩
  intro j hj hj'
  by_cases e : j = i
  · simp [e]
  simp [e,h.times j hj hj']

theorem next (r : H) {t : ℝ} (ht : v 0 < t) :
    Near (x.next (c*r)) (y.next (d*r)) (c*r) (d*r)
      (update v 1 t ∘ Reidx.shift 1) (update w 1 t ∘ Reidx.shift 1) (l-1) := by
  have hn := h.neg
  have hl := h.past
  have hr := h.past'
  have ht' := h.now ▸ ht
  unfold Early at hl hr
  refine ⟨h.left.advance ht,h.right.advance ht',by omega,?_,?_,?_,?_⟩
  · simp only [Early,comp_apply,Reidx.shift_apply,sub_add_cancel,zero_add,
      update_of_ne (show l ≠ 1 by omega),update_self]
    linarith
  · simp only [Early,comp_apply,Reidx.shift_apply,sub_add_cancel,zero_add,
      update_of_ne (show l ≠ 1 by omega),update_self]
    linarith
  · intro i hi ho
    by_cases e : i = 0
    · simp [e]
    simp [show i+1 ≠ 1 by omega,h.times (i+1) (by omega) (by omega)]
  intro i hi ho
  by_cases e : i = 0
  · simp [e,History.next,History.extend]
  simp [History.next,History.extend,show i < 0 by omega,mul_assoc,
    h.letters (i+1) (by omega) (by omega)]

end Near

structure LocalState (F : State H A) : Prop where
  equal : ∀ {x y c d v w l}, Near x y c d v w l → F x c v = F y d w
  early : ∀ x c v, Ordered v → ∀ I, ∀ i ∈ I, i ≤ 0 → Early v i → F x c v I = 0

namespace LocalState
variable (h : LocalState F)
include h

omit [NormedAlgebra ℝ A] in
theorem same (j k : Row H) (l : ℤ) (hjk : j.Same k l) : F.read j = F.read k := by
  have hn : l < 0 := hjk.start.lt_of_ne fun e => by have := hjk.past; rw [e] at this; linarith
  have he : Near j.x k.x j.c k.c j.v k.v l :=
    ⟨j.hv,k.hv,hn,by unfold Early; linarith [hjk.past],
      by unfold Early; linarith [hjk.past'],hjk.times,hjk.letters⟩
  rw [State.read,State.read,h.equal he,hjk.marks]

omit [NormedAlgebra ℝ A] in
theorem recent (j : Row H) (i : ℤ) (hi : i ∈ j.I) (ht : j.v i ≤ j.v 0 - 1) :
    F.read j = 0 := h.early _ _ _ j.hv _ _ hi (j.old _ hi) (by unfold Early; linarith)

theorem restart [CompleteSpace A] (hs : Supported F) : LocalState F.restart := by
  constructor
  · intro x y c d v w l he
    ext I
    rw [hs.restart_eq _ _ _ (show x.cuts ⊆ x.cuts ∪ y.cuts from Finset.subset_union_left),
      hs.restart_eq _ _ _ (show y.cuts ⊆ x.cuts ∪ y.cuts from Finset.subset_union_right),
      he.now,h.equal he.centreTime]
  intro x c v hv I i hi ho ht
  have he : i ≠ 0 := by unfold Early at ht; intro e; rw [e] at ht; linarith
  simp only [State.restart,mk_apply,pack]
  rw [Finset.sum_eq_zero,smul_zero]
  intro J hj
  by_cases hn : terminal 0 J I = 0
  · rw [hn,zero_smul]
  have h0 : 0 ∉ J := fun e => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hj e)
  have hi' := (Finset.mem_insert.mp ((terminal_minor 0 h0 hn).1 hi)).resolve_left he
  have ht' : Early (centreTime v) i := by unfold Early centreTime at *; linarith
  rw [h.early x c _ hv.centreTime J i hi' ho ht',smul_zero]

end LocalState
end Bost.An.Ops
