module

public import Bost.An.Ops.WordR

@[expose] public section

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr Kernel
variable {H : Type*} [Group H] {C : Conn H}
variable {b b' : ℤ → H} {v v' : ℤ → ℝ} {m : ℤ}

structure Agreement (C : Conn H) (m : ℤ) (b b' : ℤ → H) (v v' : ℤ → ℝ) : Prop where
  times : ∀ i, 0 ≤ i → i ≤ m → v i = v' i
  form : ∀ l, 0 ≤ l → l ≤ m → C.form b l v = C.form b' l v'
  logZ : ∀ l r, 0 ≤ l → l ≤ r → r ≤ m → C.logZ b l r v = C.logZ b' l r v'

structure AgreementD (C : Conn H) (m : ℤ) (b b' : ℤ → H) (v v' : ℤ → ℝ) : Prop
    extends Agreement C m b b' v v' where
  move : ∀ i, ∀ᶠ t in 𝓝 (v i), Agreement C m b b' (update v i t)
    (update v' i (t+(v' i-v i)))

structure SameCuts (C : Conn H) (m : ℤ) (b b' : ℤ → H) (v v' : ℤ → ℝ) : Prop
    extends AgreementD C m b b' v v' where
  diff : ∀ i, ∀ᶠ t in 𝓝 (v i), AgreementD C m b b' (update v i t)
    (update v' i (t+(v' i-v i)))

theorem agreement (C : Conn H) (hv : OpenCuts v) (hb : Tame b) (hb' : Tame b')
    (hl : ∀ i ≤ m, b i = b' i) (ht : ∀ i ≤ m, v i = v' i)
    (he : ∀ i, m < i → b' i = b' (i+1)) : Agreement C m b b' v v' := by
  have ha (s : ℝ) : C.a v b' s = C.a v' b' s :=
    funext fun i => C.irrel _ _ _ _ i fun j hj => ht j (le_of_not_gt fun h => hj (he j h))
  refine ⟨fun i _ hi => ht i hi,?_,?_⟩
  · intro l h h'
    rw [hv.form C hb hb' hl h h']
    unfold Conn.form
    congr 1
    funext i
    simp only [Conn.endpoint,Conn.theta,ha,ht l h']
  intro l r h h' h''
  rw [hv.logZ C hb hb' hl h h' h'']
  simp only [Conn.logZ,Conn.theta,ha,ht l (h'.trans h''),ht r h'']

theorem times_update (ht : ∀ i ≤ m, v i = v' i) (i : ℤ) (t : ℝ) :
    ∀ j ≤ m, update v i t j = update v' i (t+(v' i-v i)) j := by
  intro j hj
  by_cases e : j = i
  · subst j
    simp [ht i hj]
  simp [e,ht j hj]

theorem sameCuts (C : Conn H) (hv : OpenCuts v) (hb : Tame b) (hb' : Tame b')
    (hl : ∀ i ≤ m, b i = b' i) (ht : ∀ i ≤ m, v i = v' i)
    (he : ∀ i, m < i → b' i = b' (i+1)) : SameCuts C m b b' v v' := by
  have h {w w' : ℤ → ℝ} (hw : OpenCuts w) (ht : ∀ i ≤ m, w i = w' i) :
      AgreementD C m b b' w w' := by
    refine ⟨agreement C hw hb hb' hl ht he,fun i => ?_⟩
    filter_upwards [hw.perturb i] with t hh
    exact agreement C hh hb hb' hl (times_update ht i t) he
  refine ⟨h hv ht,fun i => ?_⟩
  filter_upwards [hv.perturb i] with t hh
  exact h hh (times_update ht i t)

theorem pd_congr {f g : (ℤ → ℝ) → ℝ} (i : ℤ)
    (h : ∀ᶠ t in 𝓝 (v i), f (update v i t) = g (update v' i (t+(v' i-v i)))) :
    pd i f v = pd i g v' := by
  let F := fun t => g (update v' i t)
  have he : (fun t => f (update v i t)) =ᶠ[𝓝 (v i)] (fun t => F (t+(v' i-v i))) := h
  unfold pd
  rw [he.deriv_eq,deriv_comp_add_const,show v i+(v' i-v i)=v' i by ring]

namespace AgreementD
variable (h : AgreementD C m b b' v v')
include h

theorem omega_eq {l : ℤ} (hl : 0 ≤ l) (hm : l ≤ m) :
    C.omega b l v = C.omega b' l v' := by
  ext I
  rw [Conn.omega,Conn.omega,d_apply,d_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (pd_congr i ?_)
  filter_upwards [h.move i] with t ht
  rw [ht.form l hl hm]

theorem pd_log {l r : ℤ} (hl : 0 ≤ l) (hr : l ≤ r) (hm : r ≤ m) (i : ℤ) :
    pd i (C.logZ b l r) v = pd i (C.logZ b' l r) v' := by
  apply pd_congr
  filter_upwards [h.move i] with t ht
  exact ht.logZ l r hl hr hm

theorem y_eq (hb : Tame b) (hb' : Tame b') {l r : ℤ} (hl : 0 ≤ l) (hr : l ≤ r) (hm : r ≤ m) :
    C.y b l r v = C.y b' l r v' := by
  rw [C.y_eq hb,C.y_eq hb',h.form r (hl.trans hr) hm,h.form l hl (hr.trans hm),
    d_scalar,d_scalar]
  congr 2
  exact funext (h.pd_log hl hr hm)

end AgreementD
end Bost.An.Ops
