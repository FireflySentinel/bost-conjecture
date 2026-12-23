module

public import Bost.An.Rows.PureR
public import Bost.An.Ops.Causal

@[expose] public section

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops.Compare
open Gr Rows
variable {H : Type} [Group H] {b b' : ℤ → H} {c d : H} {l m : ℤ} {v w : ℤ → ℝ}
  (h : Compare b b' c d v w l m) (hv : OpenCuts v) (hw : OpenCuts w)

include h hv hw
theorem move (i : ℤ) : ∀ᶠ t in 𝓝 (v i),
    Compare b b' c d (update v i t) (update w i (t + (w i - v i))) l m := by
  have hc : Tendsto (fun t => t + (w i - v i)) (𝓝 (v i)) (𝓝 (w i)) := by
    have hcont : Continuous (fun t : ℝ => t + (w i - v i)) := by fun_prop
    simpa using hcont.tendsto (v i)
  filter_upwards [hv.perturb i,h.past.perturb i,hc.eventually (hw.perturb i),
    hc.eventually (h.past'.perturb i)] with t ht ha ht' ha'
  refine ⟨⟨h.left.tame,h.left.tail,ht.strict.monotone.comp (monotone_id.min monotone_const)⟩,
    ⟨h.right.tame,h.right.tail,ht'.strict.monotone.comp (monotone_id.min monotone_const)⟩,
    h.neg,h.pos,ha,ha',?_,h.letters⟩
  intro j hl hm
  by_cases he : j = i
  · subst j; simp [h.times i hl hm]
  simp [he,h.times j hl hm]

theorem mapR (C : Conn H) : MapR C (RingHom.id _) b b' v w m := by
  refine ⟨fun _ _ => rfl,fun i hi hi' => h.times i (h.neg.trans_le hi) hi',
    fun _ _ _ => rfl,?_,?_⟩
  · intro j hj hj'
    rw [RingHom.id_apply]
    ext I
    rw [Conn.omega,Conn.omega,d_apply,d_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (pd_congr i ?_)
    filter_upwards [h.move hv hw i] with t ht
    rw [ht.form C hj hj']
  intro j hj hj'
  rw [RingHom.id_apply,C.y_eq h.left.tame,C.y_eq h.right.tame,
    h.form C (by omega) hj',h.form C hj (by omega),d_scalar,d_scalar]
  congr 2
  funext i
  apply pd_congr
  filter_upwards [h.move hv hw i] with t ht
  exact ht.logZ C hj (by omega) hj'

omit h in
theorem pure (C : Conn H) {n : ℕ} (hn : Compare b b' c d v w l n) (I J : Finset ℤ) :
    pureR C n I J b v = pureR C n I J b' w := by
  have hr : Kernel.R C b v n 0 = Kernel.R C b' w n 0 :=
    (hn.mapR hv hw C).r n le_rfl (by omega)
  rw [pureR,pureR,hr,Conn.z,Conn.z,hn.logZ C le_rfl (by omega) le_rfl]

end Bost.An.Ops.Compare
