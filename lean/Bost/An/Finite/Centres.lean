import Bost.An.Rows.Joint

/-! # Coordinates in the group simplex before and after transfer -/
noncomputable section
open scoped unitInterval
namespace Bost.An.Rows.Scale
open Kernel

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
  (d : Scale L a M N ε) {x y : Chart H} {t : Fin x.m → ℝ} {u : Fin y.m → ℝ}

def q (x : Chart H) (t : Fin x.m → ℝ) := d.A.q (x.v t) x.b 0
def field (x : Chart H) (t : Fin x.m → ℝ) := d.A.Yc (x.v t) x.b 0

def z (x : Chart H) (t : ↥(simplex x.m)) : EFin H :=
  centre d.A _ _ 0 x.tame (x.mono t.2) 1

theorem support_z (x : Chart H) (t : ↥(simplex x.m)) :
    (d.z x t).val.support.ncard ≤ N+1 := centre_card _ _ _ _

theorem z_eq {t : ↥(simplex x.m)} (h : 0.70 < d.q x t.val) :
    (d.z x t).val = d.field x t.val := centre_good _ _ _ _ h

theorem q_cont (x : Chart H) : Continuous (d.q x) :=
  (x.patch_v continuous_id).comp (f:=fun v => d.A.q v x.b 0) fun s w => d.A.q_cont x.b x.tame s w 0

theorem field_cont (x : Chart H) (i : H) : Continuous fun t => d.field x t i :=
  (x.patch_v continuous_id).comp (f:=fun v => d.A.Yc v x.b 0 i) fun s w => d.A.Yc_cont x.b x.tame s w 0 i

theorem field_start (ht : t ∈ simplex x.m) (hu : u ∈ simplex y.m) :
    d.A.q (x.clock t u) (x.path y.g) 0 = d.q x t ∧
    d.A.Yc (x.clock t u) (x.path y.g) 0 = d.field x t := by
  have h := x.track ht hu y.g
  apply d.A.q_loc _ _ _ _ _ (-(x.m:ℤ)-1) 0 h.tame x.tame h.mono (x.mono ht)
  · rw [x.clock_old t u (by omega)]
    linarith [x.distant t (i:=-(x.m:ℤ)-1) (by omega) (by omega)]
  · linarith [x.distant t (i:=-(x.m:ℤ)-1) (by omega) (by omega)]
  · rw [x.clock_zero]; norm_num
  · rw [x.v_zero]; norm_num
  · exact fun i _ hi => x.clock_old _ _ hi.le
  · exact fun i _ hi => ite_eq_left hi

theorem field_reindex (v : ℤ → ℝ) (b : ℤ → H) (hb : Tame b) (j : ℤ) (c : H) :
    let w := fun i => v (i+j) - v j
    let r := fun i => c⁻¹ * b (i+j)
    d.A.q w r 0 = d.A.q v b (v j) ∧
    ∀ i, d.A.Yc w r 0 (c⁻¹ * i) = d.A.Yc v b (v j) i := by
  let w := fun i => v (i+j)
  let r := fun i => c⁻¹ * b (i+j)
  have hr := (d.A.toConn.shift_compatible hb j c⁻¹).tame'
  have he := d.A.q_time w r (v j) (-(v j)) hr
  have hf := d.A.Yc_time w r (v j) (-(v j)) hr
  rw [add_neg_cancel] at he hf
  simp only [sub_eq_add_neg]
  refine ⟨he.trans ?_,fun i => (congrFun hf _).trans ?_⟩
  · exact (d.A.q_left w (fun i => b (i+j)) _ _).trans (d.A.q_shift v b _ j)
  · exact (d.A.Yc_left w (fun i => b (i+j)) _ _ _).trans (congrFun (d.A.Yc_shift v b _ j) i)

theorem field_end (ht : t ∈ simplex x.m) (hu : u ∈ simplex y.m)
    (hl : 2 ≤ time u y.m) :
    d.A.q (x.clock t u) (x.path y.g) (time u y.m) = d.q y u ∧
    ∀ i, d.A.Yc (x.clock t u) (x.path y.g) (time u y.m) i =
      d.field y u ((endPt y.g)⁻¹ * i) := by
  let v := x.clock t u
  let b := x.path y.g
  let j := (y.m:ℤ)
  let c := endPt y.g
  let w := fun i => v (i+j) - v j
  let r := fun i => c⁻¹ * b (i+j)
  have hj : 0 < j := by
    change 0 < (y.m:ℤ)
    by_contra! he
    have he' : (y.m:ℤ) = 0 := by omega
    rw [he',time_zero] at hl; norm_num at hl
  have h := x.track ht hu y.g
  have hr : Tame r := (d.A.toConn.shift_compatible h.tame j c⁻¹).tame'
  have hw : Monotone w := fun i i' hi => sub_le_sub (h.mono (add_le_add_left hi _)) le_rfl
  have hv : v j = time u y.m := x.clock_nonneg _ _ hj.le
  have ha : d.A.q w r 0 = d.q y u ∧ d.A.Yc w r 0 = d.field y u := by
    apply d.A.q_loc _ _ _ _ _ (-j) 0 hr y.tame hw (y.mono hu)
    · dsimp only [w]
      rw [neg_add_cancel,hv]
      change x.clock t u 0 - _ ≤ _
      rw [x.clock_zero]; linarith
    · linarith [y.distant u (i:=-j) (by omega) (by unfold j; omega)]
    · simp only [w,zero_add,sub_self]; norm_num
    · rw [y.v_zero]; norm_num
    · intro i hi hi'
      have ha : 0 < i+j := by omega
      dsimp only [w]
      rw [hv,y.v_recent u hi'.le ha]
      exact congrArg (· - time u y.m) (x.clock_nonneg _ _ ha.le)
    · intro i hi hi'
      change c⁻¹ * x.path y.g (i+j) = (endPt y.g)⁻¹ * walk y.g (max 1 (min i 0+j).toNat)
      rw [Chart.path,ite_eq_right (by omega),min_eq_left hi',max_eq_right (by omega)]
  have hz := d.field_reindex v b h.tame j c
  rw [← hv]
  exact ⟨hz.1.symm.trans ha.1,fun i => (hz.2 i).symm.trans (congrFun ha.2 _)⟩

theorem near_z (ht : t ∈ simplex x.m) (hu : u ∈ simplex y.m)
    (hl : 2 ≤ time u y.m) (hn : Near d.A (x.clock t u) (x.path y.g) 0 (time u y.m) d.δ) :
    0.72 < d.q y u ∧
    dist1 (d.z x ⟨t,ht⟩) (endPt y.g • d.z y ⟨u,hu⟩) ≤ ε := by
  have hs := d.field_start ht hu
  have hf := d.field_end ht hu hl
  obtain ⟨h₀,h⟩ := hn
  rw [hs.1,hf.1,lt_min_iff] at h₀
  refine ⟨h₀.2,le_trans (dist_support (d.support_z _ _) ?_ d.hd ?_) ?_⟩
  · rw [show (endPt y.g • d.z y ⟨u,hu⟩).val.support =
        (Equiv.mulLeft (endPt y.g)⁻¹) ⁻¹' (d.z y ⟨u,hu⟩).val.support by rfl,
        Set.ncard,Set.encard_preimage_of_bijective (Equiv.mulLeft (endPt y.g)⁻¹).bijective]
    exact d.support_z _ _
  · intro i
    rw [EFin.smul_apply,d.z_eq (by linarith [h₀.1]),d.z_eq (by linarith [h₀.2])]
    specialize h i
    rw [hs.2,hf.2 i] at h
    exact h
  · push_cast
    exact d.reach

end Bost.An.Rows.Scale
