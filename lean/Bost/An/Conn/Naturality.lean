module

public import Bost.An.Conn.Local

@[expose] public section

open scoped ContDiff
open MeasureTheory
noncomputable section
namespace Bost.An.Cn
universe uGrp
variable {H : Type uGrp} [Group H] {b b' : ℤ → H} {v v' : ℤ → ℝ}
  {L : WordLen H} {f : Fix} (p : Par L f) (n : ℕ)

theorem Par.co_congr {s : ℝ} {i j : ℤ} (hb : Tame b) (hb' : Tame b')
    (he : v i = v' j) (hj : jmp b i = jmp b' j)
    (ha : ∀ E u, avg E v b u = avg E v' b' u)
    (hr : ∀ r d, raw L r d v b s i = raw L r d v' b' s j) :
    p.co n v b s i = p.co n v' b' s j := by
  have hd (F : SmoothField.{uGrp,uGrp} H) (E : ℝ → ℝ) (u : ℝ) : dY F E v b i u = dY F E v' b' j u := by
    funext o
    simp only [dY, he, hj, ha]
  have hd0 (F : SmoothField.{0,uGrp} H) (E : ℝ → ℝ) (u : ℝ) : dY F E v b i u = dY F E v' b' j u := by
    funext o
    simp only [dY, he, hj, ha]
  simp only [co, hb, hb', ite_true, hr, lay, cen, tY, hd, hd0, ha]

theorem Par.co_jump (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) (hi : b i = b (i+1)) :
    p.co n v b s i = 0 := by
  have hd (F : SmoothField.{uGrp,uGrp} H) (E : ℝ → ℝ) (u : ℝ) : dY F E v b i u = 0 := by
    funext o
    simp [dY_eq, jmp_eq_zero hi, Dd]
  have hd0 (F : SmoothField.{0,uGrp} H) (E : ℝ → ℝ) (u : ℝ) : dY F E v b i u = 0 := by
    funext o
    simp [dY_eq, jmp_eq_zero hi, Dd]
  have hr (r d : ℝ) : raw L r d v b s i = 0 := by
    unfold raw
    rw [finsum_eq_zero_of_forall_eq_zero, mul_zero]
    intro m
    unfold K0J
    rw [hi, sub_self, zero_mul]
  simp [co, hr, lay, hd, hd0, pair_zero_left, cen]

theorem Par.co_irrel (v v' : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ)
    (h : ∀ j, b j ≠ b (j+1) → v j = v' j) : p.co n v b s i = p.co n v' b s i := by
  by_cases hb : Tame b
  · by_cases hi : b i = b (i+1)
    · rw [co_jump p n _ _ _ _ hi, co_jump p n _ _ _ _ hi]
    refine p.co_congr n hb hb (h i hi) rfl (fun E u => ?_) (fun r d => ?_)
    · unfold avg
      congr 1
      refine finsum_congr fun m => ?_
      by_cases hm : b m = b (m+1)
      · rw [jmp_eq_zero hm, smul_zero, smul_zero]
      · rw [h m hm]
    · unfold raw
      rw [h i hi]
      congr 1
      refine finsum_congr fun m => ?_
      by_cases hm : b m = b (m+1)
      · unfold K0J
        rw [hm, sub_self, sub_self, sub_self, zero_mul, zero_mul]
      · rw [h m hm]
  · simp [co, hb]

theorem Par.co_shift (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i m : ℤ) :
    p.co n (fun j => v (j+m)) (fun j => b (j+m)) s i = p.co n v b s (i+m) := by
  by_cases hb : Tame b
  · refine p.co_congr n (hb.shift m) hb rfl ?_ (fun E u => avg_shift hb E v m u) (fun r d => ?_)
    · simp only [jmp, add_right_comm i 1 m]
    · rw [raw_eq, raw_eq, ← finsum_shift (rawTerm L r d v b s (i+m)) m]
      simp only [rawTerm, K0J, add_right_comm _ 1 m, add_sub_add_right_eq_sub]
  · simp [co, tame_shift_iff, hb]

theorem Par.co_away (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (k : ℤ) (c : H) (i : ℤ)
    (hi : i < k-1 ∨ k < i) :
    p.co n (insV k v) (insB k c b) s i = p.co n v b s (if i < k then i else i-1) := by
  refine p.co_congr n (hb.ins k c) hb (by simp [insV, apply_ite v]) ?_
    (fun E u => avg_ins hb E v k c u) (fun r d => raw_face_away L hb r d v s k c i hi)
  rcases hi with h|h
  · rw [ite_eq_left (by omega), jmp_ins_lt c b h]
  · rw [ite_eq_right (by omega), jmp_ins_gt c b h]

theorem Par.co_time (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) (c : ℝ) :
    p.co n (fun j => v j + c) b (s+c) i = p.co n v b s i := by
  have ht (F : SmoothField.{uGrp,uGrp} H) (E : ℝ → ℝ) (u : ℝ) (o : F.Lab) :
      tY F E (fun j => v j+c) b (u+c) o = tY F E v b u o := by
    unfold tY
    rw [← deriv_comp_add_const]
    simp only [avg_time]
  have hd (F : SmoothField.{uGrp,uGrp} H) (E : ℝ → ℝ) (u : ℝ) :
      dY F E (fun j => v j+c) b i (u+c) = dY F E v b i u := by
    funext o
    simp only [dY, add_sub_add_right_eq_sub, avg_time]
  have hd0 (F : SmoothField.{0,uGrp} H) (E : ℝ → ℝ) (u : ℝ) :
      dY F E (fun j => v j+c) b i (u+c) = dY F E v b i u := by
    funext o
    simp only [dY, add_sub_add_right_eq_sub, avg_time]
  simp only [co, raw, lay, cen, hd, hd0, add_right_comm s c, show s+c-1/2 = s-1/2+c by ring,
    add_sub_add_right_eq_sub, ht, avg_time]

theorem lay_left (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)
    (hK : ∀ (g : H) o z, K (g • o) (g • z) = K o z)
    (hb : Tame b) (g : H) (E : ℝ → ℝ) (d : ℝ) (v : ℤ → ℝ) (s : ℝ) (i : ℤ) :
    lay F K E d v (fun j => g * b j) s i = lay F K E d v b s i := by
  have he (t u : ℝ) :
      pair K (dY F E v (fun j => g * b j) i t) (F.Y (avg E v (fun j => g * b j) u)) =
      pair K (dY F E v b i t) (F.Y (avg E v b u)) := by
    unfold pair
    let e : Equiv.Perm F.Lab := MulAction.toPerm g
    rw [← finsum_comp_equiv e]
    refine finsum_congr fun o => ?_
    rw [← finsum_comp_equiv e]
    exact finsum_congr fun z => by simp only [e, MulAction.toPerm_apply, hK, dY_left F hb, avg_left hb, F.equivar]
  simp only [lay, he]

theorem cen_left (F : SmoothField H) (hb : Tame b) (g : H) (E : ℝ → ℝ)
    (v : ℤ → ℝ) (s : ℝ) (i : ℤ) :
    cen F E v (fun j => g * b j) s i = cen F E v b s i := by
  unfold cen
  rw [← finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm F.Lab)]
  exact finsum_congr fun o => by
    simp only [MulAction.toPerm_apply, tY, avg_left hb, F.equivar, dY_left F hb]

theorem Par.co_left (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) (g : H) :
    p.co n v (fun j => g * b j) s i = p.co n v b s i := by
  by_cases hb : Tame b
  · have he (j : ℕ) := lay_left (p.chan j).toSmoothField (p.chan j).K
      (p.chan j).K_inv hb g (p.E n j) (p.dl n (j+1)) v s i
    have hr (r d : ℝ) : raw L r d v (fun j => g * b j) s i = raw L r d v b s i := by
      simp [raw, K0J, K0, mul_assoc]
    simp only [co, tame_mul_iff, hb, ite_true, hr, he, cen_left _ hb]
  · simp [co, tame_mul_iff, hb]

end Bost.An.Cn

namespace Bost.An.Cn
variable {H : Type*} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

theorem lay_face (F : SmoothField H) (K : F.Lab → F.Lab → ℝ) (hb : Tame b)
    (hE : ContDiff ℝ ∞ E) (d : ℝ) (v : ℤ → ℝ) (s : ℝ) (k : ℤ) (c : H) :
    lay F K E d (insV k v) (insB k c b) s (k-1) + lay F K E d (insV k v) (insB k c b) s k =
    lay F K E d v b s (k-1) := by
  let B := insB k c b
  let V := insV k v
  let G := fun j => layF F K E B s j V
  have hi (j : ℤ) : Integrable (fun z => kernel d z * G j z) :=
    kernel_integrable d (layF_smooth F K (hb.ins k c) hE (w := fun _ : ℝ × ℝ => V)
      (fun _ => contDiff_const) contDiff_const j contDiff_id).continuous
  obtain ⟨T,hT⟩ := Y_labels F (hb.ins k c)
  have hsum (z : ℝ × ℝ) : G (k-1) z + G k z = layF F K E b s (k-1) v z := by
    let y := F.Y (avg E V B (s+z.2))
    have hy : ∀ o ∉ T, y o = 0 := fun o ho => (hT o ho _ _ _ k).1
    have he (j : ℤ) : G j z =
        ∑ o ∈ T, ∑ a ∈ T, K o a * dY F E V B j (s+z.1) o * y a :=
      pair_fin K _ _ T (fun o ho => (hT o ho _ _ _ _).2.2.1) hy
    have hd (o : F.Lab) : dY F E V B (k-1) (s+z.1) o + dY F E V B k (s+z.1) o =
        dY F E v b (k-1) (s+z.1) o := dY_add_face F hb _ _ _ _ _ _
    have hz (o : F.Lab) (ho : o ∉ T) : dY F E v b (k-1) (s+z.1) o = 0 := by
      rw [← hd o, (hT o ho _ _ _ (k-1)).2.2.1, (hT o ho _ _ _ k).2.2.1, add_zero]
    rw [he, he, ← Finset.sum_add_distrib, layF, ← avg_ins hb E v k c (s+z.2), pair_fin K _ _ T hz hy]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← add_mul, ← mul_add, hd]
  change -(1/2) * (∫ z, kernel d z * G (k-1) z) + -(1/2) * (∫ z, kernel d z * G k z) =
    -(1/2) * (∫ z, kernel d z * layF F K E b s (k-1) v z)
  rw [← mul_add, ← integral_add (hi _) (hi _)]
  simp_rw [← mul_add, hsum]

theorem Par.Adm.co_face (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (k : ℤ) (c : H) :
    p.co n (insV k v) (insB k c b) s (k-1) + p.co n (insV k v) (insB k c b) s k =
      p.co n v b s (k-1) := by
  simp only [co, hb.ins k c, hb, ite_true]
  rw [sub_add_sub_comm, add_add_add_comm, ← mul_add, ← mul_add, ← mul_add ((n : ℝ) ^ (9/8 : ℝ)),
    raw_face L hb, cen_face p.cF hb, ← Finset.sum_add_distrib]
  simp_rw [fun j => lay_face (p.chan j).toSmoothField (p.chan j).K hb (hn.E_smooth j)]

def Par.Adm.conn (hn : p.Adm n) : Conn H where
  a := p.co n
  jump := p.co_jump n
  irrel := p.co_irrel n
  smooth := fun b hb S v i => hn.co_smooth hb (w := fun x : (S → ℝ) × ℝ => Function.updateFinset v S x.1)
    (fun j => (Gr.contDiff_updateFinset_apply S v j).comp contDiff_fst) contDiff_snd i
  time := fun v b s i c _ => p.co_time n v b s i c
  left := p.co_left n
  shift := p.co_shift n
  face_lt := fun v b s k c i hb hi => by
    rw [p.co_away n hb v s k c i (.inl hi), ite_eq_left (by omega)]
  face_eq := fun v b s k c hb => hn.co_face hb v s k c
  face_gt := fun v b s k c i hb hi => by
    rw [p.co_away n hb v s k c i (.inr hi), ite_eq_right (by omega)]
  window := fun _ _ _ i hb _ h => hn.co_window hb i h
  loc := fun _ _ _ _ _ _ _ hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc _ hl hr =>
    hn.co_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hl hr

theorem Par.Adm.M (hn : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) :
    hn.conn.M v b s i j = p.coM n v b s i j := hn.co_curvature hb v s i j

end Bost.An.Cn
