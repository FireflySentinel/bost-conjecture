import Bost.An.Conn.Terminal

/-! # Derivatives of a field evaluated on the averaged path -/
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}

theorem Dd_add_dir {G : (H →₀ ℝ) → ℝ} (hG : Sm G) (P I J : H →₀ ℝ) :
    Dd (I+J) G P = Dd I G P + Dd J G P := by
  classical
  let F := fun z : ℝ × ℝ => G (P + z.1 • I + z.2 • J)
  have hF : ContDiff ℝ ∞ F := by
    refine hG.comp_map (P.support ∪ I.support ∪ J.support) _ (fun x => ?_) (fun h => ?_)
    · exact Finsupp.support_add.trans (Finset.union_subset_union
        (Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul))
        Finsupp.support_smul)
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      fun_prop
  have h (x : ℝ × ℝ) : deriv (fun t : ℝ => F (t • x)) 0 = fderiv ℝ F 0 x := by
    have hd : HasDerivAt (fun t : ℝ => t • x) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
    have hg := ((hF.differentiable (by simp)) ((0 : ℝ) • x)).hasFDerivAt
    have hh := (hg.comp_hasDerivAt (0 : ℝ) hd).deriv
    rw [zero_smul] at hh
    exact hh
  have he := map_add (fderiv ℝ F 0) ((1,0) : ℝ × ℝ) (0,1)
  rw [← h, ← h, ← h] at he
  simpa [Dd, F, smul_add, add_assoc] using he

omit [Group H] in
theorem avg_update (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) (u t : ℝ) :
    avg E (Function.update v i t) b u = avg E v b u + (E (u-v i) - E (u-t)) • jmp b i := by
  have he : (∑ᶠ j, E (u-v j) • jmp b j) -
      (∑ᶠ j, E (u-Function.update v i t j) • jmp b j) = (E (u-v i) - E (u-t)) • jmp b i := by
    rw [← finsum_sub_distrib (jmp_fin hb _) (jmp_fin hb _), finsum_eq_single _ i,
      Function.update_self, sub_smul]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  rw [avg, avg, ← he]
  abel

variable (F : SmoothField H)
theorem Y_sm (o : F.Lab) : Sm fun P => F.Y P o := fun S => F.smooth S o

theorem dY_eq (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (i : ℤ) (u : ℝ) (o : F.Lab) :
    dY F E v b i u o = deriv E (u - v i) * Dd (jmp b i) (fun P => F.Y P o) (avg E v b u) := rfl

theorem dY_deriv (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (i : ℤ) (u : ℝ) (o : F.Lab) :
    HasDerivAt (fun t => F.Y (avg E (Function.update v i t) b u) o) (dY F E v b i u o) (v i) := by
  have h : HasDerivAt (fun t => E (u-v i) - E (u-t)) (deriv E (u-v i)) (v i) := by
    have he := ((hE.differentiable (by simp)) (u-v i)).hasDerivAt
    simpa [Function.comp] using (he.comp (v i) ((hasDerivAt_id (v i)).const_sub u)).const_sub (E (u-v i))
  have h' : HasDerivAt (fun t : ℝ => F.Y (avg E v b u + t • jmp b i) o)
      (Dd (jmp b i) (fun P => F.Y P o) (avg E v b u)) (E (u-v i) - E (u-v i)) := by
    rw [sub_self]
    exact (Y_sm F o).hasDerivAt _ _
  simp_rw [avg_update hb, dY_eq]
  rw [mul_comm]
  exact h'.comp (v i) h

theorem dY_add_face (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (k : ℤ) (c : H) (u : ℝ) (o : F.Lab) :
    dY F E (insV k v) (insB k c b) (k-1) u o + dY F E (insV k v) (insB k c b) k u o =
    dY F E v b (k-1) u o := by
  simp only [dY_eq, avg_ins hb, insV_lt v (show k-1 < k by omega), insV_ge v le_rfl]
  rw [← mul_add, ← Dd_add_dir (Y_sm F o), jmp_ins_eq]

theorem dY_left (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (g : H) (i : ℤ) (u : ℝ) (o : F.Lab) :
    dY F E v (fun j => g * b j) i u (g • o) = dY F E v b i u o := by
  simp only [dY_eq, avg_left hb, jmp_left, ← Dd_tr, F.equivar]

theorem dY_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hb : Tame b) (hE : ContDiff ℝ ∞ E) {w : X → ℤ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i) {u : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (i : ℤ) (o : F.Lab) : ContDiff ℝ ∞ fun x => dY F E (w x) b i (u x) o := by
  obtain ⟨S,hS⟩ := exists_letters hb
  simp only [dY_eq]
  exact ((ContDiff.deriv' (n := ∞) (hE.of_le (by simp))).comp (hu.sub (hw i))).mul
    (((Y_sm F o).Dd _).comp_map S _ (fun _ => avg_support hb hS _ _ _) (avg_smooth hb hE hw hu))

end Bost.An.Cn

namespace Bost.An.Cn

theorem deriv_interchange {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (a b : ℝ) :
    deriv (fun x => deriv (fun y => G (x, y)) b) a =
    deriv (fun y => deriv (fun x => G (x, y)) a) b := by
  let v : ℤ → ℝ := fun i => if i = 0 then a else b
  let g := fun w : ℤ → ℝ => G (w 0, w 1)
  have hg : Gr.CD 2 g := fun S w =>
    (hG.of_le (by simp)).comp ((Gr.contDiff_updateFinset_apply S w 0).prodMk
      (Gr.contDiff_updateFinset_apply S w 1))
  simpa [Gr.pd, g, v] using Gr.pd_comm hg 0 1 v

variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} (F : SmoothField H)

theorem Y_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hb : Tame b) (hE : ContDiff ℝ ∞ E) {w : X → ℤ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i) {u : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (o : F.Lab) : ContDiff ℝ ∞ fun x => F.Y (avg E (w x) b (u x)) o := by
  obtain ⟨S,hS⟩ := exists_letters hb
  exact (Y_sm F o).comp_map S _ (fun _ => avg_support hb hS _ _ _) (avg_smooth hb hE hw hu)

theorem tY_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hb : Tame b) (hE : ContDiff ℝ ∞ E) {w : X → ℤ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i) {u : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (o : F.Lab) : ContDiff ℝ ∞ fun x => tY F E (w x) b (u x) o := by
  let G := fun z : X × ℝ => F.Y (avg E (w z.1) b z.2) o
  have hG : ContDiff ℝ ∞ G := Y_smooth F hb hE (w := fun z : X × ℝ => w z.1)
    (fun i => (hw i).comp contDiff_fst) contDiff_snd o
  have he (x : X) : tY F E (w x) b (u x) o = fderiv ℝ G (x, u x) (0,1) := by
    have hh : HasDerivAt (fun t : ℝ => ((x,t) : X × ℝ)) (0,1) (u x) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((((hG.differentiable (by simp)) (x, u x)).hasFDerivAt).comp_hasDerivAt (u x) hh).deriv
  simp_rw [he]
  exact ((hG.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk hu)).clm_apply contDiff_const

theorem tY_pd (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (i : ℤ) (u : ℝ) (o : F.Lab) :
    Gr.pd i (fun w => tY F E w b u o) v = tdY F E v b i u o := by
  let G := fun z : ℝ × ℝ => F.Y (avg E (Function.update v i z.1) b z.2) o
  have hG : ContDiff ℝ ∞ G := by
    refine Y_smooth F hb hE (w := fun z : ℝ × ℝ => Function.update v i z.1) ?_ contDiff_snd o
    intro j
    by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact contDiff_fst
    · simp only [Function.update_of_ne hj]; exact contDiff_const
  have h := deriv_interchange hG (v i) u
  have he (y : ℝ) : deriv (fun x => G (x,y)) (v i) = dY F E v b i y o :=
    (dY_deriv F hb hE v i y o).deriv
  simp_rw [he] at h
  exact h

theorem dY_pd_symm (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ)
    (i j : ℤ) (u : ℝ) (o : F.Lab) :
    Gr.pd i (fun w => dY F E w b j u o) v = Gr.pd j (fun w => dY F E w b i u o) v := by
  let g := fun w => F.Y (avg E w b u) o
  have hg : Gr.CD 2 g := fun S w =>
    (Y_smooth F hb hE (Gr.contDiff_updateFinset_apply S w) contDiff_const o).of_le (by simp)
  have he (k : ℤ) : Gr.pd k g = fun w => dY F E w b k u o :=
    funext fun w => (dY_deriv F hb hE w k u o).deriv
  exact (he j ▸ he i ▸ Gr.pd_comm hg i j v)

end Bost.An.Cn
