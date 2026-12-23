module

public import Bost.An.Conn.Variation

@[expose] public section

open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type*} [Group H] {b : ℤ → H} {T : Finset ℤ} {E : ℝ → ℝ}
  {F : (H →₀ ℝ) → ℝ}

omit [Group H] in
theorem eval_smooth (hF : Sm F) (hb : Tame b) (hE : ContDiff ℝ ∞ E)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : X → ℤ → ℝ} (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i)
    {u : X → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun x => F (avg E (w x) b (u x)) := by
  obtain ⟨S,hS⟩ := exists_letters hb
  exact hF.comp_map S _ (fun x => avg_support hb hS _ _ _) (avg_smooth hb hE hw hu)

omit [Group H] in
theorem eval_cut (hF : Sm F) (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (i : ℤ) (u : ℝ) :
    HasDerivAt (fun t => F (avg E (Function.update v i t) b u)) (deriv E (u-v i) * Dd (jmp b i) F (avg E v b u)) (v i) := by
  have h : HasDerivAt (fun t => E (u-v i) - E (u-t)) (deriv E (u-v i)) (v i) := by
    have he := ((hE.differentiable (by simp)) (u-v i)).hasDerivAt
    simpa [Function.comp] using (he.comp (v i) ((hasDerivAt_id (v i)).const_sub u)).const_sub (E (u-v i))
  have h' : HasDerivAt (fun t : ℝ => F (avg E v b u + t • jmp b i))
      (Dd (jmp b i) F (avg E v b u)) (E (u-v i) - E (u-v i)) := by
    rw [sub_self]
    exact hF.hasDerivAt _ _
  simp_rw [avg_update hb]
  rw [mul_comm]
  exact h'.comp (v i) h

omit [Group H] in
theorem eval_time (hF : Sm F) (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (u : ℝ)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, deriv E (u-v i) * Dd (jmp b i) F (avg E v b u) = -deriv (fun t => F (avg E v b t)) u := by
  let g := fun w => F (avg E w b u)
  have hg : Gr.CD 1 g := fun S w =>
    (eval_smooth hF hb hE (Gr.contDiff_updateFinset_apply S w) contDiff_const).of_le (by simp)
  let x := fun t : ℝ => fun j : T => v j + t
  have hx : HasDerivAt x (fun _ => 1) 0 := hasDerivAt_pi.2 fun j =>
    (hasDerivAt_id' (0 : ℝ)).const_add (v j)
  have hw : Function.updateFinset v T (x 0) = v := by simpa [x] using Gr.updateFinset_self T v
  have he (t : ℝ) : g (Function.updateFinset v T (x t)) = F (avg E v b (u-t)) := by
    have ha : avg E (Function.updateFinset v T (x t)) b u = avg E v b (u-t) := by
      unfold avg
      congr 1
      refine finsum_congr fun i => ?_
      by_cases hi : b i = b (i+1)
      · rw [jmp_eq_zero hi, smul_zero, smul_zero]
      · simp only [Function.updateFinset, hT i hi, dite_true, x]
        rw [show u - (v i+t) = u-t-v i by ring]
    simp only [g,ha]
  have hd := ((hg T v).differentiable one_ne_zero (x 0)).hasFDerivAt.comp_hasDerivAt 0 hx
  have hs : (fun _ : T => (1:ℝ)) = ∑ i : T, Pi.single i 1 := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ i ∈ T, deriv E (u-v i) * Dd (jmp b i) F (avg E v b u) =
      deriv (fun t : ℝ => F (avg E v b (u-t))) 0 := by
    have hm := hd.deriv
    simp only [Function.comp_def, he] at hm
    rw [hm, hs, map_sum, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hg.pd_eq_fderiv le_rfl j.2 v (x 0)
    rw [hw] at hj
    exact ((eval_cut hF hb hE v j u).deriv).symm.trans hj
  rw [hsum]
  have hy : ContDiff ℝ ∞ (fun t => F (avg E v b t)) :=
    eval_smooth hF hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id
  have h := ((hy.differentiable (by simp)) (u-0)).hasDerivAt
  simpa [Function.comp_def] using (h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub u)).deriv

omit [Group H] in
theorem eval_deriv (hF : Sm F) (hb : Tame b) (hE : ContDiff ℝ ∞ E)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (a : Axis) (v : Path) (u : ℝ) :
    Has a (fun v u => F (avg E v b u)) v u
      (∑ i ∈ T, coeff E [a] i v u * Dd (jmp b i) F (avg E v b u)) := by
  cases a with
  | none =>
    have h : ContDiff ℝ ∞ (fun t => F (avg E v b t)) :=
      eval_smooth hF hb hE (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id
    simp only [coeff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      slope,List.length_cons,List.length_nil,zero_add,iteratedDeriv_one,one_mul,neg_mul,
      Finset.sum_neg_distrib,eval_time hF hb hE v u T hT,neg_neg]
    exact ((h.differentiable (by simp)) u).hasDerivAt
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp only [coeff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        slope,List.length_cons,List.length_nil,zero_add,iteratedDeriv_one,ite_true,neg_neg,one_mul]
      exact eval_cut hF hb hE v i u
    · intro j _ hj
      simp [coeff,slope,hj]
    · intro hi
      have he : b i = b (i+1) := by by_contra h; exact hi (hT i h)
      simp [jmp_eq_zero he,Dd]

end Bost.An.Cn.Var
