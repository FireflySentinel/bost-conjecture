module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

noncomputable section
open scoped ContDiff

namespace Bost.LocallyCompact

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iteratedFDeriv_linear_eq_zero (L : F →L[ℝ] V) {j : ℕ} (hj : 2 ≤ j) (y : F) :
    iteratedFDeriv ℝ j L y = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hconst (r : ℕ) : iteratedFDeriv ℝ (r+2) L = 0 := by
    induction r with
    | zero =>
      have h : iteratedFDeriv ℝ 1 L = fun _ => (continuousMultilinearCurryFin1 ℝ F V).symm L := by
        apply funext
        intro z
        ext u
        simp [iteratedFDeriv_one_apply]
      rw [show 0+2 = 1+1 from rfl,iteratedFDeriv_succ_eq_comp_left,h]
      funext z
      simp
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => F) V).symm.toLinearEquiv.map_zero
    | succ r h =>
      rw [show r+1+2 = r+2+1 by omega,iteratedFDeriv_succ_eq_comp_left,h]
      funext z
      simp
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+2+1) => F) V).symm.toLinearEquiv.map_zero
  rw [show 2+r = r+2 by omega,hconst,Pi.zero_apply]

private theorem orderedPart_lesser {m : ℕ} (c : OrderedFinpartition m) (hc : 1 < c.length) (i : Fin c.length) :
    c.partSize i < m := by
  have hsum : (∑ j, c.partSize j) = m := by
    simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))
  by_contra! h
  have hjoin : ∃ j : Fin c.length, j ≠ i := by
    by_contra! hall
    have hh : Subsingleton (Fin c.length) := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have hh' := Fintype.card_le_one_iff_subsingleton.mpr hh
    exact (not_le.mpr hc) (by simpa using hh')
  obtain ⟨j,hj⟩ := hjoin
  have hle : c.partSize i+c.partSize j ≤ m := by
    have he := Finset.sum_le_sum_of_subset_of_nonneg (f := c.partSize)
      (Finset.subset_univ ({i,j} : Finset (Fin c.length))) (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair hj.symm,hsum] at he
  have := c.partSize_pos j
  omega

theorem norm_iteratedFDeriv_comp_remainder_le {g : F → V} {f : E → F} {x : E} {m : ℕ}
    (hm : 1 ≤ m) (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x)
    {Cg D : ℝ} (hCg : 0 ≤ Cg) (hD : 0 ≤ D)
    (houter : ∀ j, 2 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ Cg)
    (hinner : ∀ j, 1 ≤ j → j < m → ‖iteratedFDeriv ℝ j f x‖ ≤ D^j) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x - (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ m f x)‖ ≤
      Fintype.card (OrderedFinpartition m)*Cg*D^m := by
  let L := fderiv ℝ g (f x)
  let g₀ := fun y => g y - L y
  have hg₀ : ContDiffAt ℝ ∞ g₀ (f x) := hg.sub L.contDiff.contDiffAt
  have hzero : iteratedFDeriv ℝ 1 g₀ (f x) = 0 := by
    ext u
    rw [iteratedFDeriv_one_apply,zero_apply]
    change fderiv ℝ (g - ⇑L) (f x) (u 0) = 0
    rw [fderiv_sub (hg.differentiableAt (by simp)) L.differentiableAt]
    rw [ContinuousLinearMap.fderiv,show fderiv ℝ g (f x) = L from rfl,sub_self]
    rfl
  have hhigh (j : ℕ) (hj : 2 ≤ j) : iteratedFDeriv ℝ j g₀ (f x) = iteratedFDeriv ℝ j g (f x) := by
    have h := iteratedFDeriv_sub_apply (hg.of_le (by simp : (j:ℕ∞ω) ≤ ∞))
      (L.contDiff.contDiffAt)
    rw [iteratedFDeriv_linear_eq_zero L hj,sub_zero] at h
    exact h
  have hdiff : iteratedFDeriv ℝ m (g ∘ f) x - L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) =
      iteratedFDeriv ℝ m (g₀ ∘ f) x := by
    rw [← L.iteratedFDeriv_comp_left (hf.of_le (by simp : (m:ℕ∞ω) ≤ ∞)) le_rfl]
    exact (iteratedFDeriv_sub_apply ((hg.comp x hf).of_le (by simp : (m:ℕ∞ω) ≤ ∞))
      ((L.contDiff.contDiffAt.comp x hf).of_le (by simp : (m:ℕ∞ω) ≤ ∞))).symm
  rw [hdiff,iteratedFDeriv_comp hg₀ hf (by simp),FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Cg*D^m) ?_).trans_eq ?_)
  · intro c _
    have hp := c.length_pos hm
    have hc := c.norm_compAlongOrderedFinpartition_le (iteratedFDeriv ℝ c.length g₀ (f x))
      (fun i => iteratedFDeriv ℝ (c.partSize i) f x)
    refine hc.trans ?_
    by_cases h : c.length = 1
    · have hz : ‖iteratedFDeriv ℝ c.length g₀ (f x)‖ = 0 := by rw [h,hzero,norm_zero]
      rw [hz,zero_mul]
      positivity
    · have hc' : 1 < c.length := by omega
      have hprod : (∏ i, D^(c.partSize i)) = D^m := by
        refine (Finset.prod_pow_eq_pow_sum _ _ _).trans (congrArg (D^·) ?_)
        simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))
      refine mul_le_mul (by rw [hhigh _ hc']; exact houter _ hc' c.length_le) ?_ (by positivity) hCg
      rw [← hprod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        hinner _ (c.partSize_pos i) (orderedPart_lesser c hc' i)
  · simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_assoc]

end Bost.LocallyCompact
