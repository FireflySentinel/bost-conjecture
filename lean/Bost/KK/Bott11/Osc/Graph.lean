module

public import Bost.KK.Bott11.Osc.Table

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology
open ContinuousLinearMap MeasureTheory Filter Bost.Amenable

namespace Bost.KK.Bott11.Osc

def amplitude (α : Level) : ℝ := (Real.sqrt 2)⁻¹ * twist α

theorem basis_component (i : Index) (a b : Fin 2) :
    ⇑(basis i a b) =ᵐ[volume] fun x => amplitude i.1 * tableFun i.2 i.1 a b x := by
  rw [basis_apply]
  change ⇑((twist i.1 * spinCoeff i.2 a b) • hermiteLp i.1) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (twist i.1 * spinCoeff i.2 a b) (hermiteLp i.1),
    hermiteLp_ae i.1] with x h h'
  rw [h, Pi.smul_apply, h', smul_eq_mul]
  change _ = (Real.sqrt 2)⁻¹ * twist i.1 * (spinTable i.2 a b * hermD i.1 x)
  rw [spinCoeff]
  ring

theorem good_basis (i : Index) : Good (basis i, diracBasis i) := by
  obtain ⟨α, s⟩ := i
  let p (a b : Fin 2) : Plane.Euc → ℝ := amplitude α • tableFun s α a b
  have hT (a b : Fin 2) : tableFun s α a b ∈ Sp := Sp.smul_mem _ (hermD_mem α)
  have hp (a b : Fin 2) : p a b ∈ Sp := Sp.smul_mem _ (hT a b)
  refine ⟨p 0 0, hp 0 0, p 0 1, hp 0 1, p 1 0, hp 1 0, p 1 1, hp 1 1, fun a b => ?_,
    fun a b => ?_⟩
  · refine (basis_component (α, s) a b).trans (Eventually.of_forall fun x => ?_)
    fin_cases a <;> fin_cases b <;> rfl
  · have hsum : (diracBasis (α, s)) a b =
        unitWeight 0 (α, s) • basis (flipFun 0 (α, s)) a b +
          unitWeight 1 (α, s) • basis (flipFun 1 (α, s)) a b := rfl
    rw [hsum]
    filter_upwards [Lp.coeFn_add (unitWeight 0 (α, s) • basis (flipFun 0 (α, s)) a b)
        (unitWeight 1 (α, s) • basis (flipFun 1 (α, s)) a b),
      Lp.coeFn_smul (unitWeight 0 (α, s)) (basis (flipFun 0 (α, s)) a b),
      Lp.coeFn_smul (unitWeight 1 (α, s)) (basis (flipFun 1 (α, s)) a b),
      basis_component (flipFun 0 (α, s)) a b, basis_component (flipFun 1 (α, s)) a b]
      with x h h0 h1 b0 b1
    rw [h, Pi.add_apply, h0, h1, Pi.smul_apply, Pi.smul_apply, b0, b1, smul_eq_mul, smul_eq_mul]
    have hlin : diracFun (p 0 0) (p 0 1) (p 1 0) (p 1 1) a b x = amplitude α *
        diracFun (tableFun s α 0 0) (tableFun s α 0 1) (tableFun s α 1 0) (tableFun s α 1 1)
          a b x := by
      have hd (a b j : Fin 2) (y : Plane.Euc) :
          dF j (p a b) y = amplitude α * dF j (tableFun s α a b) y := dF_smul _ (hT a b) j y
      have hmd (a b j : Fin 2) : mirF (dF j (p a b)) x =
          amplitude α * mirF (dF j (tableFun s α a b)) x := hd a b j _
      have hm (a b : Fin 2) : mirF (p a b) x = amplitude α * mirF (tableFun s α a b) x := rfl
      have hv (a b : Fin 2) : p a b x = amplitude α * tableFun s α a b x := rfl
      fin_cases a <;> fin_cases b <;>
        simp only [diracFun, hmd, hm, hv, hd, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
    rw [hlin, ← table_identity]
    have f0 := first_term s α a b x
    have f1 := second_term s α a b x
    change unitWeight 0 (α, s) * ((Real.sqrt 2)⁻¹ * twist (flipFun 0 (α, s)).1 *
          (spinTable (flipFun 0 (α, s)).2 a b * hermD (flipFun 0 (α, s)).1 x)) +
        unitWeight 1 (α, s) * ((Real.sqrt 2)⁻¹ * twist (flipFun 1 (α, s)).1 *
          (spinTable (flipFun 1 (α, s)).2 a b * hermD (flipFun 1 (α, s)).1 x)) =
      (Real.sqrt 2)⁻¹ * twist α * (termZero s α a b x + termOne s α a b x)
    linear_combination (Real.sqrt 2)⁻¹ * f0 + (Real.sqrt 2)⁻¹ * f1

theorem good_of_mem {z : HZ × HZ} (hz : z ∈ coreGraph) : Good z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact good_basis i
  | zero => exact good_zero
  | add z w _ _ hz hw => exact good_add hz hw
  | smul c z _ hz => exact good_smul c hz

def reMul : Plane.Euc →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => x 0 * weight x)
    ((continuous_coord 0).mul continuous_weight) 1
    (fun x => by rw [Real.norm_eq_abs]; exact abs_coord_weight_le 0 x)

def imMul : Plane.Euc →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => x 1 * weight x)
    ((continuous_coord 1).mul continuous_weight) 1
    (fun x => by rw [Real.norm_eq_abs]; exact abs_coord_weight_le 1 x)

theorem rep_reflection_ae (f g : Plane.Euc →ᵇ ℝ) (ε : ℝ) (y : Plane.HS ℝ) (b : Fin 2)
    (U : Plane.Euc → ℝ) (h : ⇑(y b) =ᵐ[volume] U) :
    ⇑((Plane.rep ℝ f + ε • (Plane.rep ℝ g * Plane.reflection ℝ)) y b) =ᵐ[volume]
      fun x => f x * U x + ε * (g x * mirF U x) := by
  have hr : Plane.reflection ℝ y b = Plane.reflect ℝ (y b) := by
    rw [Plane.reflection]
    exact Plane.tensorMat_one_apply ℝ _ y b
  have e : (Plane.rep ℝ f + ε • (Plane.rep ℝ g * Plane.reflection ℝ)) y b =
      Plane.mulOp f (y b) + ε • Plane.mulOp g (Plane.reflect ℝ (y b)) := by
    change Plane.rep ℝ f y b + ε • Plane.rep ℝ g (Plane.reflection ℝ y) b = _
    rw [Plane.rep_apply, Plane.rep_apply, hr]
  have hU : ⇑(y b) ∘ Plane.mirror =ᵐ[volume] U ∘ Plane.mirror :=
    Plane.mirror_measurePreserving.quasiMeasurePreserving.ae_eq_comp h
  rw [e]
  filter_upwards [Lp.coeFn_add (Plane.mulOp f (y b)) (ε • Plane.mulOp g (Plane.reflect ℝ (y b))),
    Lp.coeFn_smul ε (Plane.mulOp g (Plane.reflect ℝ (y b))), Plane.mulOp_ae f (y b),
    Plane.mulOp_ae g (Plane.reflect ℝ (y b)), Plane.reflect_ae ℝ (y b), h, hU]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, smul_eq_mul]
  exact congrArg (fun t => f x * U x + ε * (g x * t)) h7

def clifford : HZ →L[ℝ] HZ :=
  BottDirac.opMatrix ![![0, Plane.rep ℝ reMul + Plane.rep ℝ imMul * Plane.reflection ℝ],
    ![Plane.rep ℝ reMul - Plane.rep ℝ imMul * Plane.reflection ℝ, 0]]

theorem clifford_zero (y : HZ) : clifford y 0 =
    (Plane.rep ℝ reMul + (1 : ℝ) • (Plane.rep ℝ imMul * Plane.reflection ℝ)) (y 1) := by
  rw [one_smul, clifford, BottDirac.opMatrix_apply, Fin.sum_univ_two]
  simp

theorem clifford_one (y : HZ) : clifford y 1 =
    (Plane.rep ℝ reMul + (-1 : ℝ) • (Plane.rep ℝ imMul * Plane.reflection ℝ)) (y 0) := by
  rw [clifford, BottDirac.opMatrix_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem star_rep (f : Plane.Euc →ᵇ ℝ) : star (Plane.rep ℝ f) = Plane.rep ℝ f := by
  have h := map_star (Plane.repHom ℝ) f
  rw [show star f = f from by
    ext x
    rfl] at h
  exact h.symm

theorem star_rep_reflection :
    star (Plane.rep ℝ imMul * Plane.reflection ℝ) =
      -(Plane.rep ℝ imMul * Plane.reflection ℝ) := by
  have hr : star (Plane.reflection ℝ) = Plane.reflection ℝ := by
    rw [Plane.reflection, Plane.tensorMat_star, star_one, Plane.reflect_star]
  have hm : Plane.mirrored ℝ imMul = -imMul := by
    ext x
    change Plane.mirror x 1 * weight (Plane.mirror x) = -(x 1 * weight x)
    rw [Plane.mirror_one, weight_mirror, neg_mul]
  have h : Plane.reflect ℝ * Plane.mulOp imMul = -(Plane.mulOp imMul * Plane.reflect ℝ) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Plane.reflect ℝ (Plane.mulOp imMul x) = -(Plane.mulOp imMul (Plane.reflect ℝ x))
    rw [Plane.reflect_mulOp, hm,
      show Plane.mulOp (-imMul) = -Plane.mulOp (𝕜 := ℝ) imMul from
        map_neg Plane.mulOpCLM imMul]
    rfl
  rw [star_mul, hr, star_rep, Plane.reflection, Plane.rep, Plane.tensorMat_mul,
    Plane.tensorMat_mul, one_mul, h]
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun a => ?_
  change Plane.tensorMat ℝ 1 (-(Plane.mulOp imMul * Plane.reflect ℝ)) x a =
    -(Plane.tensorMat ℝ 1 (Plane.mulOp imMul * Plane.reflect ℝ) x a)
  rw [Plane.tensorMat_one_apply, Plane.tensorMat_one_apply]
  rfl

theorem clifford_star : star clifford = clifford := by
  have h1 : star (Plane.rep ℝ reMul + Plane.rep ℝ imMul * Plane.reflection ℝ) =
      Plane.rep ℝ reMul - Plane.rep ℝ imMul * Plane.reflection ℝ := by
    rw [star_eq_adjoint, map_add, ← star_eq_adjoint, ← star_eq_adjoint, star_rep,
      star_rep_reflection, ← sub_eq_add_neg]
  have h2 : star (Plane.rep ℝ reMul - Plane.rep ℝ imMul * Plane.reflection ℝ) =
      Plane.rep ℝ reMul + Plane.rep ℝ imMul * Plane.reflection ℝ := by
    rw [star_eq_adjoint, map_sub, ← star_eq_adjoint, ← star_eq_adjoint, star_rep,
      star_rep_reflection, sub_neg_eq_add]
  rw [clifford, BottDirac.opMatrix_star]
  refine congrArg _ (funext fun a => funext fun b => ?_)
  fin_cases a <;> fin_cases b
  · exact star_zero _
  · exact h2
  · exact h1
  · exact star_zero _

def normSum (p q r s : Plane.Euc → ℝ) : ℝ :=
  (∫ x, p x ^ 2) + (∫ x, q x ^ 2) + (∫ x, r x ^ 2) + (∫ x, s x ^ 2)

theorem norm_sq_of_ae (f : Plane.EucL2 ℝ) (U : Plane.Euc → ℝ) (h : ⇑f =ᵐ[volume] U) :
    ‖f‖ ^ 2 = ∫ x, U x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, pow_two]

theorem weak_clifford {z : HZ × HZ} (hz : Good z) :
    -4 * ‖z.1‖ ^ 2 ≤ 2 * ⟪z.2, clifford z.1⟫_ℝ := by
  obtain ⟨p, hp, q, hq, r, hr, s, hs, h1, h2⟩ := hz
  let V : Fin 2 → Fin 2 → Plane.Euc → ℝ :=
    ![![fun x => weight x * (x 0 * r x + x 1 * mirF r x),
        fun x => weight x * (x 0 * s x + x 1 * mirF s x)],
      ![fun x => weight x * (x 0 * p x - x 1 * mirF p x),
        fun x => weight x * (x 0 * q x - x 1 * mirF q x)]]
  have hV (a b : Fin 2) : ⇑(clifford z.1 a b) =ᵐ[volume] V a b := by
    fin_cases a
    · change ⇑(clifford z.1 0 b) =ᵐ[volume] V 0 b
      rw [clifford_zero]
      refine (rep_reflection_ae reMul imMul 1 (z.1 1) b _ (h1 1 b)).trans
        (Eventually.of_forall fun x => ?_)
      fin_cases b
      all_goals
        simp [V, reMul, imMul, mirF]
        ring
    · change ⇑(clifford z.1 1 b) =ᵐ[volume] V 1 b
      rw [clifford_one]
      refine (rep_reflection_ae reMul imMul (-1) (z.1 0) b _ (h1 0 b)).trans
        (Eventually.of_forall fun x => ?_)
      fin_cases b
      all_goals
        simp [V, reMul, imMul, mirF]
        ring
  have hn : ‖z.1‖ ^ 2 = normSum p q r s := by
    rw [← real_inner_self_eq_norm_sq, inner_HZ]
    simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_two]
    rw [norm_sq_of_ae _ _ (h1 0 0), norm_sq_of_ae _ _ (h1 0 1), norm_sq_of_ae _ _ (h1 1 0),
      norm_sq_of_ae _ _ (h1 1 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, normSum]
    ring
  have hi (a b : Fin 2) : ⟪z.2 a b, clifford z.1 a b⟫_ℝ =
      ∫ x, diracFun p q r s a b x * V a b x ∧
      Integrable (fun x => diracFun p q r s a b x * V a b x) := by
    have e : (fun x => ⟪z.2 a b x, clifford z.1 a b x⟫_ℝ) =ᵐ[volume]
        fun x => diracFun p q r s a b x * V a b x := by
      filter_upwards [h2 a b, hV a b] with x hx hy
      rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
    exact ⟨(MeasureTheory.L2.inner_def _ _).trans (integral_congr_ae e),
      (MeasureTheory.L2.integrable_inner (z.2 a b) (clifford z.1 a b)).congr e⟩
  have hc := cross_lower hp hq hr hs
  have key : ∫ x, weight x * cross p q r s x ≤ ⟪z.2, clifford z.1⟫_ℝ := by
    let F (a b : Fin 2) (x : Plane.Euc) : ℝ := diracFun p q r s a b x * V a b x
    have hF (a b : Fin 2) : Integrable (F a b) := (hi a b).2
    have h01 : Integrable (fun x => F 0 0 x + F 0 1 x) := (hF 0 0).add (hF 0 1)
    have h23 : Integrable (fun x => F 1 0 x + F 1 1 x) := (hF 1 0).add (hF 1 1)
    have h4 : Integrable (fun x => F 0 0 x + F 0 1 x + (F 1 0 x + F 1 1 x)) := h01.add h23
    have e : ⟪z.2, clifford z.1⟫_ℝ = ∫ x, (F 0 0 x + F 0 1 x + (F 1 0 x + F 1 1 x)) := by
      rw [integral_add h01 h23, integral_add (hF 0 0) (hF 0 1), integral_add (hF 1 0) (hF 1 1),
        inner_HZ]
      simp only [Fin.sum_univ_two]
      rw [(hi 0 0).1, (hi 0 1).1, (hi 1 0).1, (hi 1 1).1]
    rw [e]
    refine integral_mono hc.1 h4 fun x => ?_
    change weight x * cross p q r s x ≤
      diracFun p q r s 0 0 x * V 0 0 x + diracFun p q r s 0 1 x * V 0 1 x +
        (diracFun p q r s 1 0 x * V 1 0 x + diracFun p q r s 1 1 x * V 1 1 x)
    simp only [diracFun, V, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hw := weight_nonneg x
    nlinarith [mul_nonneg hw (sq_nonneg (x 0 * r x + x 1 * mirF r x)),
      mul_nonneg hw (sq_nonneg (x 0 * s x + x 1 * mirF s x)),
      mul_nonneg hw (sq_nonneg (x 0 * p x - x 1 * mirF p x)),
      mul_nonneg hw (sq_nonneg (x 0 * q x - x 1 * mirF q x))]
  have hlow := hc.2
  rw [hn]
  unfold normSum
  linarith

theorem weak_closure {z : HZ × HZ} (hz : z ∈ closure (coreGraph : Set (HZ × HZ))) :
    -4 * ‖z.1‖ ^ 2 ≤ 2 * ⟪z.2, clifford z.1⟫_ℝ := by
  have hc : IsClosed {z : HZ × HZ | -4 * ‖z.1‖ ^ 2 ≤ 2 * ⟪z.2, clifford z.1⟫_ℝ} :=
    isClosed_le (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2))
      (continuous_const.mul (continuous_snd.inner (clifford.continuous.comp continuous_fst)))
  exact closure_minimal (fun z h => weak_clifford (good_of_mem h)) hc hz

theorem mem_closure_of_basis (A B : HZ →L[ℝ] HZ)
    (h : ∀ i, (A (basis i), B (basis i)) ∈ coreGraph) (x : HZ) :
    (A x, B x) ∈ closure (coreGraph : Set (HZ × HZ)) := by
  have hspan : Submodule.span ℝ (Set.range basis) ≤
      coreGraph.topologicalClosure.comap (A.prod B).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact coreGraph.le_topologicalClosure (h i)
  have hc : IsClosed ((fun x => (A x, B x)) ⁻¹' (coreGraph.topologicalClosure : Set (HZ × HZ))) :=
    coreGraph.isClosed_topologicalClosure.preimage (A.continuous.prodMk B.continuous)
  have hx : x ∈ closure (Submodule.span ℝ (Set.range basis) : Set HZ) := by
    rw [← Submodule.topologicalClosure_coe, basis_dense]
    exact Set.mem_univ x
  have := closure_minimal (s := (Submodule.span ℝ (Set.range basis) : Set HZ)) (fun y hy => hspan hy)
    hc hx
  exact this

theorem resolvent_basis (a : ℝ) (ha : 0 < a) (i : Index) :
    resolvent a ha (basis i) = (a ^ 2 + energy i)⁻¹ • basis i := by
  rw [resolvent, diag, shift_basis basis id (fun _ => rfl)]
  rfl

theorem resolventD_basis (a : ℝ) (ha : 0 < a) (i : Index) :
    resolventD a ha (basis i) = (a ^ 2 + energy i)⁻¹ • diracBasis i :=
  ladder_basis_dirac _ i

theorem denom_ne (a : ℝ) (ha : 0 < a) (i : Index) : a ^ 2 + energy i ≠ 0 := by
  have := energy_nonneg i
  positivity

theorem dirac_second (i : Index) :
    ∑ j : Fin 2, unitWeight j i • diracBasis (flipFun j i) = energy i • basis i := by
  let g := resolventProfile 1 one_pos
  have hg : g.toFun (energy i) ≠ 0 := inv_ne_zero (denom_ne 1 one_pos i)
  have h1 (j : Fin 2) : ladder g (basis (flipFun j i)) =
      g.toFun (energy i) • diracBasis (flipFun j i) := by
    rw [ladder_basis_dirac, energy_flip]
  have h2 : ladder g (ladder g (basis i)) = (energy i * g.toFun (energy i) ^ 2) • basis i := by
    refine repr_ext basis fun k => ?_
    rw [repr_ladder_ladder, map_smul]
    change _ = (energy i * g.toFun (energy i) ^ 2) * basis.repr (basis i) k
    rw [basis.repr_self]
    by_cases h : k = i
    · subst h
      rfl
    · rw [lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]
  have h3 : ladder g (diracBasis i) =
      g.toFun (energy i) • ∑ j : Fin 2, unitWeight j i • diracBasis (flipFun j i) := by
    rw [diracBasis, map_add, map_smul, map_smul, h1, h1, Fin.sum_univ_two, smul_add,
      smul_comm (unitWeight 0 i), smul_comm (unitWeight 1 i)]
  rw [ladder_basis_dirac g i, map_smul, h3, smul_smul] at h2
  have h4 : (g.toFun (energy i) * g.toFun (energy i)) •
      (∑ j : Fin 2, unitWeight j i • diracBasis (flipFun j i)) =
      (g.toFun (energy i) * g.toFun (energy i)) • (energy i • basis i) := by
    rw [h2, smul_smul]
    congr 1
    ring
  exact smul_right_injective HZ (mul_ne_zero hg hg) h4

theorem resolvent_mem (a : ℝ) (ha : 0 < a) (x : HZ) :
    (resolvent a ha x, resolventD a ha x) ∈ closure (coreGraph : Set (HZ × HZ)) := by
  refine mem_closure_of_basis _ _ (fun i => ?_) x
  rw [resolvent_basis, resolventD_basis]
  exact coreGraph.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

theorem resolventD_mem (a : ℝ) (ha : 0 < a) (x : HZ) :
    (resolventD a ha x, x - (a ^ 2) • resolvent a ha x) ∈
      closure (coreGraph : Set (HZ × HZ)) := by
  refine mem_closure_of_basis (resolventD a ha)
    ((1 : HZ →L[ℝ] HZ) - (a ^ 2) • resolvent a ha) (fun i => ?_) x
  have h : ((1 : HZ →L[ℝ] HZ) - (a ^ 2) • resolvent a ha) (basis i) =
      (a ^ 2 + energy i)⁻¹ • (energy i • basis i) := by
    change basis i - (a ^ 2) • resolvent a ha (basis i) = _
    rw [resolvent_basis, smul_smul, smul_smul]
    have e : (a ^ 2 + energy i)⁻¹ * energy i = 1 - a ^ 2 * (a ^ 2 + energy i)⁻¹ := by
      have := denom_ne a ha i
      field_simp
      ring
    rw [e, sub_smul, one_smul]
  rw [h, resolventD_basis, ← dirac_second]
  have e : ((a ^ 2 + energy i)⁻¹ • diracBasis i,
      (a ^ 2 + energy i)⁻¹ • ∑ j : Fin 2, unitWeight j i • diracBasis (flipFun j i)) =
      (a ^ 2 + energy i)⁻¹ • ∑ j : Fin 2,
        unitWeight j i • (basis (flipFun j i), diracBasis (flipFun j i)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  rw [e]
  exact coreGraph.smul_mem _ (Submodule.sum_mem _ fun j _ =>
    coreGraph.smul_mem _ (Submodule.subset_span ⟨flipFun j i, rfl⟩))

theorem resolvent_star (a : ℝ) (ha : 0 < a) : IsSelfAdjoint (resolvent a ha) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  exact shift_selfAdjoint basis id (fun _ => rfl) _ _ _ _ (fun _ => rfl)

theorem resolventD_star (a : ℝ) (ha : 0 < a) : IsSelfAdjoint (resolventD a ha) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  exact ladder_selfAdjoint (resolventProfile a ha)

theorem resolvent_square (a : ℝ) (ha : 0 < a) :
    (a ^ 2) • (resolvent a ha * resolvent a ha) + resolventD a ha * resolventD a ha =
      resolvent a ha := by
  refine ContinuousLinearMap.ext fun x => repr_ext basis fun i => ?_
  have h : basis.repr (((a ^ 2) • (resolvent a ha * resolvent a ha) +
        resolventD a ha * resolventD a ha) x) i =
      a ^ 2 * basis.repr (resolvent a ha (resolvent a ha x)) i +
        basis.repr (resolventD a ha (resolventD a ha x)) i := by
    change basis.repr ((a ^ 2) • resolvent a ha (resolvent a ha x) +
      resolventD a ha (resolventD a ha x)) i = _
    rw [map_add, map_smul]
    rfl
  rw [h, resolventD, repr_ladder_ladder, repr_resolvent, repr_resolvent]
  change a ^ 2 * ((a ^ 2 + energy i)⁻¹ * ((a ^ 2 + energy i)⁻¹ * basis.repr x i)) +
    (energy i * ((a ^ 2 + energy i)⁻¹) ^ 2) * basis.repr x i =
      (a ^ 2 + energy i)⁻¹ * basis.repr x i
  have := denom_ne a ha i
  field_simp

end Bost.KK.Bott11.Osc
