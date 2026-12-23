module

public import Bost.Lafforgue.Geometry.DExp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open Filter Topology

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conj_conj {O : Matrix ι ι ℝ} (h2 : O * Oᵀ = 1) (W : Matrix ι ι ℝ) :
    O * (Oᵀ * W * O) * Oᵀ = W := by
  rw [show O * (Oᵀ * W * O) * Oᵀ = (O * Oᵀ) * W * (O * Oᵀ) by simp only [Matrix.mul_assoc], h2,
    Matrix.one_mul, Matrix.mul_one]

theorem exp_conj_orth {O : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1)
    (X : Matrix ι ι ℝ) : NormedSpace.exp (O * X * Oᵀ) = O * NormedSpace.exp X * Oᵀ := by
  have hU : IsUnit O := ⟨⟨O, Oᵀ, h2, h1⟩, rfl⟩
  have hinv : O⁻¹ = Oᵀ := Matrix.inv_eq_right_inv h2
  rw [← hinv, Matrix.exp_conj _ _ hU]

omit [DecidableEq ι] in
theorem transpose_conj {O X : Matrix ι ι ℝ} (hX : Xᵀ = X) : (O * X * Oᵀ)ᵀ = O * X * Oᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]

theorem logm_conj_orth {O p : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1) (hp : IsPosM p) :
    logm (O * p * Oᵀ) = O * logm p * Oᵀ := by
  conv_lhs => rw [← exp_logm hp]
  rw [← exp_conj_orth h1 h2, logm_exp (transpose_conj (logm_transpose p))]

theorem isPosM_iff_posDef {p : Matrix ι ι ℝ} : IsPosM p ↔ p.PosDef := by
  constructor
  · rintro ⟨hs, hpos⟩
    have hH := isHermitian_of_transpose hs
    exact hH.posDef_iff_eigenvalues_pos.mpr fun i => hpos _ (hH.eigenvalues_mem_spectrum_real i)
  · intro hp
    refine ⟨?_, fun x hx => ?_⟩
    · have := hp.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    · rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp.eigenvalues_pos i

theorem IsPosM.congr {p : Matrix ι ι ℝ} (hp : IsPosM p) {g : Matrix ι ι ℝ} (hg : IsUnit g) :
    IsPosM (g * p * gᵀ) := by
  rw [isPosM_iff_posDef] at hp ⊢
  obtain ⟨g', hg'⟩ := hg.exists_right_inv
  have := hp.mul_mul_conjTranspose_same (B := g) fun x y hxy => by
    have := congrArg (fun v => v ᵥ* g') hxy
    simpa only [Matrix.vecMul_vecMul, hg', Matrix.vecMul_one] using this
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem isPosM_mul_transpose {g : Matrix ι ι ℝ} (hg : IsUnit g) : IsPosM (g * gᵀ) := by
  have := (isPosM_exp (A := (0 : Matrix ι ι ℝ)) Matrix.transpose_zero).congr hg
  rwa [NormedSpace.exp_zero, Matrix.mul_one] at this

theorem isUnit_exp (X : Matrix ι ι ℝ) : IsUnit (NormedSpace.exp X) :=
  ⟨⟨NormedSpace.exp X, NormedSpace.exp (-X), by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero], by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
      NormedSpace.exp_zero]⟩, rfl⟩

theorem dd_pos (a b : ℝ) : 0 < dd a b := by
  unfold dd
  split_ifs with h
  · exact Real.exp_pos a
  · rcases lt_or_gt_of_ne h with h | h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr h)) (sub_neg.mpr h)
    · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr h)) (sub_pos.mpr h)

theorem dexp_spectral {O : Matrix ι ι ℝ} {μ : ι → ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1)
    (W : Matrix ι ι ℝ) : dexp (O * Matrix.diagonal μ * Oᵀ) W =
      O * Matrix.of (fun k l => dd (μ k) (μ l) * (Oᵀ * W * O) k l) * Oᵀ := by
  have := dexp_conj h2 h1 (Matrix.diagonal μ) (Oᵀ * W * O)
  rw [conj_conj h2] at this
  rw [this, dexp_diagonal]

theorem dexp_eq_zero {A W : Matrix ι ι ℝ} (hA : Aᵀ = A) (h : dexp A W = 0) : W = 0 := by
  obtain ⟨O, μ, h1, h2, hAO, -⟩ := eq_orthogonal_diag hA
  rw [hAO, dexp_spectral h1 h2] at h
  set D := Matrix.of (fun k l => dd (μ k) (μ l) * (Oᵀ * W * O) k l) with hD
  have h' : D = 0 := by
    have : Oᵀ * (O * D * Oᵀ) * O = Oᵀ * 0 * O := by rw [h]
    rwa [Matrix.mul_zero, Matrix.zero_mul,
      show Oᵀ * (O * D * Oᵀ) * O = (Oᵀ * O) * D * (Oᵀ * O) by simp only [Matrix.mul_assoc], h1,
      Matrix.one_mul, Matrix.mul_one] at this
  have hW : Oᵀ * W * O = 0 := by
    ext k l
    have := congrArg (fun X : Matrix ι ι ℝ => X k l) h'
    simp only [hD, Matrix.of_apply, Matrix.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (dd_pos _ _).ne'
    · exact h
  rw [← conj_conj h2 W, hW, Matrix.mul_zero, Matrix.zero_mul]

theorem dexp_zero (W : Matrix ι ι ℝ) : dexp 0 W = W := by
  rw [dexp_of_commute (Commute.zero_left W), NormedSpace.exp_zero, Matrix.one_mul]

theorem contDiff_matexp {n : WithTop ℕ∞} :
    ContDiff ℝ n (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
  AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x

def symSub (ι : Type*) [Fintype ι] [DecidableEq ι] : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | Aᵀ = A}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add] at *
    rw [ha, hb]
  zero_mem' := Matrix.transpose_zero
  smul_mem' := fun c A hA => by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul] at *
    rw [hA]

abbrev SymM (ι : Type*) [Fintype ι] [DecidableEq ι] := ↥(symSub ι)

noncomputable def symProjL : Matrix ι ι ℝ →ₗ[ℝ] SymM ι where
  toFun X := ⟨(1 / 2 : ℝ) • (X + Xᵀ), by
    change ((1 / 2 : ℝ) • (X + Xᵀ))ᵀ = (1 / 2 : ℝ) • (X + Xᵀ)
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩
  map_add' X Y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Matrix.transpose_add, smul_add]
    abel
  map_smul' c X := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, Matrix.transpose_smul, RingHom.id_apply, smul_add]
    rw [smul_comm c (1 / 2 : ℝ) X, smul_comm c (1 / 2 : ℝ) Xᵀ]

noncomputable def symProj : Matrix ι ι ℝ →L[ℝ] SymM ι :=
  LinearMap.toContinuousLinearMap symProjL

theorem symProj_of_symm {X : Matrix ι ι ℝ} (hX : Xᵀ = X) : symProj X = ⟨X, hX⟩ := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (X + Xᵀ) = X
  rw [hX, ← two_smul ℝ X, smul_smul]
  norm_num

noncomputable def expS (A : SymM ι) : SymM ι := ⟨NormedSpace.exp A.1, exp_transpose_eq A.2⟩

noncomputable def logS (P : SymM ι) : SymM ι := ⟨logm P.1, logm_transpose _⟩

theorem logS_expS (A : SymM ι) : logS (expS A) = A := Subtype.ext (logm_exp A.2)

theorem expS_logS {P : SymM ι} (hP : IsPosM P.1) : expS (logS P) = P := Subtype.ext (exp_logm hP)

theorem expS_eq : (expS : SymM ι → SymM ι) =
    fun A => symProj (NormedSpace.exp ((symSub ι).subtypeL A)) := by
  funext A
  change expS A = symProj (NormedSpace.exp A.1)
  rw [symProj_of_symm (exp_transpose_eq A.2)]
  rfl

theorem contDiff_expS : ContDiff ℝ ⊤ (expS : SymM ι → SymM ι) := by
  rw [expS_eq]
  exact symProj.contDiff.comp (contDiff_matexp.comp (symSub ι).subtypeL.contDiff)

noncomputable def dexpS (A : SymM ι) : SymM ι →L[ℝ] SymM ι :=
  symProj.comp ((dexp A.1).comp (symSub ι).subtypeL)

theorem hasFDerivAt_expS (A : SymM ι) : HasFDerivAt expS (dexpS A) A := by
  rw [expS_eq]
  exact symProj.hasFDerivAt.comp A ((hasFDerivAt_exp A.1).comp A (symSub ι).subtypeL.hasFDerivAt)

theorem dexpS_apply (A W : SymM ι) : dexpS A W = ⟨dexp A.1 W.1, dexp_symm A.2 W.2⟩ :=
  symProj_of_symm (dexp_symm A.2 W.2)

theorem dexpS_injective (A : SymM ι) : Function.Injective (dexpS A) := by
  intro x y hxy
  have h : dexpS A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [dexpS_apply] at h
  have h2 := dexp_eq_zero A.2 (congrArg Subtype.val h)
  exact sub_eq_zero.mp (Subtype.ext h2)

noncomputable def dexpSE (A : SymM ι) : SymM ι ≃L[ℝ] SymM ι :=
  (LinearEquiv.ofInjectiveEndo (dexpS A).toLinearMap (dexpS_injective A)).toContinuousLinearEquiv

theorem dexpSE_coe (A : SymM ι) : (dexpSE A : SymM ι →L[ℝ] SymM ι) = dexpS A := by
  ext1 W
  rfl

theorem exists_localInverse (A : SymM ι) : ∃ g : SymM ι → SymM ι,
    ContDiffAt ℝ ⊤ g (expS A) ∧
    HasFDerivAt g ((dexpSE A).symm : SymM ι →L[ℝ] SymM ι) (expS A) ∧
    ∀ᶠ y in 𝓝 (expS A), expS (g y) = y := by
  have hcd : ContDiffAt ℝ ⊤ expS A := contDiff_expS.contDiffAt
  have hder : HasFDerivAt expS (dexpSE A : SymM ι →L[ℝ] SymM ι) A := by
    rw [dexpSE_coe]
    exact hasFDerivAt_expS A
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hcd.localInverse hder hn, hcd.to_localInverse hder hn,
    ((hcd.hasStrictFDerivAt' hder hn).to_localInverse).hasFDerivAt,
    (hcd.hasStrictFDerivAt' hder hn).eventually_right_inverse⟩

theorem logS_eventuallyEq {A : SymM ι} {g : SymM ι → SymM ι}
    (hg : ∀ᶠ y in 𝓝 (expS A), expS (g y) = y) : logS =ᶠ[𝓝 (expS A)] g :=
  hg.mono fun y hy => by rw [← hy, logS_expS, hy]

theorem contDiffAt_logS {P : SymM ι} (hP : IsPosM P.1) : ContDiffAt ℝ ⊤ logS P := by
  obtain ⟨g, hg, -, hev⟩ := exists_localInverse (logS P)
  have hEq := logS_eventuallyEq hev
  rw [expS_logS hP] at hg hEq
  exact hg.congr_of_eventuallyEq hEq

theorem isOpen_posS : IsOpen {P : SymM ι | IsPosM P.1} := by
  refine isOpen_iff_mem_nhds.mpr fun P hP => ?_
  obtain ⟨g, -, -, hev⟩ := exists_localInverse (logS P)
  rw [expS_logS hP] at hev
  exact hev.mono fun y hy => by
    rw [← hy]
    exact isPosM_exp (g y).2

theorem hasFDerivAt_logS_one : HasFDerivAt logS (ContinuousLinearMap.id ℝ (SymM ι))
    (expS (0 : SymM ι)) := by
  obtain ⟨g, -, hg, hev⟩ := exists_localInverse (0 : SymM ι)
  have hid : ((dexpSE (0 : SymM ι)).symm : SymM ι →L[ℝ] SymM ι) = ContinuousLinearMap.id ℝ _ := by
    ext1 W
    apply (dexpSE (0 : SymM ι)).injective
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.id_apply]
    change W = (dexpSE (0 : SymM ι) : SymM ι →L[ℝ] SymM ι) W
    rw [dexpSE_coe, dexpS_apply]
    exact Subtype.ext (dexp_zero W.1).symm
  rw [hid] at hg
  exact hg.congr_of_eventuallyEq (logS_eventuallyEq hev)

theorem expS_zero_val : (expS (0 : SymM ι)).1 = 1 := NormedSpace.exp_zero

theorem contDiffAt_logm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix ι ι ℝ} {x : E} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hs : ∀ y, (f y)ᵀ = f y) (hx : IsPosM (f x)) :
    ContDiffAt ℝ n (fun y => logm (f y)) x := by
  have e : (fun y => logm (f y)) =
      fun y => (symSub ι).subtypeL (logS (symProj (f y))) := by
    funext y
    rw [symProj_of_symm (hs y)]
    rfl
  rw [e]
  have h1 : ContDiffAt ℝ n (⇑symProj ∘ f) x := symProj.contDiff.contDiffAt.comp x hf
  have h2 : ContDiffAt ℝ n logS (symProj (f x)) := by
    rw [symProj_of_symm (hs x)]
    exact (contDiffAt_logS hx).of_le le_top
  have h3 : ContDiffAt ℝ n (logS ∘ (⇑symProj ∘ f)) x := h2.comp x h1
  have h4 : ContDiffAt ℝ n (⇑(symSub ι).subtypeL ∘ (logS ∘ (⇑symProj ∘ f))) x :=
    (symSub ι).subtypeL.contDiff.contDiffAt.comp x h3
  exact h4

theorem contDiff_logm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix ι ι ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hs : ∀ y, (f y)ᵀ = f y) (hx : ∀ y, IsPosM (f y)) :
    ContDiff ℝ n (fun y => logm (f y)) :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_logm_comp hf.contDiffAt hs (hx x)

theorem hasFDerivAt_logm_comp_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix ι ι ℝ} {f' : E →L[ℝ] Matrix ι ι ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hs : ∀ y, (f y)ᵀ = f y) (hx : f x = 1) :
    HasFDerivAt (fun y => logm (f y)) f' x := by
  have e : (fun y => logm (f y)) =
      fun y => (symSub ι).subtypeL (logS (symProj (f y))) := by
    funext y
    rw [symProj_of_symm (hs y)]
    rfl
  have hfx : symProj (f x) = expS (0 : SymM ι) := by
    rw [symProj_of_symm (hs x)]
    exact Subtype.ext (hx.trans expS_zero_val.symm)
  have h1 : HasFDerivAt (fun y => symProj (f y)) (symProj.comp f') x :=
    symProj.hasFDerivAt.comp x hf
  have h2 := hasFDerivAt_logS_one (ι := ι)
  rw [← hfx] at h2
  have h3 := (symSub ι).subtypeL.hasFDerivAt.comp x (h2.comp x h1)
  rw [e]
  have hT : f' = transposeCLM.comp f' := by
    have hf2 : HasFDerivAt (fun y => transposeCLM (f y)) (transposeCLM.comp f') x :=
      transposeCLM.hasFDerivAt.comp x hf
    have e2 : (fun y => transposeCLM (f y)) = f := funext fun y => (transposeCLM_apply _).trans (hs y)
    rw [e2] at hf2
    exact hf.unique hf2
  refine h3.congr_fderiv ?_
  ext1 w
  change ((symProj (f' w) : SymM ι) : Matrix ι ι ℝ) = f' w
  have hw : (f' w)ᵀ = f' w := by
    conv_rhs => rw [hT]
    rfl
  rw [symProj_of_symm hw]

theorem hasDerivAt_logm_comp_one {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hs : ∀ y, (f y)ᵀ = f y) (hx : f t = 1) :
    HasDerivAt (fun y => logm (f y)) f' t := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf ⊢
  exact hasFDerivAt_logm_comp_one hf hs hx

theorem dexp_deriv_of_exp_eq {Y Γ : ℝ → Matrix ι ι ℝ} {Y' Γ' : Matrix ι ι ℝ} {t : ℝ}
    (hY : HasDerivAt Y Y' t) (hΓ : HasDerivAt Γ Γ' t)
    (h : ∀ s, NormedSpace.exp (Y s) = Γ s) : dexp (Y t) Y' = Γ' := by
  have h1 : HasDerivAt (fun s => NormedSpace.exp (Y s)) (dexp (Y t) Y') t :=
    HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_exp (Y t)) hY
  have e : (fun s => NormedSpace.exp (Y s)) = Γ := funext h
  rw [e] at h1
  exact h1.unique hΓ

end Bost.Lafforgue.Geometry
