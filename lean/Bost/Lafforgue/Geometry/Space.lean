module

public import Bost.Lafforgue.Geometry.Model
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contDiffAt_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {g A : E → Matrix ι ι ℝ} {x : E} (hg : ContDiffAt ℝ n g x) (hA : ContDiffAt ℝ n A x)
    (hu : IsUnit (g x)) (hs : ∀ y, (A y)ᵀ = A y) : ContDiffAt ℝ n (fun y => act (g y) (A y)) x := by
  have ht : ContDiffAt ℝ n (⇑(transposeCLM (ι := ι)) ∘ g) x :=
    (transposeCLM (ι := ι)).contDiff.contDiffAt.comp x hg
  have hf : ContDiffAt ℝ n (fun y => g y * exp ((2 : ℝ) • A y) * transposeCLM (g y)) x :=
    (hg.mul ((contDiff_matexp.contDiffAt).comp x (hA.const_smul (2 : ℝ)))).mul ht
  exact (contDiffAt_logm_comp hf (fun y => transpose_conj (exp_transpose_eq (smul_symm (hs y) 2)))
    (isPosM_conj_exp hu (hs x))).const_smul (1 / 2 : ℝ)

theorem contDiff_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {g A : E → Matrix ι ι ℝ} (hg : ContDiff ℝ n g) (hA : ContDiff ℝ n A)
    (hu : ∀ y, IsUnit (g y)) (hs : ∀ y, (A y)ᵀ = A y) : ContDiff ℝ n (fun y => act (g y) (A y)) :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_act hg.contDiffAt hA.contDiffAt (hu x) hs

theorem contDiff_frameL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {a w : E → Matrix ι ι ℝ} (ha : ContDiff ℝ n a) (hw : ContDiff ℝ n w) :
    ContDiff ℝ n fun y => frameL (a y) (w y) := by
  have h1 : ContDiff ℝ n fun y => exp (-a y) := contDiff_matexp.comp ha.neg
  have hd : ContDiff ℝ n fun y => fderiv ℝ exp ((2 : ℝ) • a y) (w y) :=
    (((contDiff_matexp (n := ⊤)).fderiv_right (m := n) le_top).comp
      (ha.const_smul (2 : ℝ))).clm_apply hw
  have h : ContDiff ℝ n fun y => exp (-a y) * fderiv ℝ exp ((2 : ℝ) • a y) (w y) * exp (-a y) :=
    (h1.mul hd).mul h1
  have e : (fun y => frameL (a y) (w y)) =
      fun y => exp (-a y) * fderiv ℝ exp ((2 : ℝ) • a y) (w y) * exp (-a y) :=
    funext fun y => by rw [frameL_apply]; rfl
  rw [e]
  exact h

end Bost.Lafforgue.Geometry

namespace Bost.Lafforgue.SymGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SymGroup ι)

theorem act_mem (g : ↥S.G) (A : S.V) : act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A) ∈ S.pSet :=
  act_mem_pSet (inG_coe g) (valL_mem A)

noncomputable instance : SMul ↥S.G S.V := ⟨fun g A => S.ofP _ (S.act_mem g A)⟩

variable {S}

theorem valL_smul (g : ↥S.G) (A : S.V) :
    S.valL (g • A) = act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A) := rfl

theorem isUnit_coe (g : ↥S.G) : IsUnit ((g : GL ι ℝ) : Matrix ι ι ℝ) := (g : GL ι ℝ).isUnit

noncomputable instance : MulAction ↥S.G S.V where
  one_smul A := ext_valL (by rw [valL_smul]; exact act_one (valL_symm A))
  mul_smul g h A := ext_valL (by
    rw [valL_smul, valL_smul, valL_smul]
    exact act_mul (isUnit_coe g) (isUnit_coe h) (valL_symm A))

theorem smul_eq_projL (g : ↥S.G) (A : S.V) :
    g • A = S.projL (act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A)) :=
  ext_valL (by rw [valL_projL (S.act_mem g A)]; rfl)

variable (S)

noncomputable def frameCLM (A : S.V) : S.V →L[ℝ] S.V :=
  (S.projL.comp (frameL (S.valL A))).comp S.valL

variable {S}

theorem valL_frameCLM (A W : S.V) :
    S.valL (S.frameCLM A W) = frameL (S.valL A) (S.valL W) :=
  valL_projL (frameL_mem_pSet (valL_mem A) (valL_mem W))

theorem norm_le_frameCLM (A W : S.V) : ‖W‖ ≤ ‖S.frameCLM A W‖ := by
  rw [← norm_valL, ← norm_valL, valL_frameCLM]
  exact norm_le_frameL (valL_symm A) _

theorem frameCLM_injective (A : S.V) : Function.Injective (S.frameCLM A) := by
  intro W W' h
  have := norm_le_frameCLM A (W - W')
  rw [map_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

variable (S)

noncomputable def frameV (A : S.V) : S.V ≃L[ℝ] S.V :=
  (LinearEquiv.ofInjectiveEndo (S.frameCLM A).toLinearMap
    (frameCLM_injective A)).toContinuousLinearEquiv

variable {S}

theorem frameV_coe (A : S.V) : (S.frameV A : S.V →L[ℝ] S.V) = S.frameCLM A := by
  ext1 W
  rfl

theorem frameV_apply (A W : S.V) : S.frameV A W = S.frameCLM A W := rfl

theorem valL_frameV (A W : S.V) : S.valL (S.frameV A W) = frameL (S.valL A) (S.valL W) :=
  valL_frameCLM A W

theorem norm_frameV (A W : S.V) : ‖S.frameV A W‖ = ‖frameL (S.valL A) (S.valL W)‖ := by
  rw [← norm_valL, valL_frameV]

theorem frameV_zero : S.frameV 0 = ContinuousLinearEquiv.refl ℝ S.V := by
  ext W
  rw [ContinuousLinearEquiv.refl_apply]
  exact ext_valL (by rw [valL_frameV, map_zero, frameL_zero])

theorem frameV_self (A : S.V) : S.frameV A A = A :=
  ext_valL (by rw [valL_frameV, frameL_self])

theorem contDiff_frameCLM {n : WithTop ℕ∞} : ContDiff ℝ n (S.frameCLM) := by
  refine contDiff_clm_apply_iff.mpr fun W => ?_
  exact S.projL.contDiff.comp (contDiff_frameL_apply S.valL.contDiff contDiff_const)

theorem contDiff_frameV {n : WithTop ℕ∞} :
    ContDiff ℝ n fun A => (S.frameV A : S.V →L[ℝ] S.V) := by
  simp only [frameV_coe]
  exact contDiff_frameCLM

theorem contDiff_frameV_symm {n : WithTop ℕ∞} :
    ContDiff ℝ n fun A => ((S.frameV A).symm : S.V →L[ℝ] S.V) := by
  have e : (fun A => ((S.frameV A).symm : S.V →L[ℝ] S.V)) =
      fun A => ContinuousLinearMap.inverse (S.frameV A : S.V →L[ℝ] S.V) := by
    funext A
    rw [ContinuousLinearMap.inverse_equiv]
  rw [e]
  exact contDiff_iff_contDiffAt.mpr fun A =>
    (contDiffAt_map_inverse (S.frameV A)).comp A contDiff_frameV.contDiffAt

variable (S)

noncomputable def distV (A B : S.V) : ℝ := pdist (S.valL A) (S.valL B)

noncomputable def vecV (p : S.V × S.V) : Matrix ι ι ℝ := vec (S.valL p.1) (S.valL p.2)

variable {S}

theorem contDiff_vecV {n : WithTop ℕ∞} : ContDiff ℝ n S.vecV :=
  contDiff_act (contDiff_matexp.comp (S.valL.contDiff.comp contDiff_fst).neg)
    (S.valL.contDiff.comp contDiff_snd) (fun _ => Geometry.isUnit_exp _) (fun p => valL_symm p.2)

theorem distV_eq (A B : S.V) : S.distV A B = ‖S.vecV (A, B)‖ :=
  pdist_eq_norm_vec (valL_symm A) _

theorem continuous_distV : Continuous fun p : S.V × S.V => S.distV p.1 p.2 := by
  simp only [distV_eq]
  exact (contDiff_vecV (n := 0)).continuous.norm

theorem contDiff_distV_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : S.V × S.V => S.distV p.1 p.2 ^ 2 := by
  simp only [distV_eq]
  exact (contDiff_norm_sq ℝ).comp contDiff_vecV

theorem distV_smul (g : ↥S.G) (A B : S.V) : S.distV (g • A) (g • B) = S.distV A B := by
  exact pdist_act (isUnit_coe g) (valL_symm A) (valL_symm B)

theorem continuousAt_act_pair (q : Matrix ι ι ℝ × S.V) (hq : IsUnit q.1) :
    ContinuousAt (fun q : Matrix ι ι ℝ × S.V => act q.1 (S.valL q.2)) q :=
  (contDiffAt_act (n := 0) contDiff_fst.contDiffAt (S.valL.contDiff.comp contDiff_snd).contDiffAt
    hq (fun y => valL_symm y.2)).continuousAt

theorem continuous_coe_pair :
    Continuous fun p : ↥S.G × S.V => (((p.1 : GL ι ℝ) : Matrix ι ι ℝ), p.2) :=
  ((Units.continuous_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd

theorem continuous_act_pair :
    Continuous fun p : ↥S.G × S.V => act ((p.1 : GL ι ℝ) : Matrix ι ι ℝ) (S.valL p.2) := by
  have h : Continuous ((fun q : Matrix ι ι ℝ × S.V => act q.1 (S.valL q.2)) ∘
      fun p : ↥S.G × S.V => (((p.1 : GL ι ℝ) : Matrix ι ι ℝ), p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      ContinuousAt.comp (continuousAt_act_pair _ (isUnit_coe p.1)) continuous_coe_pair.continuousAt
  exact h

theorem continuous_smulV : Continuous fun p : ↥S.G × S.V => p.1 • p.2 := by
  have e : (fun p : ↥S.G × S.V => p.1 • p.2) =
      fun p => S.projL (act ((p.1 : GL ι ℝ) : Matrix ι ι ℝ) (S.valL p.2)) :=
    funext fun p => smul_eq_projL p.1 p.2
  rw [e]
  exact S.projL.continuous.comp continuous_act_pair

theorem contDiff_smulV {n : WithTop ℕ∞} (g : ↥S.G) : ContDiff ℝ n fun A : S.V => g • A := by
  have e : (fun A : S.V => g • A) =
      fun A => S.projL (act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A)) :=
    funext fun A => smul_eq_projL g A
  rw [e]
  exact S.projL.contDiff.comp (contDiff_act contDiff_const S.valL.contDiff
    (fun _ => isUnit_coe g) valL_symm)

theorem hasDerivAt_valL_comp {f : ℝ → S.V} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s => S.valL (f s)) (S.valL (deriv f t)) t :=
  S.valL.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt

theorem norm_frameV_fderiv_smul (g : ↥S.G) (A v : S.V) :
    ‖S.frameV (g • A) (fderiv ℝ (fun B : S.V => g • B) A ((S.frameV A).symm v))‖ = ‖v‖ := by
  set w := (S.frameV A).symm v
  have hD : HasFDerivAt (fun B : S.V => g • B) (fderiv ℝ (fun B : S.V => g • B) A) A :=
    ((contDiff_smulV (n := 1) g).differentiable one_ne_zero A).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => A + s • w) w 0 := by
    have h := HasDerivAt.const_add A (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w)
    simp only [id_eq, one_smul] at h
    exact h
  have hD' : HasFDerivAt (fun B : S.V => g • B) (fderiv ℝ (fun B : S.V => g • B) A)
      (A + (0 : ℝ) • w) := by rw [zero_smul, add_zero]; exact hD
  have h1 := S.valL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD'.comp_hasDerivAt (0 : ℝ) hl)
  have hY : HasDerivAt (fun s : ℝ => S.valL A + s • S.valL w) (S.valL w) 0 := by
    have h := HasDerivAt.const_add (S.valL A) (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ))
      (S.valL w))
    simp only [id_eq, one_smul] at h
    exact h
  have hs : ∀ s : ℝ, (S.valL A + s • S.valL w)ᵀ = S.valL A + s • S.valL w := fun s => by
    rw [Matrix.transpose_add, valL_symm, smul_symm (valL_symm w)]
  have h2 := (differentiableAt_act (isUnit_coe g) hY hs).hasDerivAt
  have e : (fun s : ℝ => S.valL (g • (A + s • w))) =
      fun s => act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A + s • S.valL w) := by
    funext s
    rw [valL_smul, map_add, map_smul]
  have h1' : HasDerivAt (fun s : ℝ => act ((g : GL ι ℝ) : Matrix ι ι ℝ) (S.valL A + s • S.valL w))
      (S.valL (fderiv ℝ (fun B : S.V => g • B) A w)) 0 := by
    rw [← e]
    exact h1
  have hu := h1'.unique h2
  have hf := frameL_act (isUnit_coe g) hY hs
  simp only [zero_smul, add_zero] at hf
  rw [norm_frameV, valL_smul, hu]
  refine (congrArg norm hf).trans ?_
  rw [frob_norm_conj_orth (polar_transpose_mul (isUnit_coe g) (valL_symm A)), ← norm_frameV,
    ContinuousLinearEquiv.apply_symm_apply]

variable (S)

noncomputable def sec (A : S.V) : ↥S.G :=
  ⟨expUnit (S.valL A), (inG_exp_iff _).mp (valL_mem A).2⟩

variable {S}

theorem continuous_sec : Continuous S.sec :=
  (continuous_expUnit.comp S.valL.continuous).subtype_mk _

theorem sec_smul_zero (A : S.V) : S.sec A • (0 : S.V) = A :=
  ext_valL (by
    rw [valL_smul, map_zero]
    exact act_exp_zero (valL_symm A))

theorem geod_mem {u x : Matrix ι ι ℝ} (hu : u ∈ S.pSet) (hx : x ∈ S.pSet) (t : ℝ) :
    geod u t x ∈ S.pSet :=
  act_mem_pSet (inG_exp_of_mem hu)
    (smul_mem_pSet (act_mem_pSet (inG_exp_of_mem (neg_mem_pSet hu)) hx) t)

variable (S)

noncomputable def geodV (u : S.V) (t : ℝ) (x : S.V) : S.V :=
  S.ofP (geod (S.valL u) t (S.valL x)) (geod_mem (valL_mem u) (valL_mem x) t)

variable {S}

theorem valL_geodV (u : S.V) (t : ℝ) (x : S.V) :
    S.valL (S.geodV u t x) = geod (S.valL u) t (S.valL x) := rfl

theorem geodV_eq_projL (u : S.V) (t : ℝ) (x : S.V) :
    S.geodV u t x = S.projL (geod (S.valL u) t (S.valL x)) :=
  ext_valL (by rw [valL_projL (geod_mem (valL_mem u) (valL_mem x) t)]; rfl)

theorem contDiff_geodV {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : S.V × ℝ × S.V => S.geodV p.1 p.2.1 p.2.2 := by
  simp only [geodV_eq_projL]
  have hu : ContDiff ℝ n fun p : S.V × ℝ × S.V => S.valL p.1 := S.valL.contDiff.comp contDiff_fst
  have hx : ContDiff ℝ n fun p : S.V × ℝ × S.V => S.valL p.2.2 :=
    S.valL.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hv : ContDiff ℝ n fun p : S.V × ℝ × S.V => vec (S.valL p.1) (S.valL p.2.2) :=
    contDiff_act (contDiff_matexp.comp hu.neg) hx (fun _ => Geometry.isUnit_exp _) (fun p => valL_symm _)
  have hg : ContDiff ℝ n fun p : S.V × ℝ × S.V => geod (S.valL p.1) p.2.1 (S.valL p.2.2) :=
    contDiff_act (contDiff_matexp.comp hu) ((contDiff_fst.comp contDiff_snd).smul hv)
      (fun _ => Geometry.isUnit_exp _) (fun p => smul_symm (vec_transpose _ _) _)
  exact S.projL.contDiff.comp hg

theorem geodV_zero_left (t : ℝ) (A : S.V) : S.geodV 0 t A = t • A :=
  ext_valL (by rw [valL_geodV, map_zero, geod_zero_left (valL_symm A), map_smul])

theorem smul_geodV (g : ↥S.G) (u : S.V) (t : ℝ) (x : S.V) :
    g • S.geodV u t x = S.geodV (g • u) t (g • x) :=
  ext_valL (by
    rw [valL_smul, valL_geodV, valL_geodV, valL_smul, valL_smul]
    exact geod_act (isUnit_coe g) (valL_symm u) (valL_symm x) t)

theorem geodV_symm (u : S.V) (t : ℝ) (x : S.V) : S.geodV u t x = S.geodV x (1 - t) u :=
  ext_valL (by rw [valL_geodV, valL_geodV]; exact geod_symm (valL_symm u) (valL_symm x) t)

theorem distV_geodV (u x : S.V) (s t : ℝ) :
    S.distV (S.geodV u s x) (S.geodV u t x) = |s - t| * S.distV u x :=
  pdist_geod (valL_symm u) s t

theorem distV_geodV_geodV_le (x u v : S.V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    S.distV (S.geodV x t u) (S.geodV x t v) ≤ t * S.distV u v :=
  pdist_geod_geod_le (valL_symm x) (valL_symm u) (valL_symm v) ht.1 ht.2

theorem differentiable_geodV_t (u x : S.V) : Differentiable ℝ fun s : ℝ => S.geodV u s x := by
  have h0 : ContDiff ℝ 1 fun s : ℝ => (u, s, x) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have h : ContDiff ℝ 1 ((fun p : S.V × ℝ × S.V => S.geodV p.1 p.2.1 p.2.2) ∘
      fun s : ℝ => (u, s, x)) := contDiff_geodV.comp h0
  exact h.differentiable one_ne_zero

theorem valL_deriv_geodV (u x : S.V) (t : ℝ) :
    S.valL (deriv (fun s => S.geodV u s x) t) = deriv (fun s => geod (S.valL u) s (S.valL x)) t :=
  (hasDerivAt_valL_comp (differentiable_geodV_t u x t)).unique (hasDerivAt_geod _ _ t)

theorem norm_frameV_deriv_geodV (u x : S.V) (t : ℝ) :
    ‖S.frameV (S.geodV u t x) (fderiv ℝ (fun s : ℝ => S.geodV u s x) t 1)‖ = S.distV u x := by
  rw [fderiv_apply_one_eq_deriv, norm_frameV, valL_geodV, valL_deriv_geodV]
  exact norm_frameL_geod (valL_symm u) _ t

theorem norm_frameV_smul_le (A : S.V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(S.frameV (t • A) : S.V →L[ℝ] S.V).comp ((S.frameV A).symm : S.V →L[ℝ] S.V)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, norm_frameV, map_smul]
  conv_rhs => rw [← (S.frameV A).apply_symm_apply v, norm_frameV]
  exact frameL_smul_le (valL_symm A) ht.1 ht.2 _

theorem norm_frameV_smul_symm_le (A : S.V) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hA : A ≠ 0) :
    ‖(S.frameV A : S.V →L[ℝ] S.V).comp ((S.frameV (t • A)).symm : S.V →L[ℝ] S.V)‖ ≤
      t * Real.sinh (Real.sqrt 2 * ‖A‖) / Real.sinh (Real.sqrt 2 * (t * ‖A‖)) := by
  have hA' : S.valL A ≠ 0 := fun h => hA (ext_valL (by rw [h, map_zero]))
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hc : 0 ≤ t * Real.sinh (Real.sqrt 2 * ‖A‖) / Real.sinh (Real.sqrt 2 * (t * ‖A‖)) := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    exact div_nonneg (mul_nonneg ht.1.le (Real.sinh_pos_iff.mpr (mul_pos h2 hpos)).le)
      (Real.sinh_pos_iff.mpr (mul_pos h2 (mul_pos ht.1 hpos))).le
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, norm_frameV]
  conv_rhs => rw [← (S.frameV (t • A)).apply_symm_apply v, norm_frameV, map_smul]
  have := frameL_le_ratio (valL_symm A) hA' ht.1 ht.2 (S.valL ((S.frameV (t • A)).symm v))
  rwa [norm_valL] at this

end Bost.Lafforgue.SymGroup
