module

public import Bost.Lafforgue.Poincare.EquivariantCompactBase
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def rhoCenter (u x : V) : ℝ := Real.sqrt (C.dist u x ^ 2 + 1)

noncomputable def rhoVelocity (u x : V) : V := C.frame x (fderiv ℝ (fun t => C.geod x t u) 0 1)

noncomputable def rhoGradient (u x : V) : V := -(C.rhoCenter u x)⁻¹ • C.rhoVelocity u x

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoCenter_eq (g : Q) (x : V) : C.rhoCenter (g • (0 : V)) x = rhoP (g⁻¹ • x) := by
  unfold rhoCenter rhoP
  have h := C.dist_smul g⁻¹ (g • (0 : V)) x
  rw [inv_smul_smul, C.dist_zero_left] at h
  rw [← h]

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoCenter_zero (x : V) : C.rhoCenter 0 x = rhoP x := by
  rw [rhoCenter, C.dist_zero_left, rhoP]

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoCenter_pos (u x : V) : 0 < C.rhoCenter u x := by
  unfold rhoCenter
  exact Real.sqrt_pos.2 (by positivity)

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoCenter_bounds (u x : V) : C.dist u x ≤ C.rhoCenter u x ∧ C.rhoCenter u x ≤ C.dist u x + 1 := by
  let r := C.dist u x
  have hr : 0 ≤ r := C.sch_dist_nonneg _ _
  change r ≤ Real.sqrt (r^2 + 1) ∧ Real.sqrt (r^2 + 1) ≤ r+1
  constructor
  · calc r = Real.sqrt (r^2) := (Real.sqrt_sq hr).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  · rw [Real.sqrt_le_left (by positivity)]
    nlinarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoVelocity_norm (u x : V) : ‖C.rhoVelocity u x‖ = C.dist u x := by
  unfold rhoVelocity
  have h := C.norm_frame_deriv_geod x u 0
  rw [C.geod_at_zero, C.dist_comm x u] at h
  exact h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_rhoP (x : V) : fderiv ℝ rhoP x = (rhoP x)⁻¹ • innerSL ℝ x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (1 : ℝ)).sqrt (by positivity : ‖x‖^2 + 1 ≠ 0)
  change HasFDerivAt rhoP ((1 / (2 * rhoP x)) • ((2 : ℕ) • innerSL ℝ x)) x at h
  rw [two_nsmul, smul_add, ← add_smul] at h
  have hp : 0 < rhoP x := by unfold rhoP; positivity
  have he : 1 / (2 * rhoP x) + 1 / (2 * rhoP x) = (rhoP x)⁻¹ := by field_simp; ring
  rw [he] at h
  exact h.fderiv

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem differentiable_rhoP : Differentiable ℝ (rhoP (V := V)) := fun x =>
  (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (1 : ℝ)).sqrt (by positivity : ‖x‖^2 + 1 ≠ 0)).differentiableAt

omit [MeasurableSpace V] [BorelSpace V] in
theorem frame_rhoP (x v : V) : fderiv ℝ rhoP x ((C.frame x).symm v) = (rhoP x)⁻¹ * ⟪x,v⟫_ℝ := by
  rw [fderiv_rhoP, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hx : (C.frame x).symm x = x := (ContinuousLinearEquiv.symm_apply_eq _).2 (C.frame_self x).symm
  have hsymm : ⟪x,(C.frame x).symm v⟫_ℝ = ⟪x,v⟫_ℝ := by
    let L : V →L[ℝ] V := (C.frame x).symm
    have hL : ‖L‖ ≤ 1 := C.norm_frame_symm_le x
    have hfix : L x = x := hx
    let a := ⟪x,v⟫_ℝ - ⟪x,L v⟫_ℝ
    let b := ‖v‖^2 - ‖L v‖^2
    have hb : 0 ≤ b := by
      have hn := (L.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hL)
      dsimp [b]
      nlinarith [norm_nonneg (L v),norm_nonneg v]
    have hall (t : ℝ) : 0 ≤ 2*t*a+t^2*b := by
      have he : L (x + t • v) = x + t • L v := by rw [map_add, map_smul, hfix]
      have hn : ‖x+t • L v‖ ≤ ‖x+t • v‖ := by
        rw [← he]
        exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
      have hs : ‖x+t • L v‖^2 ≤ ‖x+t • v‖^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn _
      simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
      dsimp [a,b]
      linarith
    have hp : 0 < b+1 := by positivity
    have hw := mul_nonneg (hall (-a/(b+1))) (sq_nonneg (b+1))
    have he : (2*(-a/(b+1))*a+(-a/(b+1))^2*b)*(b+1)^2 = -(a^2)*(b+2) := by
      field_simp
      ring
    rw [he] at hw
    have ha : a = 0 := by
      by_contra hne
      have hpos := mul_pos (sq_pos_of_ne_zero hne) (show 0 < b+2 by positivity)
      linarith
    change ⟪x,L v⟫_ℝ = ⟪x,v⟫_ℝ
    dsimp [a] at ha
    linarith
  rw [hsymm]

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoVelocity_transform (g : Q) (x : V) :
    C.pt_L g x (C.rhoVelocity (g • (0 : V)) x) = -(g⁻¹ • x) := by
  let u := g • (0 : V)
  let y := g⁻¹ • x
  have hfun : ((fun z : V => g⁻¹ • z) ∘ fun t : ℝ => C.geod x t u) = fun t => (1-t) • y := by
    funext t
    change g⁻¹ • C.geod x t (g • (0 : V)) = _
    rw [C.smul_geod, inv_smul_smul, C.geod_symm, C.geod_zero_left]
  have hc : Differentiable ℝ fun t : ℝ => C.geod x t u :=
    (C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by simp)
  have hd : HasDerivAt (fun t : ℝ => (1-t) • y) (-y) 0 := by
    simpa only [neg_smul, one_smul] using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const y
  have he := fderiv_comp (0 : ℝ) ((C.differentiable_act g⁻¹) (C.geod x 0 u)) (hc 0)
  rw [hfun, hd.hasFDerivAt.fderiv, C.geod_at_zero] at he
  have hxy := congrArg (fun L : ℝ →L[ℝ] V => L 1) he
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.comp_apply] at hxy
  unfold pt_L rhoVelocity
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  change C.frame y (fderiv ℝ (fun z : V => g⁻¹ • z) x (fderiv ℝ (fun t : ℝ => C.geod x t u) 0 1)) = -y
  rw [← hxy, map_neg, C.frame_self]

omit [MeasurableSpace V] [BorelSpace V] in
theorem frame_rhoCenter (g : Q) (x v : V) :
    fderiv ℝ (C.rhoCenter (g • (0 : V))) x ((C.frame x).symm v) =
      ⟪C.rhoGradient (g • (0 : V)) x,v⟫_ℝ := by
  let y := g⁻¹ • x
  have hfun : C.rhoCenter (g • (0 : V)) = rhoP ∘ fun z : V => g⁻¹ • z := funext (C.rhoCenter_eq g)
  have hc : fderiv ℝ (rhoP ∘ fun z : V => g⁻¹ • z) x = (fderiv ℝ rhoP y).comp (fderiv ℝ (fun z : V => g⁻¹ • z) x) :=
    fderiv_comp x (g := rhoP) (f := fun z : V => g⁻¹ • z) (differentiable_rhoP y) (C.differentiable_act g⁻¹ x)
  rw [hfun, hc]
  have he : (fderiv ℝ (fun z : V => g⁻¹ • z) x) ((C.frame x).symm v) = (C.frame y).symm (C.pt_L g x v) := by
    dsimp [y]
    simp only [pt_L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.comp_apply, he, C.frame_rhoP]
  have h : ⟪C.pt_L g x (C.rhoVelocity (g • (0 : V)) x), C.pt_L g x v⟫_ℝ =
      ⟪C.rhoVelocity (g • (0 : V)) x,v⟫_ℝ :=
    ({ toLinearMap := (C.pt_L g x).toLinearMap, norm_map' := C.pt_norm_L g x } : V →ₗᵢ[ℝ] V).inner_map_map _ _
  rw [C.rhoVelocity_transform, inner_neg_left] at h
  rw [rhoGradient, real_inner_smul_left, C.rhoCenter_eq, ← h]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem frame_rhoP_gradient (x v : V) : fderiv ℝ rhoP x ((C.frame x).symm v) = ⟪C.rhoGradient 0 x,v⟫_ℝ := by
  have h := C.frame_rhoCenter (1 : Q) x v
  rw [one_smul] at h
  have he : C.rhoCenter 0 = rhoP := funext C.rhoCenter_zero
  rw [he] at h
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoGradient_approx (u x : V) (hd : 0 < C.dist u x) :
    ‖C.rhoGradient u x + (C.dist u x)⁻¹ • C.rhoVelocity u x‖ ≤ (C.dist u x)⁻¹ := by
  let d := C.dist u x
  let r := C.rhoCenter u x
  have hr : 0 < r := C.rhoCenter_pos _ _
  have h := C.rhoCenter_bounds u x
  have hd' : 0 < d := hd
  have h1 : d ≤ r := h.1
  have h2 : r ≤ d+1 := h.2
  have hi : r⁻¹ ≤ d⁻¹ := (inv_le_inv₀ hr hd').2 h1
  change ‖(-r⁻¹) • C.rhoVelocity u x + d⁻¹ • C.rhoVelocity u x‖ ≤ d⁻¹
  rw [← add_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hi] : 0 ≤ -r⁻¹+d⁻¹), C.rhoVelocity_norm]
  change (-r⁻¹+d⁻¹)*d ≤ d⁻¹
  have he : (-r⁻¹+d⁻¹)*d = (r-d)/r := by field_simp; ring
  rw [he]
  calc (r-d)/r ≤ 1/r := div_le_div_of_nonneg_right (by linarith) hr.le
    _ ≤ d⁻¹ := by rw [one_div]; exact hi

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoGradient_far (ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ x u : V,
    R ≤ ‖x‖ → ‖u‖ ≤ ρ → ‖C.rhoGradient u x - C.rhoGradient 0 x‖ ≤ ε := by
  let η := ε/3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := C.radial_close 0 ρ η hη
  let R := max N (|ρ|+1+η⁻¹)
  refine ⟨R,fun x u hx hu => ?_⟩
  have hx' : |ρ|+1+η⁻¹ ≤ ‖x‖ := (le_max_right _ _).trans hx
  have htri := C.dist_triangle 0 u x
  rw [C.dist_zero_left, C.dist_zero_left] at htri
  have hxpos : 0 < ‖x‖ := by linarith [abs_nonneg ρ, inv_pos.mpr hη]
  have hdpos : 0 < C.dist u x := by linarith [le_abs_self ρ, inv_pos.mpr hη]
  have hxin : ‖x‖⁻¹ ≤ η := by
    rw [← inv_inv η]
    exact (inv_le_inv₀ hxpos (inv_pos.mpr hη)).2 (by linarith [abs_nonneg ρ])
  have hdin : (C.dist u x)⁻¹ ≤ η := by
    rw [← inv_inv η]
    exact (inv_le_inv₀ hdpos (inv_pos.mpr hη)).2 (by linarith [le_abs_self ρ])
  have h0 := hN x u 0 ((le_max_left _ _).trans hx) hu ⟨le_rfl,le_rfl⟩
  simp only [zero_div, C.geod_at_zero] at h0
  let A := (C.dist u x)⁻¹ • C.rhoVelocity u x
  let B := ‖x‖⁻¹ • C.rhoVelocity 0 x
  have hab : ‖A-B‖ ≤ η := h0
  have hAu : ‖C.rhoGradient u x + A‖ ≤ η := (C.rhoGradient_approx u x hdpos).trans hdin
  have hB0 : ‖C.rhoGradient 0 x + B‖ ≤ η := by
    have h := C.rhoGradient_approx 0 x (by rw [C.dist_zero_left]; exact hxpos)
    rw [C.dist_zero_left] at h
    exact h.trans hxin
  have he : C.rhoGradient u x - C.rhoGradient 0 x = (C.rhoGradient u x + A) - (C.rhoGradient 0 x + B) - (A-B) := by abel
  calc ‖C.rhoGradient u x - C.rhoGradient 0 x‖ = ‖(C.rhoGradient u x + A) - (C.rhoGradient 0 x + B) - (A-B)‖ := congrArg norm he
    _ ≤ ‖(C.rhoGradient u x + A) - (C.rhoGradient 0 x + B)‖ + ‖A-B‖ := norm_sub_le _ _
    _ ≤ (‖C.rhoGradient u x + A‖+‖C.rhoGradient 0 x + B‖)+‖A-B‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ η+η+η := by gcongr
    _ = ε := by dsimp [η]; ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoGradient_fderiv_far (ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ g : Q, ∀ x : V,
    R ≤ ‖x‖ → ‖g • (0 : V)‖ ≤ ρ →
      ‖((fderiv ℝ (C.rhoCenter (g • (0 : V))) x - fderiv ℝ rhoP x).comp ((C.frame x).symm : V →L[ℝ] V))‖ ≤ ε := by
  obtain ⟨R,hR⟩ := C.rhoGradient_far ρ ε hε
  refine ⟨R,fun g x hx hg => ?_⟩
  have he : ((fderiv ℝ (C.rhoCenter (g • (0 : V))) x - fderiv ℝ rhoP x).comp ((C.frame x).symm : V →L[ℝ] V)) =
      innerSL ℝ (C.rhoGradient (g • (0 : V)) x - C.rhoGradient 0 x) := by
    ext v
    change fderiv ℝ (C.rhoCenter (g • (0 : V))) x ((C.frame x).symm v) - fderiv ℝ rhoP x ((C.frame x).symm v) = _
    rw [C.frame_rhoCenter, C.frame_rhoP_gradient, innerSL_apply_apply, inner_sub_left]
  rw [he, innerSL_apply_norm]
  exact hR x _ hx hg

noncomputable def weightDelta (g : Q) (x : V) : ℝ := C.rhoCenter (g • (0 : V)) x - rhoP x

omit [MeasurableSpace V] [BorelSpace V] in
theorem differentiable_rhoCenter (g : Q) : Differentiable ℝ (C.rhoCenter (g • (0 : V))) := by
  have hfun : C.rhoCenter (g • (0 : V)) = rhoP ∘ fun z : V => g⁻¹ • z := funext (C.rhoCenter_eq g)
  rw [hfun]
  exact differentiable_rhoP.comp (C.differentiable_act g⁻¹)

omit [MeasurableSpace V] [BorelSpace V] in
theorem differentiable_weightDelta (g : Q) : Differentiable ℝ (C.weightDelta g) :=
  (C.differentiable_rhoCenter g).sub differentiable_rhoP

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightDelta_bound (g : Q) (x : V) : |C.weightDelta g x| ≤ ‖g • (0 : V)‖ + 1 := by
  have h1 := C.rhoCenter_bounds (g • (0 : V)) x
  have h2 := th_rhoP_bounds x
  have h3 := C.dist_triangle 0 (g • (0 : V)) x
  have h4 := C.dist_triangle (g • (0 : V)) 0 x
  rw [C.dist_zero_left, C.dist_zero_left] at h3
  rw [C.dist_comm (g • (0 : V)) 0, C.dist_zero_left, C.dist_zero_left] at h4
  rw [weightDelta, abs_le]
  constructor <;> linarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightDelta_oscillation (ρ L ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ (g : Q) (x y : V),
    R ≤ ‖x‖ → ‖g • (0 : V)‖ ≤ ρ → C.dist x y ≤ L →
      |C.weightDelta g y - C.weightDelta g x| ≤ ε := by
  let η := ε/(1+|L|)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := C.rhoGradient_fderiv_far ρ η hη
  refine ⟨N+|L|,fun g x y hx hg hxy => ?_⟩
  let F : ℝ → ℝ := fun t => C.weightDelta g (C.geod x t y)
  let F' : ℝ → ℝ := fun t => (fderiv ℝ (C.weightDelta g) (C.geod x t y)) (fderiv ℝ (fun s => C.geod x s y) t 1)
  have hc : Differentiable ℝ fun t : ℝ => C.geod x t y :=
    (C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by simp)
  have hd (t : ℝ) : HasDerivAt F (F' t) t := by
    have hp : HasDerivAt (fun s : ℝ => C.geod x s y) (fderiv ℝ (fun s => C.geod x s y) t 1) t := by
      rw [fderiv_apply_one_eq_deriv]
      exact (hc t).hasDerivAt
    exact ((C.differentiable_weightDelta g) (C.geod x t y)).hasFDerivAt.comp_hasDerivAt t hp
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖F' t‖ ≤ η * C.dist x y := by
    let z := C.geod x t y
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have hdist := C.dist_geod x y 0 t ⟨le_rfl,zero_le_one⟩ ht'
    rw [C.geod_at_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at hdist
    have hdz : C.dist x z ≤ |L| := by
      rw [show C.dist x z = t * C.dist x y from hdist]
      exact (mul_le_of_le_one_left (C.sch_dist_nonneg _ _) ht.2.le).trans (hxy.trans (le_abs_self L))
    have htri := C.dist_triangle 0 z x
    rw [C.dist_zero_left, C.dist_zero_left, C.dist_comm z x] at htri
    have hz : N ≤ ‖z‖ := by linarith
    let D := ((fderiv ℝ (C.rhoCenter (g • (0 : V))) z - fderiv ℝ rhoP z).comp ((C.frame z).symm : V →L[ℝ] V))
    have hD : ‖D‖ ≤ η := hN g z hz hg
    let w := C.frame z (fderiv ℝ (fun s : ℝ => C.geod x s y) t 1)
    have he : F' t = D w := by
      have hfd : fderiv ℝ (C.weightDelta g) z = fderiv ℝ (C.rhoCenter (g • (0 : V))) z - fderiv ℝ rhoP z :=
        fderiv_sub ((C.differentiable_rhoCenter g) z) (differentiable_rhoP z)
      change fderiv ℝ (C.weightDelta g) z (fderiv ℝ (fun s : ℝ => C.geod x s y) t 1) = D w
      rw [hfd]
      dsimp [D,w]
      simp only [ ContinuousLinearEquiv.symm_apply_apply]
    have hw : ‖w‖ = C.dist x y := C.norm_frame_deriv_geod x y t
    rw [he]
    exact (D.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hD (norm_nonneg w)).trans_eq (congrArg (η * ·) hw))
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (hd t).hasDerivWithinAt) hbound
  have he : ‖F 1 - F 0‖ = |C.weightDelta g y - C.weightDelta g x| := by
    dsimp [F]
    rw [C.geod_at_zero, C.geod_at_one]
  rw [he] at hb
  refine hb.trans ?_
  calc η * C.dist x y ≤ η * |L| := mul_le_mul_of_nonneg_left (hxy.trans (le_abs_self L)) hη.le
    _ ≤ η * (1+|L|) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = ε := by dsimp [η]; field_simp

noncomputable def weightRatio (α : ℝ) (g : Q) (x : V) : ℂ := Real.exp (α * C.weightDelta g x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_weightRatio (α : ℝ) (g : Q) : Continuous (C.weightRatio α g) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (C.differentiable_weightDelta g).continuous))

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightRatio_bound (A ρ α : ℝ) (g : Q) (x : V) (hA : |α| ≤ A) (hg : ‖g • (0 : V)‖ ≤ ρ) :
    ‖C.weightRatio α g x‖ ≤ Real.exp (A*(ρ+1)) := by
  have hA0 := (abs_nonneg α).trans hA
  have hρ := (norm_nonneg (g • (0 : V))).trans hg
  rw [weightRatio, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  calc α * C.weightDelta g x ≤ |α * C.weightDelta g x| := le_abs_self _
    _ = |α| * |C.weightDelta g x| := abs_mul _ _
    _ ≤ A * (ρ+1) := mul_le_mul hA ((C.weightDelta_bound g x).trans (by linarith)) (abs_nonneg _) hA0

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightRatio_oscillation (A ρ L ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ (α : ℝ) (g : Q) (x y : V),
    |α| ≤ A → R ≤ ‖x‖ → ‖g • (0 : V)‖ ≤ ρ → C.dist x y ≤ L →
      ‖C.weightRatio α g y - C.weightRatio α g x‖ ≤ ε := by
  let M := |A| * (|ρ| + 1)
  let η := ε / (Real.exp M * (1 + |A|))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R,hR⟩ := C.weightDelta_oscillation ρ L η hη
  refine ⟨R,fun α g x y hA hx hg hxy => ?_⟩
  have hbound (z : V) : |α * C.weightDelta g z| ≤ M := by
    rw [abs_mul]
    exact mul_le_mul (hA.trans (le_abs_self _)) ((C.weightDelta_bound g z).trans (by linarith [le_abs_self ρ])) (abs_nonneg _) (abs_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Icc (-M) M)
    (fun z _ => (Real.hasDerivAt_exp z).differentiableAt)
    (fun z hz => by rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]; exact Real.exp_le_exp.2 hz.2)
    (convex_Icc _ _) (abs_le.mp (hbound x)) (abs_le.mp (hbound y))
  rw [weightRatio, weightRatio, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul] at h
  calc |Real.exp (α*C.weightDelta g y) - Real.exp (α*C.weightDelta g x)| ≤
      Real.exp M * (|α| * |C.weightDelta g y - C.weightDelta g x|) := h
    _ ≤ Real.exp M * ((1 + |A|)*η) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul (by linarith [le_abs_self A]) (hR g x y hx hg hxy) (abs_nonneg _) (by positivity)
    _ = ε := by dsimp [η]; field_simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoGradient_norm_le (u x : V) : ‖C.rhoGradient u x‖ ≤ 1 := by
  have hp := C.rhoCenter_pos u x
  rw [rhoGradient,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (inv_nonneg.mpr hp.le),C.rhoVelocity_norm]
  rw [inv_mul_eq_div, div_le_one hp]
  exact (C.rhoCenter_bounds u x).1

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightDelta_frame_fderiv (g : Q) (x : V) :
    (fderiv ℝ (C.weightDelta g) x).comp ((C.frame x).symm : V →L[ℝ] V) =
      innerSL ℝ (C.rhoGradient (g • (0 : V)) x - C.rhoGradient 0 x) := by
  have hd : fderiv ℝ (C.weightDelta g) x = fderiv ℝ (C.rhoCenter (g • (0 : V))) x - fderiv ℝ rhoP x :=
    fderiv_sub ((C.differentiable_rhoCenter g) x) (differentiable_rhoP x)
  rw [hd]
  ext v
  change fderiv ℝ (C.rhoCenter (g • (0 : V))) x ((C.frame x).symm v) - fderiv ℝ rhoP x ((C.frame x).symm v) = _
  rw [C.frame_rhoCenter,C.frame_rhoP_gradient,innerSL_apply_apply,inner_sub_left]

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightDelta_frame_fderiv_bound (g : Q) (x : V) :
    ‖(fderiv ℝ (C.weightDelta g) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ 2 := by
  rw [C.weightDelta_frame_fderiv,innerSL_apply_norm]
  exact (norm_sub_le _ _).trans (by linarith [C.rhoGradient_norm_le (g • (0 : V)) x,C.rhoGradient_norm_le 0 x])

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightDelta_frame_fderiv_far (ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ g : Q, ∀ x : V,
    R ≤ ‖x‖ → ‖g • (0 : V)‖ ≤ ρ →
      ‖(fderiv ℝ (C.weightDelta g) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ ε := by
  obtain ⟨R,hR⟩ := C.rhoGradient_far ρ ε hε
  refine ⟨R,fun g x hx hg => ?_⟩
  rw [C.weightDelta_frame_fderiv,innerSL_apply_norm]
  exact hR x _ hx hg

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightRatio_real_fderiv (α : ℝ) (g : Q) (x : V) :
    fderiv ℝ (fun z => Real.exp (α*C.weightDelta g z)) x =
      (α*Real.exp (α*C.weightDelta g x)) • fderiv ℝ (C.weightDelta g) x := by
  have h := (((C.differentiable_weightDelta g) x).hasFDerivAt.const_mul α).exp
  rw [h.fderiv, smul_smul, mul_comm]

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightRatio_real_fderiv_far (A ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ (α : ℝ) (g : Q) (x : V),
    |α| ≤ A → R ≤ ‖x‖ → ‖g • (0 : V)‖ ≤ ρ →
      ‖(fderiv ℝ (fun z => Real.exp (α*C.weightDelta g z)) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ ε := by
  let B := Real.exp (|A| * (|ρ|+1))
  let η := ε/(B*(1+|A|))
  have hη : 0 < η := by dsimp [η,B]; positivity
  obtain ⟨R,hR⟩ := C.weightDelta_frame_fderiv_far ρ η hη
  refine ⟨R,fun α g x hα hx hg => ?_⟩
  have hb : Real.exp (α*C.weightDelta g x) ≤ B := by
    have h := C.weightRatio_bound |A| |ρ| α g x (hα.trans (le_abs_self A)) (hg.trans (le_abs_self ρ))
    rw [weightRatio,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h
    exact h
  rw [C.weightRatio_real_fderiv,ContinuousLinearMap.smul_comp,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc |α| * Real.exp (α*C.weightDelta g x) * ‖(fderiv ℝ (C.weightDelta g) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤
      (1+|A|)*B*η := by
        apply mul_le_mul _ (hR g x hx hg) (norm_nonneg _) (by dsimp [B]; positivity)
        exact mul_le_mul (by linarith [le_abs_self A]) hb (Real.exp_pos _).le (by positivity)
    _ = ε := by
      dsimp [η]
      have hBn : B ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hBn]

end Chart

end Bost.Lafforgue
