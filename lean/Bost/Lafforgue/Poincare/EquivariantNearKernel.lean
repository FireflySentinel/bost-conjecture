module

public import Bost.Lafforgue.Poincare.EquivariantWeightTwist
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem geod_inv_scale (x z : V) {r : ℝ} (hr : r ≠ 0) :
    C.geod x r (C.geod x r⁻¹ z) = z := by
  rw [C.geod_eq,C.geod_eq,inv_smul_smul,smul_smul,mul_inv_cancel₀ hr,one_smul,smul_inv_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem geod_scale_inv (x z : V) {r : ℝ} (hr : r ≠ 0) :
    C.geod x r⁻¹ (C.geod x r z) = z := by
  simpa only [inv_inv] using C.geod_inv_scale x z (inv_ne_zero hr)

theorem integral_vol_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E) :
    ∫ x, f x ∂C.vol = ∫ x, |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)| • f x ∂volume := by
  unfold Chart.vol
  have hm : Measurable (fun A : V => ENNReal.ofReal |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)|) :=
    ENNReal.measurable_ofReal.comp C.continuous_absDet.measurable
  rw [integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure V)) hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]

theorem integral_vol_geod_subst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : V) {r : ℝ} (hr : r ≠ 0) (f : V → E) :
    ∫ u, f u ∂C.vol = ∫ z,
      |LinearMap.det (fderiv ℝ (fun w : V => C.geod y r⁻¹ w) z : V →ₗ[ℝ] V)| •
      (|LinearMap.det ((C.frame (C.geod y r⁻¹ z) : V →L[ℝ] V) : V →ₗ[ℝ] V)| • f (C.geod y r⁻¹ z)) ∂volume := by
  rw [C.integral_vol_density]
  let G := fun z : V => C.geod y r⁻¹ z
  have hG : Function.Injective G := (show Function.LeftInverse (C.geod y r) G from fun z => C.geod_inv_scale y z hr).injective
  have hGs : Function.Surjective G := (show Function.RightInverse (C.geod y r) G from fun z => C.geod_scale_inv y z hr).surjective
  have himg : G '' (Set.univ : Set V) = Set.univ := by rw [Set.image_univ,hGs.range_eq]
  have hd : Differentiable ℝ G := (C.contDiff_geod_right y r⁻¹).differentiable (by simp)
  let F := fun x => |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)| • f x
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure V))
    (f := G) (f' := fun z => fderiv ℝ G z) MeasurableSet.univ
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt) hG.injOn F
  simpa only [himg, Measure.restrict_univ, F, G] using h

noncomputable def avgKernel (k : ℕ) (x y : V) (t : ℝ) (z : V) (a : Alt V (k+1)) : Alt V k :=
  let u := C.geod y (1-t)⁻¹ z
  |LinearMap.det (fderiv ℝ (fun w : V => C.geod y (1-t)⁻¹ w) z : V →ₗ[ℝ] V)| •
    (|LinearMap.det ((C.frame u : V →L[ℝ] V) : V →ₗ[ℝ] V)| •
      (C.tauW x u • ((a.curryLeft (fderiv ℝ (fun s => C.geod u s y) t 1)).compContinuousLinearMap (fderiv ℝ (fun w => C.geod u t w) y))))

theorem avgKernel_integral (k : ℕ) (x y : V) {t : ℝ} (ht : t ≠ 1) (ω : TForm V) :
    ∫ u, C.tauW x u • C.schG ω k u t y ∂C.vol =
      ∫ z, C.avgKernel k x y t z (ω (k+1) z) ∂volume := by
  have ht' : 1-t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [C.integral_vol_geod_subst y ht']
  congr 1
  funext z
  simp only [avgKernel,schG]
  rw [C.geod_symm (C.geod y (1-t)⁻¹ z) t y, C.geod_inv_scale y z ht']

theorem avgKernel_continuous (k : ℕ) (b : ℝ) (hb : b < 1) :
    Continuous (fun q : V × V × (Icc (0:ℝ) b) × V × Alt V (k+1) =>
      C.avgKernel k q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let X := V × V × (Icc (0:ℝ) b) × V × Alt V (k+1)
  let u : X → V := fun q => C.geod q.2.1 (1-(q.2.2.1 : ℝ))⁻¹ q.2.2.2.1
  have htr : Continuous fun q : X => (1-(q.2.2.1 : ℝ))⁻¹ :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd.snd.fst)).inv₀
      (fun q => sub_ne_zero.mpr (by intro h; change (1:ℝ) = (q.2.2.1:ℝ) at h; linarith [q.2.2.1.2.2]))
  have hu : Continuous u := C.sch_continuous_geod.comp (continuous_snd.fst.prodMk (htr.prodMk continuous_snd.snd.snd.fst))
  have hL : Continuous fun q : X => fderiv ℝ (fun w : V => C.geod q.2.1 (1-(q.2.2.1 : ℝ))⁻¹ w) q.2.2.2.1 :=
    C.sch_continuous_fderiv_geod_x.comp (continuous_snd.fst.prodMk (htr.prodMk continuous_snd.snd.snd.fst))
  let D₁ (q : X) : ℝ := |LinearMap.det (fderiv ℝ
    (fun w : V => C.geod q.2.1 (1-(q.2.2.1 : ℝ))⁻¹ w) q.2.2.2.1 : V →ₗ[ℝ] V)|
  have hD₁ : Continuous D₁ := (ContinuousLinearMap.continuous_det.comp hL).abs
  let Y : X → V × ℝ × V := fun q => (u q,q.2.2.1,q.2.1)
  have hY : Continuous Y := hu.prodMk ((continuous_subtype_val.comp continuous_snd.snd.fst).prodMk continuous_snd.fst)
  let v : X → V := fun q => fderiv ℝ (fun s => C.geod (u q) s q.2.1) (q.2.2.1 : ℝ) 1
  have hv : Continuous v :=
    (C.sch_continuous_fderiv_geod_t.comp hY).clm_apply continuous_const
  let L : X → (V →L[ℝ] V) := fun q => fderiv ℝ (fun w => C.geod (u q) q.2.2.1 w) q.2.1
  have hL' : Continuous L :=
    C.sch_continuous_fderiv_geod_x.comp hY
  let a : X → Alt V (k+1) := fun q => q.2.2.2.2
  have ha' : Continuous a := continuous_snd.snd.snd.snd
  let A : X → Alt V (k+1) × V × (V →L[ℝ] V) := fun q => (a q,v q,L q)
  have hA : Continuous A := ha'.prodMk (hv.prodMk hL')
  let W (q : X) : Alt V k := ((a q).curryLeft (v q)).compContinuousLinearMap (L q)
  have hW : Continuous W := (sch_continuous_curryComp (V := V) k).comp hA
  let τ (q : X) : ℝ := C.tauW q.1 (u q)
  have hτ : Continuous τ := C.sch_continuous_tauW.comp (continuous_fst.prodMk hu)
  let D₂ (q : X) : ℝ := |LinearMap.det ((C.frame (u q) : V →L[ℝ] V) : V →ₗ[ℝ] V)|
  have hD₂ : Continuous D₂ := C.continuous_absDet.comp hu
  let T (q : X) : Alt V k := τ q • W q
  have hT : Continuous T := hτ.smul hW
  let F (q : X) : Alt V k := D₂ q • T q
  have hF : Continuous F := hD₂.smul hT
  have h : Continuous (fun q : X => D₁ q • F q) := hD₁.smul hF
  exact h.congr fun _ => rfl

noncomputable def avgKernelCLM (k : ℕ) (x y : V) (t : ℝ) (z : V) : Alt V (k+1) →L[ℂ] Alt V k := by
  letI : FiniteDimensional ℂ (Alt V (k+1)) := FiniteDimensional.of_injective (altCoords V _) (altCoords_injective V _)
  exact LinearMap.toContinuousLinearMap
    { toFun := C.avgKernel k x y t z
      map_add' := by
        intro a b
        ext v
        simp [avgKernel,smul_add]
      map_smul' := by
        intro c a
        ext v
        simp [avgKernel,smul_comm c] }

theorem avgKernelCLM_apply (k : ℕ) (x y : V) (t : ℝ) (z : V) (a : Alt V (k+1)) :
    C.avgKernelCLM k x y t z a = C.avgKernel k x y t z a := rfl

theorem avgKernelCLM_continuous (k : ℕ) (b : ℝ) (hb : b < 1) :
    Continuous (fun q : V × V × (Icc (0:ℝ) b) × V => C.avgKernelCLM k q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let : FiniteDimensional ℂ (Alt V (k+1)) := FiniteDimensional.of_injective (altCoords V _) (altCoords_injective V _)
  refine continuous_clm_apply.2 fun a => ?_
  have hp : Continuous (fun q : V × V × (Icc (0:ℝ) b) × V => (q.1,q.2.1,q.2.2.1,q.2.2.2,a)) := by fun_prop
  have h := (C.avgKernel_continuous k b hb).comp hp
  simpa only [Function.comp_def,avgKernelCLM_apply] using h

theorem avgKernel_zero_outside (k : ℕ) (R : ℝ) (x y z : V) (t : ℝ)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : R+Real.sqrt 2 < ‖z‖) (ht : t ∈ Ico (0:ℝ) 1)
    (a : Alt V (k+1)) : C.avgKernel k x y t z a = 0 := by
  let u := C.geod y (1-t)⁻¹ z
  have ht' : 1-t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have he : C.geod u t y = z := by rw [C.geod_symm, show u = C.geod y (1-t)⁻¹ z from rfl, C.geod_inv_scale y z ht']
  have hτ : C.tauW x u = 0 := by
    by_contra hn
    have h1 := C.sch_dist_le_of_tauW_ne x u hn
    have h2 := C.dist_triangle 0 x u
    rw [C.dist_zero_left,C.dist_zero_left] at h2
    have hu : ‖u‖ ≤ R+Real.sqrt 2 := by linarith
    have h3 : C.dist u 0 ≤ R+Real.sqrt 2 := by rw [C.dist_comm,C.dist_zero_left]; exact hu
    have h4 : C.dist y 0 ≤ R+Real.sqrt 2 := by rw [C.dist_comm,C.dist_zero_left]; linarith [Real.sqrt_nonneg 2]
    have h := C.sch_dist_geod_le_of_le u y 0 ⟨ht.1,ht.2.le⟩ h4 h3
    rw [he,C.dist_comm,C.dist_zero_left] at h
    exact hz.not_ge h
  change _ • (_ • (C.tauW x u • _)) = 0
  rw [hτ,zero_smul,smul_zero,smul_zero]

omit [MeasurableSpace V] [BorelSpace V] in
theorem frame_det_abs_ge_one (x : V) : 1 ≤ |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)| := by
  let D := (C.frame x : V →L[ℝ] V)
  let Di := ((C.frame x).symm : V →L[ℝ] V)
  have hdet : |LinearMap.det (D : V →ₗ[ℝ] V)| * |LinearMap.det (Di : V →ₗ[ℝ] V)| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp]
    have he : (D : V →ₗ[ℝ] V).comp (Di : V →ₗ[ℝ] V) = LinearMap.id := by ext v; simp [D,Di]
    rw [he,LinearMap.det_id,abs_one]
  have hn : |LinearMap.det (Di : V →ₗ[ℝ] V)| ≤ 1 := (abs_det_le_norm_pow Di).trans (by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg Di) (C.norm_frame_symm_le x) (Module.finrank ℝ V))
  change 1 ≤ |LinearMap.det (D : V →ₗ[ℝ] V)|
  rw [← hdet]
  exact mul_le_of_le_one_right (abs_nonneg _) hn

theorem volume_le_vol : (volume : Measure V) ≤ C.vol := by
  unfold Chart.vol
  calc (volume : Measure V) = volume.withDensity 1 := (withDensity_one (μ := (volume : Measure V))).symm
    _ ≤ _ := withDensity_mono (.of_forall fun x => by
      change 1 ≤ ENNReal.ofReal |LinearMap.det ((C.frame x : V →L[ℝ] V) : V →ₗ[ℝ] V)|
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (C.frame_det_abs_ge_one x))

end Chart

end Bost.Lafforgue
