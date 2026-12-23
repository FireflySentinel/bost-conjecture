module

public import Bost.Amenable.HigsonKasparovDiracComposite
public import Bost.Amenable.Asymptotic.CentralUniqueness
public import Bost.Analytic.C0OpenClosed
public import Bost.KK.BottProductSections

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.Asymptotic ContinuousField OAI.Pureness

universe u

local instance vacuumScalarOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumScalarDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance vacuumScalarCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

section Reparametrization

variable {B : Type*} [NonUnitalCStarAlgebra B]

def timeExtension (f : C₀(OpenTime, B)) : C₀(ℝ, B) :=
  extendZeroC0 (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)) f

theorem timeExtension_of_mem (f : C₀(OpenTime, B)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    timeExtension f x = f ⟨x, hx⟩ := extendZeroC0_apply_of_mem _ f x hx

theorem timeExtension_of_notMem (f : C₀(OpenTime, B)) {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    timeExtension f x = 0 := extendZeroC0_apply_of_notMem _ f x hx

theorem timeExtension_add (f g : C₀(OpenTime, B)) (x : ℝ) :
    timeExtension (f + g) x = timeExtension f x + timeExtension g x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [timeExtension_of_mem _ hx]
    rfl
  · simp only [timeExtension_of_notMem _ hx, add_zero]

theorem timeExtension_mul (f g : C₀(OpenTime, B)) (x : ℝ) :
    timeExtension (f * g) x = timeExtension f x * timeExtension g x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [timeExtension_of_mem _ hx]
    rfl
  · simp only [timeExtension_of_notMem _ hx, mul_zero]

theorem timeExtension_smul (c : ℂ) (f : C₀(OpenTime, B)) (x : ℝ) :
    timeExtension (c • f) x = c • timeExtension f x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [timeExtension_of_mem _ hx]
    rfl
  · simp only [timeExtension_of_notMem _ hx, smul_zero]

theorem timeExtension_star (f : C₀(OpenTime, B)) (x : ℝ) :
    timeExtension (star f) x = star (timeExtension f x) := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [timeExtension_of_mem _ hx]
    rfl
  · simp only [timeExtension_of_notMem _ hx, star_zero]

theorem timeExtension_zero (x : ℝ) : timeExtension (0 : C₀(OpenTime, B)) x = 0 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [timeExtension_of_mem _ hx]
    rfl
  · simp only [timeExtension_of_notMem _ hx]

theorem tendsto_timeExtension_mul (f : C₀(OpenTime, B)) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun s : OpenTime => timeExtension f (r * s)) (cocompact OpenTime) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hr₀ : 0 < r := lt_of_lt_of_le one_pos hr
  let K : Set OpenTime := {s | ε ≤ ‖f s‖}
  have hK : IsCompact K := isCompact_c0_superlevel f hε
  let L : Set OpenTime := (fun s : OpenTime => (⟨s / r, div_pos s.property.1 hr₀,
    (div_lt_one hr₀).mpr (s.property.2.trans_le hr)⟩ : OpenTime)) '' K
  have hL : IsCompact L := hK.image (by fun_prop)
  filter_upwards [hL.compl_mem_cocompact] with s hs
  rw [dist_zero_right]
  by_cases h : r * s ∈ Ioo (0 : ℝ) 1
  · rw [timeExtension_of_mem f h]
    refine lt_of_not_ge fun hn => hs ⟨⟨r * s, h⟩, hn, Subtype.ext ?_⟩
    change r * s / r = s
    exact mul_div_cancel_left₀ _ hr₀.ne'
  · rwa [timeExtension_of_notMem f h, norm_zero]

def reparamHom (r : ℝ) (hr : 1 ≤ r) : C₀(OpenTime, B) →⋆ₙₐ[ℂ] C₀(OpenTime, B) where
  toFun f := ⟨⟨fun s => timeExtension f (r * s),
    (timeExtension f).continuous.comp (continuous_const.mul continuous_subtype_val)⟩,
    tendsto_timeExtension_mul f hr⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => timeExtension_zero _
  map_add' f g := ZeroAtInftyContinuousMap.ext fun _ => timeExtension_add f g _
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun _ => timeExtension_mul f g _
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun _ => timeExtension_smul c f _
  map_star' f := ZeroAtInftyContinuousMap.ext fun _ => timeExtension_star f _

theorem reparamHom_apply (r : ℝ) (hr : 1 ≤ r) (f : C₀(OpenTime, B)) (s : OpenTime) :
    reparamHom r hr f s = timeExtension f (r * s) := rfl

theorem reparamHom_one (f : C₀(OpenTime, B)) : reparamHom 1 le_rfl f = f :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [reparamHom_apply, one_mul, timeExtension_of_mem f s.property]

theorem continuous_reparamHom {X : Type*} [TopologicalSpace X] (r : X → ℝ) (hr : ∀ x, 1 ≤ r x)
    (hc : Continuous r) (f : C₀(OpenTime, B)) :
    Continuous fun x => reparamHom (r x) (hr x) f := by
  refine continuous_iff_continuousAt.mpr fun x₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := ZeroAtInftyContinuousMap.uniformContinuous (timeExtension f)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto x₀) δ hδ] with x hx
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun s => ?_).trans_lt
    (half_lt_self hε)
  change ‖timeExtension f (r x * s) - timeExtension f (r x₀ * s)‖ ≤ ε / 2
  rw [← dist_eq_norm]
  refine (h ?_).le
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos s.property.1]
  rw [Real.dist_eq] at hx
  exact (mul_le_of_le_one_right (abs_nonneg _) s.property.2.le).trans_lt hx

end Reparametrization

section Symbols

def c0UncurryHom : C₀(OpenTime, C₀(ℝ, ℂ)) →⋆ₙₐ[ℂ] C₀(OpenTime × ℝ, ℂ) where
  toFun f := Bost.KK.BottCube.uncurryC0 f
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

theorem c0UncurryHom_apply (f : C₀(OpenTime, C₀(ℝ, ℂ))) (z : OpenTime × ℝ) :
    c0UncurryHom f z = f z.1 z.2 := rfl

end Symbols

def diracBaseHomeomorph : DiracBase.{u} ≃ₜ OpenTime × ℝ where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

def innerSymbol : C₀(openCube 1, ULift.{u} ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, ℂ) :=
  pullHom.comp downSections

def outerSymbol : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)) →⋆ₙₐ[ℂ]
    C₀(OpenTime, C₀(ℝ, ℂ)) :=
  (c0Reindex openTimeCube).comp (c0Isometry (X := openCube 1) innerSymbol.{u}
    (NonUnitalStarAlgHom.isometry _ (injective_pullHom.comp injective_downSections)))

def transpositionSymbol (r : ℝ) (hr : 1 ≤ r) :
    C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)) →⋆ₙₐ[ℂ] C₀(DiracBase.{u}, ℂ) :=
  (c0Reindex diracBaseHomeomorph.{u}).comp (c0UncurryHom.comp ((reparamHom r hr).comp outerSymbol.{u}))

theorem transpositionSymbol_apply (r : ℝ) (hr : 1 ≤ r)
    (F : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) (y : DiracBase.{u}) :
    transpositionSymbol r hr F y = timeExtension (outerSymbol F) (r * y.down.1) y.down.2 := rfl

theorem cubeCoordinate_openTimeCube (s : OpenTime) : cubeCoordinate (openTimeCube s) = s := by
  have h := (isOpenEmbedding_cubeCoordinate.isEmbedding.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr range_cubeCoordinate).symm s))
  exact congrArg Subtype.val h

theorem timeExtension_outerSymbol (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ))
    (x : ℝ) :
    timeExtension (outerSymbol (scalarCoefficientSection f a)) x =
      extendZero cubeCoordinate f x • innerSymbol a := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [timeExtension_of_mem _ hx]
    change innerSymbol (f (openTimeCube ⟨x, hx⟩) • a) = _
    have h : extendZero cubeCoordinate f x = f (openTimeCube ⟨x, hx⟩) := by
      have h₁ := extendZero_apply cubeCoordinate isOpenEmbedding_cubeCoordinate f
        (openTimeCube ⟨x, hx⟩)
      rwa [cubeCoordinate_openTimeCube] at h₁
    rw [h, map_smul]
  · rw [timeExtension_of_notMem _ hx]
    have h : extendZero cubeCoordinate f x = 0 :=
      extend_eq_zero cubeCoordinate f (by rwa [range_cubeCoordinate])
    rw [h, zero_smul]

def scalarSection (a : C₀(openCube 1, ULift.{u} ℂ)) : DiracBase.{u} →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ((1 - (y.down.1 : ℝ) : ℝ) : ℂ) * innerSymbol a y.down.2)
    ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
      (continuous_fst.comp continuous_uliftDown)))).mul
        ((innerSymbol a).continuous.comp (continuous_snd.comp continuous_uliftDown)))
    ‖innerSymbol a‖ fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr y.down.1.property.2.le)]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ y.down.1.property.1.le)).trans ?_
      exact (innerSymbol a).toBCF.norm_coe_le_norm _

theorem scalarSection_apply (a : C₀(openCube 1, ULift.{u} ℂ)) (y : DiracBase.{u}) :
    scalarSection a y = ((1 - (y.down.1 : ℝ) : ℝ) : ℂ) * innerSymbol a y.down.2 := rfl

def rampValue (t : ℝ) (y : DiracBase.{u}) : ℝ :=
  min (t * (y.down.1 : ℝ)) (min 1 (t * (1 - (y.down.1 : ℝ)))) *
    max 0 (min 1 (t + 1 - |y.down.2|))

theorem continuous_rampValue :
    Continuous fun p : ℝ × DiracBase.{u} => rampValue p.1 p.2 := by
  have hs : Continuous fun p : ℝ × DiracBase.{u} => (p.2.down.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_uliftDown.comp continuous_snd))
  have hx : Continuous fun p : ℝ × DiracBase.{u} => p.2.down.2 :=
    continuous_snd.comp (continuous_uliftDown.comp continuous_snd)
  exact ((continuous_fst.mul hs).min (continuous_const.min
    (continuous_fst.mul (continuous_const.sub hs)))).mul
      (continuous_const.max (continuous_const.min
        ((continuous_fst.add continuous_const).sub hx.abs)))

theorem rampValue_nonneg {t : ℝ} (ht : 0 ≤ t) (y : DiracBase.{u}) : 0 ≤ rampValue t y :=
  mul_nonneg (le_min (mul_nonneg ht y.down.1.property.1.le)
    (le_min zero_le_one (mul_nonneg ht (sub_nonneg.mpr y.down.1.property.2.le))))
    (le_max_left _ _)

theorem rampValue_le_one (t : ℝ) (y : DiracBase.{u}) : rampValue t y ≤ 1 :=
  (mul_le_mul ((min_le_right _ _).trans (min_le_left _ _))
    (max_le zero_le_one (min_le_left _ _)) (le_max_left _ _) zero_le_one).trans_eq (mul_one 1)

theorem tendsto_rampValue {t : ℝ} (ht : 0 < t) :
    Tendsto (rampValue.{u} t) (cocompact DiracBase.{u}) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let S : Set OpenTime := {s | (s : ℝ) ∈ Icc (ε / t) (1 - ε / t)}
  have hS : IsCompact S := by
    refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
    have h : Subtype.val '' S = Icc (ε / t) (1 - ε / t) := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro hx
        have h₀ : 0 < ε / t := div_pos hε ht
        exact ⟨⟨x, h₀.trans_le hx.1, hx.2.trans_lt (sub_lt_self _ h₀)⟩, hx, rfl⟩
    rw [h]
    exact isCompact_Icc
  have hK : IsCompact (Homeomorph.ulift.{u} ⁻¹' (S ×ˢ Icc (-(t + 1)) (t + 1))) :=
    Homeomorph.ulift.isCompact_preimage.mpr (hS.prod isCompact_Icc)
  filter_upwards [hK.compl_mem_cocompact] with y hy
  rw [dist_zero_right, Real.norm_of_nonneg (rampValue_nonneg ht.le y)]
  refine lt_of_not_ge fun hn => hy ?_
  have h₁ : ε ≤ min (t * (y.down.1 : ℝ)) (min 1 (t * (1 - (y.down.1 : ℝ)))) :=
    hn.trans (mul_le_of_le_one_right (le_min (mul_nonneg ht.le y.down.1.property.1.le)
      (le_min zero_le_one (mul_nonneg ht.le (sub_nonneg.mpr y.down.1.property.2.le))))
        (max_le zero_le_one (min_le_left _ _)))
  have h₂ : |y.down.2| ≤ t + 1 := by
    by_contra h
    have h' : max 0 (min 1 (t + 1 - |y.down.2|)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith [not_le.mp h]))
    rw [rampValue, h', mul_zero] at hn
    exact absurd hn (not_le.mpr hε)
  refine ⟨⟨?_, ?_⟩, abs_le.mp h₂⟩
  · rw [div_le_iff₀ ht, mul_comm]
    exact h₁.trans (min_le_left _ _)
  · have h := h₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h' : ε / t ≤ 1 - (y.down.1 : ℝ) := by rwa [div_le_iff₀ ht, mul_comm]
    exact le_sub_comm.mp h'

local notation "T" => Set.Ici (1 : ℝ)

def ramp (t : T) : C₀(DiracBase.{u}, ℂ) where
  toFun y := (rampValue t y : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (continuous_rampValue.comp (continuous_const.prodMk continuous_id))
  zero_at_infty' := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_rampValue.{u} (lt_of_lt_of_le one_pos t.property))
    rwa [Complex.ofReal_zero] at h

theorem ramp_apply (t : T) (y : DiracBase.{u}) : ramp t y = (rampValue t y : ℂ) := rfl

theorem norm_ramp_le (t : T) : ‖ramp.{u} t‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y => ?_
  change ‖(rampValue t y : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg
    (rampValue_nonneg (zero_le_one.trans t.property) y)]
  exact rampValue_le_one _ y

theorem abs_min_mul_sub_le {t t' c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1) :
    |t * c - t' * c| ≤ |t - t'| := by
  rw [← sub_mul, abs_mul, abs_of_nonneg h₀]
  exact mul_le_of_le_one_right (abs_nonneg _) h₁

theorem abs_rampValue_sub_le {t t' : ℝ} (ht : 0 ≤ t') (y : DiracBase.{u}) :
    |rampValue t y - rampValue t' y| ≤ 2 * |t - t'| := by
  have hs₀ := y.down.1.property.1.le
  have hs₁ := y.down.1.property.2.le
  let a (r : ℝ) := min (r * (y.down.1 : ℝ)) (min 1 (r * (1 - (y.down.1 : ℝ))))
  let b (r : ℝ) := max 0 (min 1 (r + 1 - |y.down.2|))
  have ha : |a t - a t'| ≤ |t - t'| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (abs_min_mul_sub_le hs₀ hs₁) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
      (abs_min_mul_sub_le (sub_nonneg.mpr hs₁) (sub_le_self _ hs₀)))
    rw [sub_self, abs_zero]
    exact abs_nonneg _
  have hb : |b t - b t'| ≤ |t - t'| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]
      exact abs_nonneg _
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [sub_self, abs_zero]
        exact abs_nonneg _
      · rw [show t + 1 - |y.down.2| - (t' + 1 - |y.down.2|) = t - t' by ring]
  have hb₀ : 0 ≤ b t := le_max_left _ _
  have hb₁ : b t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ha₀ : 0 ≤ a t' := le_min (mul_nonneg ht hs₀)
    (le_min zero_le_one (mul_nonneg ht (sub_nonneg.mpr hs₁)))
  have ha₁ : a t' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  change |a t * b t - a t' * b t'| ≤ _
  rw [show a t * b t - a t' * b t' = (a t - a t') * b t + a t' * (b t - b t') by ring, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hb₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb₁).trans ha
  · rw [abs_mul, abs_of_nonneg ha₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans hb

theorem continuous_ramp : Continuous fun t : T => ramp.{u} t := by
  refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun t t' => ?_)
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => ?_
  change ‖(rampValue t y : ℂ) - (rampValue t' y : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_rampValue_sub_le (zero_le_one.trans t'.property) y

end Bost.Amenable.HigsonKasparov
