module

public import Bost.CoefficientAssembly.PositionedCube

@[expose] public section

noncomputable section

open scoped Classical Matrix.Norms.Operator Topology Topology.Homotopy unitInterval
open Filter GenLoop Bost.Spec

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {ι N : Type} [Fintype ι] [DecidableEq ι]

local notation "D" => CrossedProduct α
local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) D
local notation "P" => TopK.Proj D ι
local notation "E" => TopK.reference D ι
local notation "Y" => CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)
local notation "Q" => CrossedProjections α (Proper.Simplex G) ι

def refSegment (s : ℝ) (p : M) : M :=
  (E).val + algebraMap ℝ 𝕜 s • (p - (E).val)

private theorem continuous_refSegment : Continuous (fun w : I × M => refSegment (w.1 : ℝ) w.2) :=
  continuous_const.add (((algebraMap_isometry ℝ 𝕜).continuous.comp
    (continuous_subtype_val.comp continuous_fst)).smul (continuous_snd.sub continuous_const))

private theorem refSegment_ref (s : ℝ) : refSegment (α := α) (ι := ι) s (E).val = (E).val := by
  simp [refSegment]

private theorem refSegment_one (p : M) : refSegment (1 : ℝ) p = p := by simp [refSegment]

structure RefCutoff where
  radius : ℝ
  pos : 0 < radius
  defect : ∀ (p : M), ‖p - (E).val‖ < 2 * radius → ∀ s : I,
    4 * ‖refSegment (s : ℝ) p - refSegment (s : ℝ) p * refSegment (s : ℝ) p‖ < 1

private theorem exists_refCutoff : Nonempty (RefCutoff (α := α) (ι := ι)) := by
  let f (w : I × M) := 4 * ‖refSegment (w.1 : ℝ) w.2 -
    refSegment (w.1 : ℝ) w.2 * refSegment (w.1 : ℝ) w.2‖
  have hf : Continuous f := (continuous_refSegment.sub
    (continuous_refSegment.mul continuous_refSegment)).norm.const_mul _
  have he : ∀ᶠ p : M in 𝓝 (E).val, ∀ s : I, f (s, p) < 1 := by
    have hh : ∀ᶠ p : M in 𝓝 (E).val, ∀ s ∈ (Set.univ : Set I), f (s, p) < 1 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro s _
      let fs (z : M × I) : ℝ := f (z.2, z.1)
      have hfs : Continuous fs := hf.comp (continuous_snd.prodMk continuous_fst)
      have hlt : fs ((E).val, s) < 1 := by simp [fs, f, refSegment_ref, (E).property]
      exact hfs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
    exact hh.mono (fun _ h s => h s (Set.mem_univ _))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨⟨ε / 2, by positivity, fun p hp s => h ?_ s⟩⟩
  rw [dist_eq_norm]
  exact hp.trans_le (by linarith)

def weight (δ : ℝ) (p : M) : I := clip (‖p - (E).val‖ / δ - 3 / 2)

private theorem continuous_weight (δ : ℝ) : Continuous (weight (α := α) (ι := ι) δ) :=
  continuous_clip.comp (((continuous_id.sub continuous_const).norm.div_const δ).sub continuous_const)

private theorem weight_zero {δ : ℝ} (hδ : 0 < δ) {p : M} (h : ‖p - (E).val‖ ≤ δ) :
    weight δ p = 0 := by
  have hh : ‖p - (E).val‖ / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by simpa using h)
  exact Subtype.ext (ramp_of_le (by linarith))

private theorem weight_one {δ : ℝ} (hδ : 0 < δ) {p : M} (h : 2 * δ ≤ ‖p - (E).val‖) :
    weight δ p = 1 := Subtype.ext (ramp_of_ge (by linarith [(le_div_iff₀ hδ).mpr h]))

def slideParameter (δ : ℝ) (t : I) (p : M) : I :=
  ⟨1 - (t : ℝ) + (t : ℝ) * (weight δ p : ℝ), by
    have h₁ := mul_nonneg t.property.1 (weight δ p).property.1
    have h₂ := mul_le_mul_of_nonneg_left (weight δ p).property.2 t.property.1
    constructor <;> linarith [t.property.2]⟩

def slide (δ : ℝ) (t : I) (p : M) : M := refSegment (slideParameter δ t p) p

private theorem continuous_slide (δ : ℝ) : Continuous (fun w : I × M => slide δ w.1 w.2) := by
  let t : I × M → ℝ := fun w => w.1
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have hw : Continuous fun w : I × M => (weight δ w.2 : ℝ) :=
    continuous_subtype_val.comp ((continuous_weight δ).comp continuous_snd)
  exact continuous_refSegment.comp
    (((continuous_const.sub ht).add (ht.mul hw)).subtype_mk _ |>.prodMk continuous_snd)

private theorem slide_zero (δ : ℝ) (p : M) : slide δ 0 p = p := by
  simp [slide, slideParameter, refSegment_one]

private theorem slide_ref (δ : ℝ) (t : I) : slide δ t (E).val = (E).val := refSegment_ref _

private theorem slide_one_near {δ : ℝ} (hδ : 0 < δ) (p : M) (hp : ‖p - (E).val‖ ≤ δ) :
    slide δ 1 p = (E).val := by
  simp [slide, slideParameter, weight_zero hδ hp, refSegment]

variable (cutoff : RefCutoff (α := α) (ι := ι))

theorem slide_defect (t : I) (p : P) : 4 * ‖slide cutoff.radius t p.val - slide cutoff.radius t p.val * slide cutoff.radius t p.val‖ < 1 := by
  by_cases hp : ‖p.val - (E).val‖ < 2 * cutoff.radius
  · exact cutoff.defect p.val hp _
  · have he : slide cutoff.radius t p.val = p.val := by
      have hs : (slideParameter cutoff.radius t p.val : ℝ) = 1 := by
        rw [show (slideParameter cutoff.radius t p.val : ℝ) = 1 - (t : ℝ) + (t : ℝ) * (weight cutoff.radius p.val : ℝ) from rfl,
          weight_one cutoff.pos (le_of_not_gt hp)]
        change 1 - (t : ℝ) + (t : ℝ) * 1 = 1
        ring
      rw [slide, hs, refSegment_one]
    simp [he, p.property]

def slidePositioned (t : I) (y : Y) : Y := by
  let q : M := slide cutoff.radius t y.val.2.val
  have hq : 4 * ‖q - q * q‖ < 1 := slide_defect cutoff t y.val.2
  refine ⟨(y.val.1, ⟨idemFix q, idemFix_mul_self hq⟩), ?_⟩
  let e := continuousDiagonal α
  change Ctrl y.val.1 ((idemFix q).map e.toAlgHom.toRingHom)
  rw [← idemFix_map e.toAlgHom.toRingHom e.continuous hq]
  apply Ctrl.idemFix
  have he : ((E).val.map e) = (TopK.reference (Ell1 G D) ι).val := TopK.onBase e
  let φ : M →ₐ[𝕜] Matrix (ι ⊕ ι) (ι ⊕ ι) (Ell1 G D) := e.toAlgHom.mapMatrix
  change Ctrl y.val.1 (φ ((E).val + algebraMap ℝ 𝕜 (slideParameter cutoff.radius t y.val.2.val : ℝ) • (y.val.2.val - (E).val)))
  simp only [map_add, map_sub, map_smul]
  change Ctrl y.val.1 ((E).val.map e + _ • (y.val.2.val.map e - (E).val.map e))
  rw [he]
  exact (reference_controlled y.val.1).add (Ctrl.smul _ (y.property.sub (reference_controlled y.val.1)))

private theorem continuous_slidePositioned : Continuous (fun w : I × Y => slidePositioned cutoff w.1 w.2) := by
  apply Continuous.subtype_mk
  apply (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
  apply Continuous.subtype_mk
  exact continuous_idemFix_matrix ((continuous_slide cutoff.radius).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))
    (fun w => slide_defect cutoff w.1 w.2.val.2)

private theorem slidePositioned_zero (y : Y) : slidePositioned cutoff 0 y = y := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  exact (congrArg idemFix (slide_zero cutoff.radius y.val.2.val)).trans (idemFix_of_idem y.val.2.property)

theorem slidePositioned_reference (t : I) (y : Y) (hy : y.val.2 = E) :
    (slidePositioned cutoff t y).val.2 = E := by
  apply Subtype.ext
  change idemFix (slide cutoff.radius t y.val.2.val) = (E).val
  rw [hy, slide_ref, idemFix_of_idem (E).property]

def slideQuotient (t : I) (p : Q) : Q := Quotient.liftOn p
  (fun y => Quotient.mk _ (slidePositioned cutoff t y)) (fun _ _ h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact Quotient.sound (Or.inr ⟨slidePositioned_reference cutoff t _ hp,
        slidePositioned_reference cutoff t _ hq⟩))

theorem continuous_slideQuotient : Continuous (fun w : I × Q => slideQuotient cutoff w.1 w.2) := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact continuous_quotient_mk'.comp (continuous_slidePositioned cutoff)

private theorem slideQuotient_zero (p : Q) : slideQuotient cutoff 0 p = p := by
  induction p using Quotient.inductionOn with
  | _ y => exact congrArg (Quotient.mk _) (slidePositioned_zero cutoff y)

private theorem slideQuotient_base (x : Proper.Simplex G) (t : I) :
    slideQuotient cutoff t ((crossedBasepoint (α := α) (ι := ι) x) : Q) = (crossedBasepoint (α := α) (ι := ι) x) :=
  crossedMk_eq_basepoint x _ (slidePositioned_reference cutoff t _ rfl)

def fade (δ : ℝ) (p : M) : I := clip (3 / 2 - 2 * ‖p - (E).val‖ / δ)

private theorem continuous_fade (δ : ℝ) : Continuous (fade (α := α) (ι := ι) δ) :=
  continuous_clip.comp (continuous_const.sub
    (((continuous_id.sub continuous_const).norm.const_mul 2).div_const δ))

theorem fade_zero {δ : ℝ} (hδ : 0 < δ) {p : M} (hp : δ ≤ ‖p - (E).val‖) : fade δ p = 0 :=
  Subtype.ext (ramp_of_le (by linarith [(le_div_iff₀ hδ).mpr (show 2 * δ ≤ 2 * ‖p - (E).val‖ by linarith)]))

private theorem fade_ref {δ : ℝ} : fade δ (E).val = (1 : I) := Subtype.ext (ramp_of_ge (by norm_num))

theorem slidePositioned_near (y : Y) (hy : ‖y.val.2.val - (E).val‖ ≤ cutoff.radius) :
    (slidePositioned cutoff 1 y).val.2 = E := by
  apply Subtype.ext
  change idemFix (slide cutoff.radius 1 y.val.2.val) = (E).val
  rw [slide_one_near cutoff.pos _ hy, idemFix_of_idem (E).property]

def moveUnused (x : Proper.Simplex G) (y : Y) : Y := by
  let z := fun i => Proper.straight (fade cutoff.radius y.val.2.val) x (y.val.1 i)
  let r := slidePositioned cutoff 1 y
  refine ⟨(z, r.val.2), ?_⟩
  by_cases h : cutoff.radius ≤ ‖y.val.2.val - (E).val‖
  · have hz : z = y.val.1 := funext fun i => by
      change Proper.straight (fade cutoff.radius y.val.2.val) x (y.val.1 i) = _
      rw [fade_zero cutoff.pos h]
      exact Proper.val_injective (EFin.mix_zero _ _)
    change Ctrl z (embedMatrix (CrossedProduct.diagonal (α := α)) r.val.2.val)
    rw [hz]
    exact r.property
  · change Ctrl z (embedMatrix (CrossedProduct.diagonal (α := α)) r.val.2.val)
    rw [show r.val.2 = E from slidePositioned_near cutoff y (le_of_not_ge h)]
    change Ctrl z ((E).val.map (continuousDiagonal α))
    have he : (E).val.map (continuousDiagonal α) = (TopK.reference (Ell1 G D) ι).val :=
      TopK.onBase (continuousDiagonal α)
    rw [he]
    exact reference_controlled z

private theorem continuous_moveUnused (x : Proper.Simplex G) : Continuous (moveUnused cutoff x) := by
  apply Continuous.subtype_mk
  refine (continuous_pi fun i => (Proper.cont_straight x).comp
    (((continuous_fade cutoff.radius).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)))).prodMk ?_
  exact (continuous_snd.comp continuous_subtype_val).comp
    ((continuous_slidePositioned cutoff).comp (continuous_const.prodMk continuous_id))

theorem moveUnused_reference (x : Proper.Simplex G) (y : Y) (hy : y.val.2 = E) :
    (moveUnused cutoff x y).val = ((fun _ => x), E) := by
  refine Prod.ext (funext fun i => ?_) (slidePositioned_reference cutoff 1 y hy)
  change Proper.straight (fade cutoff.radius y.val.2.val) x (y.val.1 i) = x
  rw [hy, fade_ref]
  exact Proper.val_injective (EFin.mix_one _ _)

def liftProjection (x : Proper.Simplex G) (p : Q) : Y :=
  Quotient.liftOn p (moveUnused cutoff x) fun y z h => by
    rcases h with rfl | ⟨hy, hz⟩
    · rfl
    · exact Subtype.ext ((moveUnused_reference cutoff x y hy).trans
        (moveUnused_reference cutoff x z hz).symm)

theorem continuous_liftProjection (x : Proper.Simplex G) : Continuous (liftProjection cutoff x) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_moveUnused cutoff x)

private theorem liftProjection_base (x : Proper.Simplex G) :
    (liftProjection cutoff x ((crossedBasepoint (α := α) (ι := ι) x) : Q)).val = ((fun _ => x), E) :=
  moveUnused_reference cutoff x _ rfl

private theorem mk_liftProjection (x : Proper.Simplex G) (p : Q) :
    (Quotient.mk _ (liftProjection cutoff x p) : Q) = slideQuotient cutoff 1 p := by
  induction p using Quotient.inductionOn with
  | _ y =>
    apply Quotient.sound
    by_cases h : cutoff.radius ≤ ‖y.val.2.val - (E).val‖
    · apply Or.inl
      apply Subtype.ext
      refine Prod.ext (funext fun i => ?_) rfl
      change Proper.straight (fade cutoff.radius y.val.2.val) x (y.val.1 i) = y.val.1 i
      rw [fade_zero cutoff.pos h]
      exact Proper.val_injective (EFin.mix_zero _ _)
    · have hr := slidePositioned_near cutoff y (le_of_not_ge h)
      exact Or.inr ⟨hr, hr⟩

def liftCube (x : Proper.Simplex G) (p : Ω^ N Q (crossedBasepoint (α := α) (ι := ι) x)) : C(N → I, Y) :=
  ⟨fun u => liftProjection cutoff x (p u), (continuous_liftProjection cutoff x).comp p.val.continuous⟩

theorem liftCube_boundary (x : Proper.Simplex G) (p : Ω^ N Q (crossedBasepoint (α := α) (ι := ι) x))
    (u : N → I) (hu : u ∈ Cube.boundary N) :
    (liftCube cutoff x p u).val = ((fun _ => x), E) := by
  change (liftProjection cutoff x (p u)).val = _
  rw [show p u = (crossedBasepoint (α := α) (ι := ι) x) from p.property u hu]
  exact liftProjection_base cutoff x

private def continuousSlide (p : C(N → I, Q)) : C(I × (N → I), Q) := by
  let F : C(I × Q, Q) := ⟨fun w => slideQuotient cutoff w.1 w.2, continuous_slideQuotient cutoff⟩
  let J : C(I × (N → I), I × Q) := ContinuousMap.fst.prodMk (p.comp ContinuousMap.snd)
  exact F.comp J

theorem positioned_liftCube (x : Proper.Simplex G)
    (p : Ω^ N Q (crossedBasepoint (α := α) (ι := ι) x)) :
    GenLoop.Homotopic p (positionedCube x (liftCube cutoff x p)
      (fun u hu => congrArg Prod.snd (liftCube_boundary cutoff x p u hu))) := by
  let H : C(I × (N → I), Q) := continuousSlide cutoff p.val
  refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
  · intro u
    exact slideQuotient_zero cutoff (p u)
  · intro u
    exact (mk_liftProjection cutoff x (p u)).symm
  · intro t u hu
    change slideQuotient cutoff t (p u) = p u
    rw [show p u = crossedBasepoint (α := α) (ι := ι) x from p.property u hu]
    exact slideQuotient_base cutoff x t

theorem exists_positionedCube (x : Proper.Simplex G) (p : Ω^ N Q (crossedBasepoint (α := α) (ι := ι) x)) :
    ∃ f : C(N → I, Y),
      ∃ hf : ∀ u ∈ Cube.boundary N, (f u).val = ((fun _ => x), E),
        GenLoop.Homotopic p (positionedCube x f (fun u hu => congrArg Prod.snd (hf u hu))) := by
  obtain ⟨c⟩ := exists_refCutoff (α := α) (ι := ι)
  exact ⟨liftCube c x p, liftCube_boundary c x p, positioned_liftCube c x p⟩

end Bost.CoefficientAssembly
