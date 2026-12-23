module

public import Bost.TopSide.Separable
public import Bost.LocallyCompact.C0Action
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

noncomputable section
open scoped ZeroAtInfty Pointwise
open Filter Set Topology TopologicalSpace
open scoped Set.Notation

namespace Bost.TopSide

structure EquivariantHomotopy (G : Type*) {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [SMul G Z] [SMul G X] (f₀ f₁ : C(Z, X)) extends ContinuousMap.Homotopy f₀ f₁ where
  map_smul' : ∀ (t : unitInterval) (g : G) (z : Z), toFun (t, g • z) = g • toFun (t, z)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

def modelBall : Set (WeakDual ℝ C₀(G, ℝ)) :=
  {φ | (∀ f : C₀(G, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ φ f) ∧ ∀ f : C₀(G, ℝ), ‖φ f‖ ≤ ‖f‖}

def IsMassive (φ : WeakDual ℝ C₀(G, ℝ)) : Prop :=
  ∃ f : C₀(G, ℝ), HasCompactSupport f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ 1 / 2 < φ f

def modelSet : Set (WeakDual ℝ C₀(G, ℝ)) := modelBall G ∩ {φ | IsMassive G φ}

def Model : Type _ := {φ : WeakDual ℝ C₀(G, ℝ) // φ ∈ modelSet G}

instance : TopologicalSpace (Model G) := instTopologicalSpaceSubtype

variable {G}

def translate (g : G) : C₀(G, ℝ) →L[ℝ] C₀(G, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => Bost.Analytic.zeroAtInftyAction (𝕜 := ℝ) (X := G) (A := ℝ) g⁻¹ f
      map_add' := fun f h => map_add _ f h
      map_smul' := fun c f =>
        (Bost.Analytic.zeroAtInftyAction (𝕜 := ℝ) (X := G) (A := ℝ)).smul_toMonoidHom g⁻¹ c f }
    1 (fun f => by
      rw [one_mul]
      exact ((Bost.Analytic.zeroAtInftyAction (𝕜 := ℝ) (X := G) (A := ℝ)).norm_toMonoidHom
        g⁻¹ f).le)

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem translate_apply (g : G) (f : C₀(G, ℝ)) (x : G) : translate g f x = f (g * x) := by
  change Bost.Analytic.zeroAtInftyAction (𝕜 := ℝ) (X := G) (A := ℝ) g⁻¹ f x = f (g * x)
  rw [Bost.Analytic.zeroAtInftyAction_apply, inv_inv, smul_eq_mul]

omit [LocallyCompactSpace G] [T2Space G] in
theorem norm_translate (g : G) (f : C₀(G, ℝ)) : ‖translate g f‖ = ‖f‖ :=
  (Bost.Analytic.zeroAtInftyAction (𝕜 := ℝ) (X := G) (A := ℝ)).norm_toMonoidHom g⁻¹ f

omit [LocallyCompactSpace G] [T2Space G] in
theorem translate_mul (g h : G) (f : C₀(G, ℝ)) :
    translate (g * h) f = translate h (translate g f) := by
  ext x
  simp [mul_assoc]

omit [LocallyCompactSpace G] [T2Space G] in
theorem translate_one (f : C₀(G, ℝ)) : translate (1 : G) f = f := by
  ext x
  simp

omit [LocallyCompactSpace G] [T2Space G] in
theorem hasCompactSupport_translate (g : G) {f : C₀(G, ℝ)} (hf : HasCompactSupport f) :
    HasCompactSupport (translate g f) := by
  have : (translate g f : G → ℝ) = f ∘ (Homeomorph.mulLeft g) := funext fun x => translate_apply g f x
  rw [this]
  exact hf.comp_homeomorph _

omit [T2Space G] in
theorem continuous_translate (f : C₀(G, ℝ)) : Continuous fun g : G => translate g f :=
  (IsometricAction.StronglyContinuous.continuous_orbit
    (α := Bost.Analytic.zeroAtInftyAction (𝕜 := ℝ) (X := G) (A := ℝ)) f).comp continuous_inv

def dualTranslate (g : G) (φ : WeakDual ℝ C₀(G, ℝ)) : WeakDual ℝ C₀(G, ℝ) :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (translate g))

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem dualTranslate_apply (g : G) (φ : WeakDual ℝ C₀(G, ℝ)) (f : C₀(G, ℝ)) :
    dualTranslate g φ f = φ (translate g f) := rfl

omit [LocallyCompactSpace G] [T2Space G] in
theorem dualTranslate_mem {g : G} {φ : WeakDual ℝ C₀(G, ℝ)} (hφ : φ ∈ modelSet G) :
    dualTranslate g φ ∈ modelSet G := by
  obtain ⟨⟨hpos, hnorm⟩, f, hfc, hf01, hf⟩ := hφ
  refine ⟨⟨fun k hk => ?_, fun k => ?_⟩, translate g⁻¹ f, hasCompactSupport_translate _ hfc,
    fun x => ?_, ?_⟩
  · exact hpos _ fun x => by simpa using hk (g * x)
  · rw [dualTranslate_apply, ← norm_translate g k]
    exact hnorm _
  · simpa using hf01 (g⁻¹ * x)
  · rw [dualTranslate_apply, ← translate_mul, inv_mul_cancel, translate_one]
    exact hf

instance : MulAction G (Model G) where
  smul g φ := ⟨dualTranslate g φ.1, dualTranslate_mem φ.2⟩
  one_smul φ := Subtype.ext <| DFunLike.ext _ _ fun f => by
    change φ.1 (translate 1 f) = φ.1 f
    rw [translate_one]
  mul_smul g h φ := Subtype.ext <| DFunLike.ext _ _ fun f => by
    change φ.1 (translate (g * h) f) = φ.1 (translate h (translate g f))
    rw [translate_mul]

omit [LocallyCompactSpace G] [T2Space G] in
theorem Model.smul_apply (g : G) (φ : Model G) (f : C₀(G, ℝ)) :
    (g • φ).1 f = φ.1 (translate g f) := rfl

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem continuous_eval_of_bounded {T : Type*} [TopologicalSpace T] {φ : T → WeakDual ℝ C₀(G, ℝ)}
    {v : T → C₀(G, ℝ)} (hφ : Continuous φ) (hv : Continuous v) (hb : ∀ t f, ‖φ t f‖ ≤ ‖f‖) :
    Continuous fun t => φ t (v t) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  have h₁ : Tendsto (fun t => φ t (v t - v t₀)) (𝓝 t₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => hb t _) ?_
    have : Tendsto (fun t => v t - v t₀) (𝓝 t₀) (𝓝 (v t₀ - v t₀)) :=
      (hv.tendsto t₀).sub tendsto_const_nhds
    rw [sub_self] at this
    exact this.norm.trans (by rw [norm_zero])
  have h₂ : Tendsto (fun t => φ t (v t₀)) (𝓝 t₀) (𝓝 (φ t₀ (v t₀))) :=
    ((WeakDual.eval_continuous (v t₀)).comp hφ).tendsto t₀
  have := h₁.add h₂
  rw [zero_add] at this
  refine this.congr fun t => ?_
  rw [← map_add, sub_add_cancel]

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem Model.continuous_val : Continuous (Subtype.val : Model G → WeakDual ℝ C₀(G, ℝ)) :=
  continuous_subtype_val

instance : ContinuousSMul G (Model G) where
  continuous_smul := by
    refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun f => ?_) _
    change Continuous fun p : G × Model G => p.2.1 (translate p.1 f)
    exact continuous_eval_of_bounded (Model.continuous_val.comp continuous_snd)
      ((continuous_translate f).comp continuous_fst) (fun p k => p.2.2.1.2 k)

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem isClosed_modelBall : IsClosed (modelBall G) := by
  change IsClosed ({φ : WeakDual ℝ C₀(G, ℝ) | ∀ f : C₀(G, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ φ f} ∩
    {φ : WeakDual ℝ C₀(G, ℝ) | ∀ f : C₀(G, ℝ), ‖φ f‖ ≤ ‖f‖})
  refine IsClosed.inter ?_ ?_
  · have : {φ : WeakDual ℝ C₀(G, ℝ) | ∀ f : C₀(G, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ φ f} =
        ⋂ f : C₀(G, ℝ), ⋂ (_ : ∀ x, 0 ≤ f x), {φ | 0 ≤ φ f} := by
      ext φ
      simp only [mem_ofPred_eq, mem_iInter]
    rw [this]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_le continuous_const (WeakDual.eval_continuous f)
  · have : {φ : WeakDual ℝ C₀(G, ℝ) | ∀ f : C₀(G, ℝ), ‖φ f‖ ≤ ‖f‖} =
        ⋂ f : C₀(G, ℝ), {φ | ‖φ f‖ ≤ ‖f‖} := by
      ext φ
      simp only [mem_ofPred_eq, mem_iInter]
    rw [this]
    exact isClosed_iInter fun f =>
      isClosed_le (WeakDual.eval_continuous f).norm continuous_const

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem isCompact_modelBall : IsCompact (modelBall G) := by
  refine (WeakDual.isCompact_polar ℝ (s := Metric.closedBall (0 : C₀(G, ℝ)) 1)
    (Metric.closedBall_mem_nhds 0 one_pos)).of_isClosed_subset isClosed_modelBall ?_
  intro φ hφ f hf
  exact (hφ.2 f).trans (by simpa using hf)

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem isOpen_massive : IsOpen {φ : WeakDual ℝ C₀(G, ℝ) | IsMassive G φ} := by
  have : {φ : WeakDual ℝ C₀(G, ℝ) | IsMassive G φ} =
      ⋃ f : C₀(G, ℝ), ⋃ (_ : HasCompactSupport f), ⋃ (_ : ∀ x, f x ∈ Icc (0 : ℝ) 1),
        {φ | 1 / 2 < φ f} := by
    ext φ
    simp only [IsMassive, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [this]
  exact isOpen_iUnion fun f => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (WeakDual.eval_continuous f)

instance : T2Space (Model G) := instT2SpaceSubtype

instance : LocallyCompactSpace (Model G) := by
  have hsub : modelSet G ⊆ modelBall G := inter_subset_left
  have : CompactSpace (modelBall G) := isCompact_iff_compactSpace.mp isCompact_modelBall
  have hopen : IsOpen (modelBall G ↓∩ modelSet G) := by
    have : (modelBall G ↓∩ modelSet G) = Subtype.val ⁻¹' {φ | IsMassive G φ} := by
      ext φ
      simp [modelSet]
    rw [this]
    exact isOpen_massive.preimage continuous_subtype_val
  exact (Topology.IsOpenEmbedding.inclusion hsub hopen).locallyCompactSpace

omit [LocallyCompactSpace G] [T2Space G] in
theorem Model.mem_of_massive {φ : Model G} {g : G} {f₁ f₂ : C₀(G, ℝ)}
    (h₁ : ∀ x, f₁ x ∈ Icc (0 : ℝ) 1) (h₂ : ∀ x, f₂ x ∈ Icc (0 : ℝ) 1)
    (hφ₁ : 1 / 2 < (g • φ).1 f₁) (hφ₂ : 1 / 2 < φ.1 f₂) :
    g ∈ tsupport f₁ * (tsupport f₂)⁻¹ := by
  by_contra hg
  have hdisj : ∀ x, f₂ x = 0 ∨ f₁ (g * x) = 0 := by
    intro x
    by_contra h
    push Not at h
    apply hg
    refine Set.mem_mul.mpr ⟨g * x, subset_tsupport _ h.2, x⁻¹, ?_, by group⟩
    rw [Set.mem_inv, inv_inv]
    exact subset_tsupport _ h.1
  have hle : ‖f₂ + translate g f₁‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => ?_
    change ‖f₂ x + translate g f₁ x‖ ≤ 1
    rw [translate_apply, Real.norm_eq_abs]
    rcases hdisj x with h | h
    · rw [h, zero_add, abs_of_nonneg (h₁ _).1]
      exact (h₁ _).2
    · rw [h, add_zero, abs_of_nonneg (h₂ _).1]
      exact (h₂ _).2
  have hb := (φ.2.1.2 (f₂ + translate g f₁)).trans hle
  rw [map_add, Real.norm_eq_abs] at hb
  have h' : (g • φ).1 f₁ = φ.1 (translate g f₁) := rfl
  linarith [le_abs_self (φ.1 f₂ + φ.1 (translate g f₁))]

instance : ProperSMul G (Model G) := by
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr
    ⟨inferInstance, fun 𝒰 x₁ x₂ h => ?_⟩
  obtain ⟨f₁, hc₁, h₁, hx₁⟩ := x₁.2.2
  obtain ⟨f₂, hc₂, h₂, hx₂⟩ := x₂.2.2
  have hev₁ : ∀ᶠ p in (𝒰 : Filter (G × Model G)), 1 / 2 < (p.1 • p.2).1 f₁ :=
    ((continuous_fst.tendsto _).comp h).eventually
      ((isOpen_lt continuous_const
        ((WeakDual.eval_continuous f₁).comp Model.continuous_val)).mem_nhds hx₁)
  have hev₂ : ∀ᶠ p in (𝒰 : Filter (G × Model G)), 1 / 2 < p.2.1 f₂ :=
    ((continuous_snd.tendsto _).comp h).eventually
      ((isOpen_lt continuous_const
        ((WeakDual.eval_continuous f₂).comp Model.continuous_val)).mem_nhds hx₂)
  have hK : IsCompact (tsupport f₁ * (tsupport f₂)⁻¹) := hc₁.mul hc₂.inv
  have hmem : ∀ᶠ p in (𝒰 : Filter (G × Model G)), p.1 ∈ tsupport f₁ * (tsupport f₂)⁻¹ :=
    (hev₁.and hev₂).mono fun p hp => Model.mem_of_massive h₁ h₂ hp.1 hp.2
  obtain ⟨g, -, hg⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map Prod.fst 𝒰)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact hmem)
  exact ⟨g, by rw [Ultrafilter.coe_map] at hg; exact hg⟩

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem segment_mem (t : unitInterval) (φ ψ : Model G) :
    (1 - (t : ℝ)) • φ.1 + (t : ℝ) • ψ.1 ∈ modelSet G := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have happ : ∀ k, ((1 - (t : ℝ)) • φ.1 + (t : ℝ) • ψ.1) k = (1 - t) * φ.1 k + t * ψ.1 k :=
    fun k => rfl
  obtain ⟨⟨hφp, hφn⟩, k₀, hc₀, h₀, hk₀⟩ := φ.2
  obtain ⟨⟨hψp, hψn⟩, k₁, hc₁, h₁, hk₁⟩ := ψ.2
  refine ⟨⟨fun k hk => ?_, fun k => ?_⟩, ?_⟩
  · rw [happ]
    exact add_nonneg (mul_nonneg (by linarith) (hφp k hk)) (mul_nonneg ht0 (hψp k hk))
  · rw [happ]
    calc ‖(1 - (t : ℝ)) * φ.1 k + t * ψ.1 k‖ ≤ ‖(1 - (t : ℝ)) * φ.1 k‖ + ‖(t : ℝ) * ψ.1 k‖ :=
          norm_add_le _ _
      _ = (1 - t) * ‖φ.1 k‖ + t * ‖ψ.1 k‖ := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t),
            Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * ‖k‖ + t * ‖k‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hφn k) (by linarith))
            (mul_le_mul_of_nonneg_left (hψn k) ht0)
      _ = ‖k‖ := by ring
  · let k : C₀(G, ℝ) :=
      { toFun := fun x => max (k₀ x) (k₁ x)
        continuous_toFun := by fun_prop
        zero_at_infty' := by
          simpa only [max_self] using (ZeroAtInftyContinuousMapClass.zero_at_infty k₀).max
            (ZeroAtInftyContinuousMapClass.zero_at_infty k₁) }
    have hk : ∀ x, k x = max (k₀ x) (k₁ x) := fun x => rfl
    have hkc : HasCompactSupport k := hc₀.comp₂_left hc₁ (max_self 0)
    have hge (θ : WeakDual ℝ C₀(G, ℝ)) (hθ : ∀ f : C₀(G, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ θ f)
        (k' : C₀(G, ℝ)) (hk' : ∀ x, k' x ≤ k x) : θ k' ≤ θ k := by
      have := hθ (k - k') fun x => by simpa using hk' x
      rw [map_sub] at this
      linarith
    have ha : 1 / 2 < φ.1 k := hk₀.trans_le (hge φ.1 hφp k₀ fun x => by rw [hk]; exact le_max_left _ _)
    have hb : 1 / 2 < ψ.1 k := hk₁.trans_le (hge ψ.1 hψp k₁ fun x => by rw [hk]; exact le_max_right _ _)
    refine ⟨k, hkc, fun x => ⟨by rw [hk]; exact le_max_of_le_left (h₀ x).1,
      by rw [hk]; exact max_le (h₀ x).2 (h₁ x).2⟩, ?_⟩
    rw [happ]
    have hm := lt_min ha hb
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (φ.1 k) (ψ.1 k)) (by linarith : (0 : ℝ) ≤ 1 - t),
      mul_le_mul_of_nonneg_left (min_le_right (φ.1 k) (ψ.1 k)) ht0]

def Model.segment (t : unitInterval) (φ ψ : Model G) : Model G :=
  ⟨(1 - (t : ℝ)) • φ.1 + (t : ℝ) • ψ.1, segment_mem t φ ψ⟩

omit [LocallyCompactSpace G] [T2Space G] in
theorem Model.smul_segment (g : G) (t : unitInterval) (φ ψ : Model G) :
    g • Model.segment t φ ψ = Model.segment t (g • φ) (g • ψ) := rfl

def Model.homotopy {Z : Type*} [TopologicalSpace Z] [MulAction G Z] (f₀ f₁ : C(Z, Model G))
    (h₀ : ∀ (g : G) (z : Z), f₀ (g • z) = g • f₀ z) (h₁ : ∀ (g : G) (z : Z), f₁ (g • z) = g • f₁ z) :
    EquivariantHomotopy G f₀ f₁ where
  toFun p := Model.segment p.1 (f₀ p.2) (f₁ p.2)
  continuous_toFun := by
    refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun k => ?_) _
    change Continuous fun p : unitInterval × Z =>
      (1 - (p.1 : ℝ)) * (f₀ p.2).1 k + p.1 * (f₁ p.2).1 k
    have hc (f : C(Z, Model G)) : Continuous fun p : unitInterval × Z => (f p.2).1 k :=
      ((WeakDual.eval_continuous k).comp Model.continuous_val).comp (f.continuous.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × Z => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul (hc f₀)).add (ht.mul (hc f₁))
  map_zero_left z := Subtype.ext (by simp [Model.segment])
  map_one_left z := Subtype.ext (by simp [Model.segment])
  map_smul' t g z := by
    change Model.segment t (f₀ (g • z)) (f₁ (g • z)) = g • Model.segment t (f₀ z) (f₁ z)
    rw [h₀, h₁, Model.smul_segment]

variable [SecondCountableTopology G]

instance : SecondCountableTopology (Model G) := by
  have hsub : modelSet G ⊆ modelBall G := inter_subset_left
  have : CompactSpace (modelBall G) := isCompact_iff_compactSpace.mp isCompact_modelBall
  have : MetrizableSpace (modelBall G) :=
    WeakDual.metrizable_of_isCompact ℝ C₀(G, ℝ) _ isCompact_modelBall
  exact (Topology.IsEmbedding.inclusion hsub).secondCountableTopology

end Bost.TopSide
