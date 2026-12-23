module

public import Bost.LocallyCompact.WeightedBanachPair
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap Set
open scoped Topology

namespace Bost.Analytic

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

namespace BanachPair

variable (E : BanachPair 𝕜 B)

theorem continuous_rankOne : Continuous fun z : E.Right × E.Left => E.rankOne z.1 z.2 := by
  apply Continuous.prodMk
  · exact (((ContinuousLinearMap.compL 𝕜 E.Left B E.Left).continuous.comp
      ((((ContinuousLinearMap.compL 𝕜 B (E.Left →L[𝕜] E.Left) E.Left).flip E.left).continuous.comp
        (ContinuousLinearMap.apply 𝕜 E.Left).continuous).comp continuous_snd)).clm_apply
      (E.pairing.flip.continuous.comp continuous_fst))
  · exact (((ContinuousLinearMap.compL 𝕜 E.Right B E.Right).continuous.comp
      ((((ContinuousLinearMap.compL 𝕜 B (E.Right →L[𝕜] E.Right) E.Right).flip E.right).continuous.comp
        (ContinuousLinearMap.apply 𝕜 E.Right).continuous).comp continuous_fst)).clm_apply
      (E.pairing.continuous.comp continuous_snd))

theorem norm_rankOne_le (x : E.Right) (y : E.Left) :
    ‖E.rankOne x y‖ ≤ max ‖E.left‖ ‖E.right‖ * ‖x‖ * ‖y‖ := by
  change max ‖(E.rankOne x y).1‖ ‖(E.rankOne x y).2‖ ≤ _
  apply max_le <;> apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  · intro z
    rw [E.rankOne_left]
    calc
      _ ≤ (‖E.left‖ * ‖E.pairing z x‖) * ‖y‖ := (le_opNorm _ _).trans <|
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ ≤ (max ‖E.left‖ ‖E.right‖ * (‖z‖ * ‖x‖)) * ‖y‖ := by
        gcongr
        · exact le_max_left _ _
        · exact E.pairing_bound z x
      _ = _ := by ring
  · intro z
    rw [E.rankOne_right]
    calc
      _ ≤ (‖E.right‖ * ‖E.pairing y z‖) * ‖x‖ := (le_opNorm _ _).trans <|
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ ≤ (max ‖E.left‖ ‖E.right‖ * (‖y‖ * ‖z‖)) * ‖x‖ := by
        gcongr
        · exact le_max_right _ _
        · exact E.pairing_bound y z
      _ = _ := by ring

def rankOneLinear (x : E.Right) : E.Left →ₗ[𝕜] E.compactOperators where
  toFun y := ⟨E.rankOne x y, E.rankOne_mem_compact x y⟩
  map_add' y z := by
    apply Subtype.ext
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro v
    · change E.left (E.pairing v x) (y + z) = E.left (E.pairing v x) y + E.left (E.pairing v x) z
      exact map_add _ _ _
    · change E.right (E.pairing (y + z) v) x = E.right (E.pairing y v) x + E.right (E.pairing z v) x
      simp only [map_add, _root_.add_apply]
  map_smul' r y := by
    apply Subtype.ext
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro v
    · change E.left (E.pairing v x) (r • y) = r • E.left (E.pairing v x) y
      exact map_smul _ _ _
    · change E.right (E.pairing (r • y) v) x = r • E.right (E.pairing y v) x
      simp only [map_smul, _root_.smul_apply]

def rankOneCLM : E.Right →L[𝕜] E.Left →L[𝕜] E.compactOperators := by
  let F : E.Right →ₗ[𝕜] E.Left →ₗ[𝕜] E.compactOperators :=
    { toFun := E.rankOneLinear
      map_add' := fun x y => by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro v
        · change E.left (E.pairing v (x + y)) z = E.left (E.pairing v x) z + E.left (E.pairing v y) z
          simp only [map_add, _root_.add_apply]
        · change E.right (E.pairing z v) (x + y) = E.right (E.pairing z v) x + E.right (E.pairing z v) y
          exact map_add _ _ _
      map_smul' := fun r x => by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro v
        · change E.left (E.pairing v (r • x)) z = r • E.left (E.pairing v x) z
          simp only [map_smul, _root_.smul_apply]
        · change E.right (E.pairing z v) (r • x) = r • E.right (E.pairing z v) x
          exact map_smul _ _ _ }
  exact F.mkContinuous₂ _ (E.norm_rankOne_le)

@[simp] theorem rankOneCLM_val (x : E.Right) (y : E.Left) : (E.rankOneCLM x y).val = E.rankOne x y := rfl

theorem continuous_compact_image {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (U : X → E.Operator →L[𝕜] V)
    (hU : ∀ t, ‖U t‖ ≤ 1) (hrank : ∀ x y, Continuous fun t => U t (E.rankOne x y))
    {k : E.Operator} (hk : k ∈ E.compactOperators) : Continuous fun t => U t k := by
  let S : Submodule 𝕜 E.Operator :=
    { carrier := { l | Continuous fun t => U t l }
      zero_mem' := by simpa only [mem_ofPred_eq, map_zero] using (continuous_const : Continuous fun _ : X => (0 : V))
      add_mem' := fun {k l} h₁ h₂ => by
        change Continuous (fun t => U t k) at h₁
        change Continuous (fun t => U t l) at h₂
        change Continuous (fun t => U t (k + l))
        simp only [map_add]
        exact h₁.add h₂
      smul_mem' := fun s l hl => by
        change Continuous (fun t => U t l) at hl
        change Continuous (fun t => U t (s • l))
        simp only [map_smul]
        exact hl.const_smul s }
  have hspan : Submodule.span 𝕜 (range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact hrank x y
  have hk' : k ∈ closure (S : Set E.Operator) := closure_mono hspan hk
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨l, hl, hlk⟩ := Metric.mem_closure_iff.mp hk' (ε / 4) (by positivity)
  have hclose (t : X) : dist (U t k) (U t l) < ε / 4 := by
    rw [dist_eq_norm, ← map_sub]
    exact (((U t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hU t))).trans_lt <|
      by simpa only [dist_comm l k, dist_eq_norm] using hlk
  have hlc : Continuous fun t => U t l := hl
  filter_upwards [Metric.continuousAt_iff'.mp (hlc.continuousAt (x := t₀)) (ε / 2) (half_pos hε)] with t ht
  have h₁ := dist_triangle (U t k) (U t l) (U t₀ k)
  have h₂ := dist_triangle (U t l) (U t₀ l) (U t₀ k)
  have h₃ := hclose t
  have h₄ : dist (U t₀ l) (U t₀ k) < ε / 4 := (dist_comm (U t₀ l) (U t₀ k)).trans_lt (hclose t₀)
  linarith

end BanachPair

namespace WeightedBanachPairAction

variable {E : BanachPair 𝕜 B} {L : ContinuousLength G} {β : G →* (B ≃+* B)}
    (U : WeightedBanachPairAction L E β)

private theorem conjugate_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (ρ : WeightedAction (𝕜 := 𝕜) L V) (g : G) (T : V →L[𝕜] V) :
    ‖conjugate ρ.action g T‖ ≤ L.weight g ^ 2 * ‖T‖ := by
  have hw : 0 ≤ L.weight g := (Real.exp_pos _).le
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  intro x
  change ‖ρ.action g (T (ρ.action g⁻¹ x))‖ ≤ _
  refine (ρ.growth _ _).trans ?_
  calc
    _ ≤ L.weight g * (‖T‖ * (L.weight g * ‖x‖)) :=
      mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ρ.inverse_growth _ _) (norm_nonneg _))) hw
    _ = _ := by ring

theorem translate_norm_le (g : G) (T : E.Operator) : ‖U.translate g T‖ ≤ L.weight g ^ 2 * ‖T‖ := by
  change max ‖conjugate U.leftAction.action g T.1‖ ‖conjugate U.rightAction.action g T.2‖ ≤
    L.weight g ^ 2 * max ‖T.1‖ ‖T.2‖
  exact max_le ((conjugate_norm_le U.leftAction g T.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))
    ((conjugate_norm_le U.rightAction g T.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)))

theorem continuous_translate_compact
    {T : E.Operator} (hT : T ∈ E.compactOperators) : Continuous fun g => U.translate g T := by
  let A (g : G) : E.Operator →L[𝕜] E.Operator := algebraMap ℝ 𝕜 ((L.weight g ^ 2)⁻¹) • U.translate g
  have hw : Continuous (fun g : G => L.weight g ^ 2) := (Real.continuous_exp.comp L.continuous_toFun).pow 2
  have hw' : Continuous (fun g : G => algebraMap ℝ 𝕜 (L.weight g ^ 2)) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp hw
  have hp (g : G) : 0 < L.weight g ^ 2 := pow_pos (Real.exp_pos _) 2
  have hA (g : G) : ‖A g‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖algebraMap ℝ 𝕜 ((L.weight g ^ 2)⁻¹) • U.translate g T‖ ≤ 1 * ‖T‖
    rw [norm_smul, (algebraMap_isometry ℝ 𝕜).norm_map_of_map_zero (map_zero _),
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hp g).le), one_mul]
    exact (mul_le_mul_of_nonneg_left (U.translate_norm_le g T) (inv_nonneg.mpr (hp g).le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ (hp g).ne', one_mul])
  have hRank (x : E.Right) (y : E.Left) : Continuous (fun g => A g (E.rankOne x y)) := by
    have h := E.continuous_rankOne.comp ((U.rightAction.continuous_orbit x).prodMk (U.leftAction.continuous_orbit y))
    simp only [A, _root_.smul_apply, U.translate_rankOne]
    exact ((algebraMap_isometry ℝ 𝕜).continuous.comp (hw.inv₀ fun g => (hp g).ne')).smul h
  have h : Continuous (fun g => algebraMap ℝ 𝕜 (L.weight g ^ 2) • A g T) :=
    hw'.smul (E.continuous_compact_image A hA hRank hT)
  have he (g : G) : algebraMap ℝ 𝕜 (L.weight g ^ 2) • A g T = U.translate g T := by
    simp only [A, _root_.smul_apply, smul_smul, ← map_mul, mul_inv_cancel₀ (hp g).ne', map_one, one_smul]
  exact h.congr he

theorem continuous_translate_compact_uncurry :
    Continuous fun z : G × E.compactOperators => U.translate z.1 z.2.val := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hw : ContinuousAt (fun z : G × E.compactOperators => L.weight z.1 ^ 2) p :=
    (((Real.continuous_exp.comp L.continuous_toFun).pow 2).comp continuous_fst).continuousAt
  have hn : Tendsto (fun z : G × E.compactOperators => ‖z.2.val - p.2.val‖) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun z : G × E.compactOperators => ‖z.2.val - p.2.val‖) :=
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
    simpa only [sub_self, norm_zero] using (h.continuousAt (x := p)).tendsto
  have hb : Tendsto (fun z : G × E.compactOperators => L.weight z.1 ^ 2 * ‖z.2.val - p.2.val‖) (𝓝 p) (𝓝 0) := by
    simpa only [mul_zero] using hw.tendsto.mul hn
  have hzero : Tendsto (fun z : G × E.compactOperators => U.translate z.1 (z.2.val - p.2.val)) (𝓝 p) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun z => U.translate_norm_le z.1 _) hb)
  have ho := ((U.continuous_translate_compact p.2.property).comp continuous_fst).continuousAt (x := p)
  change Tendsto (fun q : G × E.compactOperators => U.translate q.1 q.2.val) (𝓝 p) (𝓝 (U.translate p.1 p.2.val))
  simpa only [Function.comp_apply, map_sub, sub_add_cancel, zero_add] using hzero.add ho.tendsto

end WeightedBanachPairAction
end Bost.Analytic
