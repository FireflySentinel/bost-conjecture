module

public import Bost.Analytic.FiniteCornerApproximation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped Classical unitInterval

namespace Bost.Analytic

theorem exists_continuousDenseLift {𝕜 V W X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : V →L[𝕜] W) (hF : Function.Injective F) (hDense : DenseRange F)
    {p : X → W} (hp : Continuous p) {E : Set X} (hE : IsClosed E) (v : V)
    (hfixed : ∀ x ∈ E, p x = F v) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : X → V, Continuous q ∧ (∀ x ∈ E, q x = v) ∧ (∀ x, ‖F (q x) - p x‖ < ε) := by
  let M (D : Finset V) := (Submodule.span 𝕜 (D : Set V)).map F.toLinearMap
  have hM : Monotone M := fun _ _ h => Submodule.map_mono (Submodule.span_mono h)
  have hDense' : Dense (⋃ D, (M D : Set W)) := by
    apply hDense.mono
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨{x}, ⟨x, Submodule.subset_span (by simp), rfl⟩⟩
  obtain ⟨D, r, _, hr, hrM, hrE, hrclose⟩ := exists_finiteCornerApproximation M hM hDense'
    (hp.sub continuous_const) hE ∅ ((M ∅).zero_mem)
    (fun x hx => sub_eq_zero.mpr (hfixed x hx)) hε
  let S := Submodule.span 𝕜 (D : Set V)
  let F' := F.toLinearMap.comp S.subtype
  have hF' : Function.Injective F' := hF.comp Subtype.val_injective
  let : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 D.finite_toSet
  let e : S ≃L[𝕜] LinearMap.range F' := (LinearEquiv.ofInjective F' hF').toContinuousLinearEquiv
  let r' (x : X) : LinearMap.range F' := ⟨r x, by
    obtain ⟨a, ha, he⟩ := hrM x
    exact ⟨⟨a, ha⟩, he⟩⟩
  let Q (x : X) : V := (e.symm (r' x)).val
  have hQ : Continuous Q := continuous_subtype_val.comp (e.symm.continuous.comp (hr.subtype_mk _))
  have hq (x : X) : F (Q x) = r x := congrArg Subtype.val (e.apply_symm_apply (r' x))
  refine ⟨fun x => Q x + v, hQ.add continuous_const, ?_, ?_⟩
  · intro x hx
    have h : Q x = 0 := hF (by rw [hq, hrE x hx, map_zero])
    change Q x + v = v
    rw [h, zero_add]
  · intro x
    change ‖F (Q x + v) - p x‖ < ε
    rw [map_add, hq]
    have he : r x + F v - p x = r x - (p x - F v) := by abel
    rw [he]
    exact hrclose x

theorem eventually_norm_lt_of_compact {V : Type*} [NormedAddCommGroup V]
    {K : Set V} (hK : IsCompact K) {f : ℕ → V → ℝ} {f₀ : V → ℝ}
    (hL : ∀ n x y, f n x ≤ f n y + dist x y)
    (hlim : ∀ x ∈ K, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    {a b : ℝ} (hab : a < b) (hbound : ∀ x ∈ K, f₀ x ≤ a) :
    ∀ᶠ n in atTop, ∀ x ∈ K, f n x < b := by
  let ε := (b - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨D, hD, hcover⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x ε)
    (fun x _ => Metric.ball_mem_nhds x hε)
  have hpoint (x : V) (hx : x ∈ D) : ∀ᶠ n in atTop, f n x < a + ε :=
    (hlim x (hD x hx)).eventually (gt_mem_nhds (by linarith [hbound x (hD x hx)]))
  have hAll : ∀ᶠ n in atTop, ∀ x ∈ D, f n x < a + ε := by
    exact (Filter.eventually_all_finset D).2 hpoint
  filter_upwards [hAll] with n hn x hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨hyD, hyx⟩ := mem_iUnion.mp hy
  have hdist : dist x y < ε := hyx
  have h := hL n x y
  have h' := hn y hyD
  dsimp only [ε] at hdist h'
  linarith

section Idempotents

variable {𝕜 A B X : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : ℕ → Type*} [∀ n, NormedRing (T n)] [∀ n, NormedAlgebra 𝕜 (T n)] [∀ n, CompleteSpace (T n)]
    (F : A →A[𝕜] B) (hF : Function.Injective F) (hDense : DenseRange F)
    (P : ∀ n, A →A[𝕜] T n) (J : ∀ n, T n →A[𝕜] B)
    (hJ : ∀ n x, J n (P n x) = F x)
    (hContract : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hLimit : ∀ x, Tendsto (fun n => ‖P n x‖) atTop (𝓝 ‖F x‖))

include hF hDense hJ hContract hLimit in
theorem exists_idempotentDenseLift {p : X → B} (hp : Continuous p) (hI : ∀ x, p x * p x = p x)
    {E : Set X} (hE : IsClosed E) (v : A) (hv : v * v = v) (hfixed : ∀ x ∈ E, p x = F v) :
    ∃ (n : ℕ) (q : X → T n) (H : I × X → B), Continuous q ∧
      (∀ x, q x * q x = q x) ∧ (∀ x ∈ E, q x = P n v) ∧ Continuous H ∧
      (∀ w, H w * H w = H w) ∧ (∀ x, H (0, x) = p x) ∧
      (∀ x, H (1, x) = J n (q x)) ∧ (∀ t x, x ∈ E → H (t, x) = p x) := by
  let R := range p
  have hR : IsCompact R := isCompact_range hp
  have he : ∀ᶠ d in 𝓝 (0 : B), ∀ a ∈ R, ‖(a + d) - (a + d) * (a + d)‖ < 1 / 8 := by
    apply hR.eventually_forall_of_forall_eventually
    rintro a ⟨x, rfl⟩
    let f (w : B × B) := w.2 + w.1
    have hf : Continuous f := continuous_snd.add continuous_fst
    have hz : ‖f (0, p x) - f (0, p x) * f (0, p x)‖ < (1 / 8 : ℝ) := by
      simp [f, hI x]
    exact ((hf.sub (hf.mul hf)).norm).continuousAt.eventually (gt_mem_nhds hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨r, hr, hrE, hrClose⟩ := exists_continuousDenseLift F.toContinuousLinearMap hF hDense hp hE v hfixed hδ
  let c (t : I) : 𝕜 := algebraMap ℝ 𝕜 (t : ℝ)
  let L (w : I × X) := p w.2 + c w.1 • (F (r w.2) - p w.2)
  have hL : Continuous L := (hp.comp continuous_snd).add
    (((algebraMap_isometry ℝ 𝕜).continuous.comp continuous_subtype_val).comp continuous_fst |>.smul
      (((F.continuous.comp hr).sub hp).comp continuous_snd))
  have hLdef (w : I × X) : ‖L w - L w * L w‖ < 1 / 8 := by
    have hc : ‖c w.1‖ ≤ 1 := by
      change ‖((w.1 : ℝ) : 𝕜)‖ ≤ 1
      rw [RCLike.norm_ofReal, abs_of_nonneg w.1.property.1]
      exact w.1.property.2
    refine hball (a := c w.1 • (F (r w.2) - p w.2)) ?_ (p w.2) ⟨w.2, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact ((norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)).trans_lt (hrClose w.2)
  have hL₀ (x : X) : L (0, x) = p x := by simp [L, c]
  have hL₁ (x : X) : L (1, x) = F (r x) := by simp [L, c]
  let d (x : X) := r x - r x * r x
  have hlim := eventually_norm_lt_of_compact (isCompact_range (hr.sub (hr.mul hr)))
    (f := fun n x => ‖P n x‖) (f₀ := fun x => ‖F x‖)
    (fun n x y => by
      calc
        ‖P n x‖ ≤ ‖P n y‖ + ‖P n x - P n y‖ := norm_le_insert' _ _
        _ ≤ ‖P n y‖ + dist x y := by rw [← map_sub, dist_eq_norm]; gcongr; exact hContract _ _)
    (fun x _ => hLimit x) (a := 1 / 8) (b := 1 / 4) (by norm_num) (by
      rintro x ⟨z, rfl⟩
      change ‖F (r z - r z * r z)‖ ≤ 1 / 8
      rw [map_sub, map_mul, ← hL₁]
      exact (hLdef (1, z)).le)
  obtain ⟨n, hn⟩ := hlim.exists
  have hsmall (x : X) : 4 * ‖P n (r x) - P n (r x) * P n (r x)‖ < 1 := by
    have hx := hn (d x) ⟨x, rfl⟩
    rw [show d x = r x - r x * r x from rfl, map_sub, map_mul] at hx
    linarith
  let q (x : X) := idemFix (P n (r x))
  let H (w : I × X) := idemFix (L w)
  have hsmall' (w : I × X) : 4 * ‖L w - L w * L w‖ < 1 := by linarith [hLdef w]
  refine ⟨n, q, H, continuous_idemFix_comp ((P n).continuous.comp hr) hsmall,
    fun x => idemFix_mul_self (hsmall x), ?_, continuous_idemFix_comp hL hsmall',
    fun w => idemFix_mul_self (hsmall' w), ?_, ?_, ?_⟩
  · intro x hx
    change idemFix (P n (r x)) = P n v
    rw [hrE x hx, idemFix_of_idem (by rw [← map_mul, hv])]
  · intro x
    change idemFix (L (0, x)) = p x
    rw [hL₀, idemFix_of_idem (hI x)]
  · intro x
    change idemFix (L (1, x)) = J n (idemFix (P n (r x)))
    rw [hL₁]
    exact ((map_idemFix (J n).toAlgHom.toRingHom.toNonUnitalRingHom (J n).continuous
      (hsmall x)).trans (congrArg idemFix (hJ n (r x)))).symm
  · intro t x hx
    change idemFix (L (t, x)) = p x
    have he : L (t, x) = p x := by
      change p x + c t • (F (r x) - p x) = p x
      rw [hrE x hx, ← hfixed x hx, sub_self, smul_zero, add_zero]
    rw [he, idemFix_of_idem (hI x)]

end Idempotents

end Bost.Analytic
