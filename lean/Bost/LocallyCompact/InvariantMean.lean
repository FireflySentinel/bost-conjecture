module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter Topology

namespace Bost.Analytic

variable {G : Type*} [Group G] [TopologicalSpace G]

structure BoundedRightUniform (f : G → ℝ) : Prop where
  bounded : ∃ C : ℝ, ∀ g, |f g| ≤ C
  uniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ h in 𝓝 (1 : G), ∀ g : G, |f (h * g) - f g| ≤ ε

namespace BoundedRightUniform

theorem const (c : ℝ) : BoundedRightUniform (fun _ : G => c) :=
  ⟨⟨|c|, fun _ => le_rfl⟩, fun _ hε => Filter.Eventually.of_forall fun _ _ => by simpa using hε.le⟩

theorem add {f k : G → ℝ} (hf : BoundedRightUniform f) (hk : BoundedRightUniform k) :
    BoundedRightUniform (fun g => f g + k g) := by
  obtain ⟨F, hF⟩ := hf.bounded
  obtain ⟨K, hK⟩ := hk.bounded
  refine ⟨⟨F + K, fun g => (abs_add_le ..).trans (add_le_add (hF g) (hK g))⟩, fun ε hε => ?_⟩
  filter_upwards [hf.uniform (ε / 2) (half_pos hε), hk.uniform (ε / 2) (half_pos hε)] with h h₁ h₂ g
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (h₁ g) (h₂ g)).trans_eq (add_halves ε))

theorem smul {f : G → ℝ} (hf : BoundedRightUniform f) (c : ℝ) :
    BoundedRightUniform (fun g => c * f g) := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine ⟨⟨|c| * C, fun g => (abs_mul c (f g)).le.trans (mul_le_mul_of_nonneg_left (hC g) (abs_nonneg c))⟩,
    fun ε hε => ?_⟩
  have hp : 0 < |c| + 1 := by positivity
  filter_upwards [hf.uniform (ε / (|c| + 1)) (div_pos hε hp)] with h hh g
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hh g) (abs_nonneg c)).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_nonneg hε.le hp.le)).trans_eq
      (by simp [mul_div_cancel₀ _ hp.ne']))

theorem compHom {H : Type*} [Group H] [TopologicalSpace H] {f : H → ℝ}
    (hf : BoundedRightUniform f) (q : G →* H) (hq : Continuous q) : BoundedRightUniform (f ∘ q) := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine ⟨⟨C, fun g => hC (q g)⟩, fun ε hε => ?_⟩
  have hh := hq.continuousAt (x := (1 : G)) |>.eventually
    (show ∀ᶠ h in 𝓝 (q 1), ∀ g, |f (h * g) - f g| ≤ ε by simpa only [map_one] using hf.uniform ε hε)
  filter_upwards [hh] with h hh' g
  simpa only [Function.comp_apply, map_mul] using hh' (q g)

variable [IsTopologicalGroup G]

theorem continuous {f : G → ℝ} (hf : BoundedRightUniform f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : ContinuousAt (fun y : G => y * x⁻¹) x := (continuous_id.mul continuous_const).continuousAt
  have hh := hc.eventually (show ∀ᶠ h in 𝓝 (x * x⁻¹), ∀ g, |f (h * g) - f g| ≤ ε / 2 by
    simpa only [mul_inv_cancel] using hf.uniform (ε / 2) (half_pos hε))
  filter_upwards [hh] with y hy
  rw [Real.dist_eq]
  exact (by simpa only [inv_mul_cancel_right] using hy x : |f y - f x| ≤ ε / 2).trans_lt (half_lt_self hε)

theorem translate {f : G → ℝ} (hf : BoundedRightUniform f) (g : G) :
    BoundedRightUniform (fun x => f (g * x)) := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine ⟨⟨C, fun x => hC (g * x)⟩, fun ε hε => ?_⟩
  have hc : ContinuousAt (fun h : G => g * h * g⁻¹) 1 :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
  have hh := hc.eventually (show ∀ᶠ h in 𝓝 (g * 1 * g⁻¹), ∀ x, |f (h * x) - f x| ≤ ε by
    simpa only [mul_one, mul_inv_cancel] using hf.uniform ε hε)
  filter_upwards [hh] with h hh' x
  simpa only [mul_assoc, inv_mul_cancel_left] using hh' (g * x)

theorem restrictTranslate (N : Subgroup G) {f : G → ℝ} (hf : BoundedRightUniform f) (g : G) :
    BoundedRightUniform (fun n : N => f (g * n)) := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine ⟨⟨C, fun n => hC (g * n)⟩, fun ε hε => ?_⟩
  have hh := (continuous_subtype_val.continuousAt (x := (1 : N))).eventually
    ((hf.translate g).uniform ε hε)
  filter_upwards [hh] with h hh' n
  exact hh' (n : G)

end BoundedRightUniform

structure InvariantRUCMean (G : Type*) [Group G] [TopologicalSpace G] where
  eval : (G → ℝ) → ℝ
  const (c : ℝ) : eval (fun _ => c) = c
  add {f k : G → ℝ} : BoundedRightUniform f → BoundedRightUniform k →
    eval (fun g => f g + k g) = eval f + eval k
  smul (c : ℝ) {f : G → ℝ} : BoundedRightUniform f → eval (fun g => c * f g) = c * eval f
  mono {f k : G → ℝ} : BoundedRightUniform f → BoundedRightUniform k → f ≤ k → eval f ≤ eval k
  left_invariant (g : G) {f : G → ℝ} : BoundedRightUniform f → eval (fun x => f (g * x)) = eval f

namespace InvariantRUCMean

theorem abs_eval_le (m : InvariantRUCMean G) {f : G → ℝ} (hf : BoundedRightUniform f) {C : ℝ}
    (hC : ∀ g, |f g| ≤ C) : |m.eval f| ≤ C := by
  rw [abs_le]
  constructor
  · exact (m.const (-C)).ge.trans <| m.mono (BoundedRightUniform.const (-C)) hf fun g => (abs_le.mp (hC g)).1
  · exact (m.mono hf (BoundedRightUniform.const C) fun g => (abs_le.mp (hC g)).2).trans (m.const C).le

theorem abs_eval_sub_le (m : InvariantRUCMean G) {f k : G → ℝ} (hf : BoundedRightUniform f)
    (hk : BoundedRightUniform k) {ε : ℝ} (h : ∀ g, |f g - k g| ≤ ε) : |m.eval f - m.eval k| ≤ ε := by
  have hr := m.abs_eval_le (hf.add (hk.smul (-1))) (C := ε) fun g => by simpa [sub_eq_add_neg] using h g
  rw [m.add hf (hk.smul (-1)), m.smul (-1) hk, neg_one_mul, ← sub_eq_add_neg] at hr
  exact hr

def pushforward {H : Type*} [Group H] [TopologicalSpace H] (m : InvariantRUCMean G)
    (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q) : InvariantRUCMean H where
  eval f := m.eval (f ∘ q)
  const := m.const
  add hf hk := m.add (hf.compHom q hq) (hk.compHom q hq)
  smul c {_} hf := m.smul c (hf.compHom q hq)
  mono hf hk hle := m.mono (hf.compHom q hq) (hk.compHom q hq) fun x => hle (q x)
  left_invariant h {f} hf := by
    obtain ⟨g, rfl⟩ := hs h
    change m.eval (fun x => f (q g * q x)) = m.eval (f ∘ q)
    have he : (fun x => f (q g * q x)) = (fun x => f (q (g * x))) :=
      funext fun x => congrArg f (map_mul q g x).symm
    rw [he]
    exact m.left_invariant g (hf.compHom q hq)

variable [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (m : InvariantRUCMean N)

def averageAt (f : G → ℝ) (g : G) : ℝ := m.eval fun n : N => f (g * n)

omit [N.Normal] in
theorem averageAt_right_mul (f : G → ℝ) (hf : BoundedRightUniform f) (g : G) (n : N) :
    m.averageAt N f (g * n) = m.averageAt N f g := by
  unfold averageAt
  simp only [mul_assoc]
  exact m.left_invariant n (hf.restrictTranslate N g)

omit [N.Normal] in
theorem averageAt_coset_eq (f : G → ℝ) (hf : BoundedRightUniform f) {g h : G}
    (he : (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk h) : m.averageAt N f g = m.averageAt N f h := by
  have hk : g⁻¹ * h ∈ N := QuotientGroup.eq.mp he
  let n : N := ⟨g⁻¹ * h, hk⟩
  have hgn : g * (n : G) = h := mul_inv_cancel_left g h
  exact hgn ▸ (m.averageAt_right_mul N f hf g n).symm

noncomputable def averageOnQuotient (f : G → ℝ) (x : G ⧸ N) : ℝ := m.averageAt N f x.out

omit [N.Normal] in
@[simp] theorem averageOnQuotient_mk (f : G → ℝ) (hf : BoundedRightUniform f) (g : G) :
    m.averageOnQuotient N f (QuotientGroup.mk g) = m.averageAt N f g :=
  m.averageAt_coset_eq N f hf (Quotient.out_eq' (QuotientGroup.mk g))

theorem boundedRightUniform_averageOnQuotient {f : G → ℝ} (hf : BoundedRightUniform f) :
    BoundedRightUniform (m.averageOnQuotient N f) := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine ⟨⟨C, fun x => m.abs_eval_le (hf.restrictTranslate N x.out) fun n => hC _⟩, fun ε hε => ?_⟩
  have hn : 𝓝 (1 : G ⧸ N) = map (QuotientGroup.mk : G → G ⧸ N) (𝓝 (1 : G)) :=
    QuotientGroup.nhds_eq (N := N) (1 : G)
  rw [hn, eventually_map]
  filter_upwards [hf.uniform ε hε] with h hh x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_mul, m.averageOnQuotient_mk N f hf, m.averageOnQuotient_mk N f hf]
  exact m.abs_eval_sub_le (hf.restrictTranslate N (h * g)) (hf.restrictTranslate N g)
    fun n => by simpa only [mul_assoc] using hh (g * n)

noncomputable def extension (mQ : InvariantRUCMean (G ⧸ N)) : InvariantRUCMean G where
  eval f := mQ.eval (m.averageOnQuotient N f)
  const c := by
    have he : m.averageOnQuotient N (fun _ => c) = fun _ => c := funext fun _ => m.const c
    exact (congrArg mQ.eval he).trans (mQ.const c)
  add {f k} hf hk := by
    have he : m.averageOnQuotient N (fun g => f g + k g) = fun x =>
        m.averageOnQuotient N f x + m.averageOnQuotient N k x :=
      funext fun x => m.add (hf.restrictTranslate N x.out) (hk.restrictTranslate N x.out)
    exact (congrArg mQ.eval he).trans
      (mQ.add (m.boundedRightUniform_averageOnQuotient N hf) (m.boundedRightUniform_averageOnQuotient N hk))
  smul c {f} hf := by
    have he : m.averageOnQuotient N (fun g => c * f g) = fun x => c * m.averageOnQuotient N f x :=
      funext fun x => m.smul c (hf.restrictTranslate N x.out)
    exact (congrArg mQ.eval he).trans (mQ.smul c (m.boundedRightUniform_averageOnQuotient N hf))
  mono hf hk hf_le := mQ.mono (m.boundedRightUniform_averageOnQuotient N hf)
    (m.boundedRightUniform_averageOnQuotient N hk) fun x =>
      m.mono (hf.restrictTranslate N x.out) (hk.restrictTranslate N x.out) fun n => hf_le (x.out * n)
  left_invariant g {f} hf := by
    have he : m.averageOnQuotient N (fun x => f (g * x)) = fun x =>
        m.averageOnQuotient N f ((QuotientGroup.mk g : G ⧸ N) * x) := by
      funext x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      rw [m.averageOnQuotient_mk N _ (hf.translate g), ← QuotientGroup.mk_mul, m.averageOnQuotient_mk N f hf]
      simp only [averageAt, mul_assoc]
    exact (congrArg mQ.eval he).trans
      (mQ.left_invariant (QuotientGroup.mk g) (m.boundedRightUniform_averageOnQuotient N hf))

noncomputable def kernelExtension {H : Type*} [Group H] [TopologicalSpace H] (q : G →* H)
    (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (mK : InvariantRUCMean q.ker) (mQ : InvariantRUCMean H) : InvariantRUCMean G := by
  let e := QuotientGroup.liftEquiv q.ker hs rfl
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk q.ker).continuous_iff.mpr hq
  have heo : IsOpenMap e := by
    intro A hA
    have heq : e '' A = q '' ((QuotientGroup.mk : G → G ⧸ q.ker) ⁻¹' A) := by
      ext h
      constructor
      · rintro ⟨a, ha, heq⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
        exact ⟨g, ha, heq⟩
      · rintro ⟨g, hg, heq⟩
        exact ⟨QuotientGroup.mk g, hg, heq⟩
    rw [heq]
    exact ho _ (hA.preimage QuotientGroup.continuous_mk)
  let E := e.toEquiv.toHomeomorphOfContinuousOpen he heo
  exact mK.extension q.ker (mQ.pushforward e.symm.toMonoidHom E.symm.continuous e.symm.surjective)

end InvariantRUCMean
end Bost.Analytic
