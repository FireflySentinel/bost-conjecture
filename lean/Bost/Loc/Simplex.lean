import Bost.Transfer

/-!
# The infinite simplex: distance, convexity, thresholds and the locally constant labels
-/

open scoped BigOperators unitInterval Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Bost

universe u

namespace EFin
variable {G : Type u} [Group G]

@[ext] theorem ext {x y : EFin G} (h : ∀ g, x.1 g = y.1 g) : x = y := Subtype.ext (funext h)

theorem nonneg (x : EFin G) (g : G) : 0 ≤ x.1 g := x.2.1 g
theorem finite_supp (x : EFin G) : x.1.support.Finite := x.2.2.1
theorem sum_eq (x : EFin G) : ∑ᶠ g, x.1 g = 1 := x.2.2.2

theorem finite_supp_sub (x y : EFin G) : (fun h => x.1 h - y.1 h).support.Finite :=
  (x.finite_supp.union y.finite_supp).subset (Function.support_sub _ _)

theorem finite_supp_abs (x y : EFin G) : (fun h => |x.1 h - y.1 h|).support.Finite :=
  (x.finite_supp_sub y).subset fun h hh => by
    simpa [Function.mem_support, abs_eq_zero] using hh

theorem continuous_apply' {Z : Type*} [TopologicalSpace Z] {f : Z → EFin G} (hf : Continuous f)
    (g : G) : Continuous fun z => (f z).1 g :=
  (continuous_apply g).comp (continuous_subtype_val.comp hf)

theorem continuous_mk' {Z : Type*} [TopologicalSpace Z] {f : Z → EFin G}
    (hf : ∀ g, Continuous fun z => (f z).1 g) : Continuous f :=
  Continuous.subtype_mk (continuous_pi hf) _

theorem continuous_smul' {Z : Type*} [TopologicalSpace Z] {f : Z → EFin G} (hf : Continuous f)
    (g : G) : Continuous fun z => g • f z :=
  continuous_mk' fun h => by
    simp only [EFin.smul_apply]
    exact continuous_apply' hf _

end EFin

section Dist
variable {G : Type u} [Group G]

theorem dist1_nonneg (x y : EFin G) : 0 ≤ dist1 x y := finsum_nonneg fun _ => abs_nonneg _

theorem dist1_comm (x y : EFin G) : dist1 x y = dist1 y x :=
  finsum_congr fun h => abs_sub_comm _ _

@[simp] theorem dist1_self (x : EFin G) : dist1 x x = 0 := by simp [dist1]

theorem dist1_eq_sum (x y : EFin G) (s : Finset G) (hx : x.1.support ⊆ s) (hy : y.1.support ⊆ s) :
    dist1 x y = ∑ h ∈ s, |x.1 h - y.1 h| := by
  refine finsum_eq_sum_of_support_subset _ fun h hh => ?_
  by_contra hs
  have h1 : x.1 h = 0 := by by_contra h1; exact hs (hx h1)
  have h2 : y.1 h = 0 := by by_contra h2; exact hs (hy h2)
  simp [h1, h2] at hh

theorem abs_sub_le_dist1 (x y : EFin G) (h : G) : |x.1 h - y.1 h| ≤ dist1 x y := by
  classical
  set s := x.finite_supp.toFinset ∪ y.finite_supp.toFinset ∪ {h}
  rw [dist1_eq_sum x y s (fun g hg => by simp [s, hg]) (fun g hg => by simp [s, hg])]
  exact Finset.single_le_sum (f := fun h => |x.1 h - y.1 h|) (fun _ _ => abs_nonneg _) (by simp [s])

theorem dist1_triangle (x y z : EFin G) : dist1 x z ≤ dist1 x y + dist1 y z := by
  classical
  set s := x.finite_supp.toFinset ∪ y.finite_supp.toFinset ∪ z.finite_supp.toFinset
  have hx : x.1.support ⊆ s := fun g hg => by simp [s, hg]
  have hy : y.1.support ⊆ s := fun g hg => by simp [s, hg]
  have hz : z.1.support ⊆ s := fun g hg => by simp [s, hg]
  rw [dist1_eq_sum x z s hx hz, dist1_eq_sum x y s hx hy, dist1_eq_sum y z s hy hz,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun h _ => abs_sub_le _ _ _

theorem dist1_smul (g : G) (x y : EFin G) : dist1 (g • x) (g • y) = dist1 x y := by
  unfold dist1
  simp only [EFin.smul_apply]
  exact finsum_comp_equiv (Equiv.mulLeft g⁻¹) (f := fun h => |x.1 h - y.1 h|)

theorem EFin.sum_eq_finset (x : EFin G) (s : Finset G) (hx : x.1.support ⊆ s) :
    ∑ h ∈ s, x.1 h = 1 :=
  (finsum_eq_sum_of_support_subset _ hx).symm.trans x.sum_eq

theorem dist1_le_two (x y : EFin G) : dist1 x y ≤ 2 := by
  classical
  set s := x.finite_supp.toFinset ∪ y.finite_supp.toFinset
  have hx : x.1.support ⊆ s := fun g hg => by simp [s, hg]
  have hy : y.1.support ⊆ s := fun g hg => by simp [s, hg]
  rw [dist1_eq_sum x y s hx hy]
  calc ∑ h ∈ s, |x.1 h - y.1 h| ≤ ∑ h ∈ s, (x.1 h + y.1 h) := Finset.sum_le_sum fun h _ => by
        rw [abs_le]; constructor <;> linarith [x.nonneg h, y.nonneg h]
    _ = 2 := by rw [Finset.sum_add_distrib, x.sum_eq_finset s hx, y.sum_eq_finset s hy]; norm_num

/-- Scheffé: pointwise convergence in the simplex implies convergence for the `ℓ¹` distance. -/
theorem tendsto_dist1 {Z : Type*} {F : Filter Z} {f : Z → EFin G} {x : EFin G}
    (hf : ∀ g, Filter.Tendsto (fun z => (f z).1 g) F (𝓝 (x.1 g))) :
    Filter.Tendsto (fun z => dist1 (f z) x) F (𝓝 0) := by
  classical
  set s := x.finite_supp.toFinset
  have hx : x.1.support ⊆ s := fun g hg => by simpa [s] using hg
  have hbd : ∀ y : EFin G, dist1 y x ≤ ∑ h ∈ s, |y.1 h - x.1 h| + (1 - ∑ h ∈ s, y.1 h) := by
    intro y
    set t := s ∪ y.finite_supp.toFinset
    have hst : s ⊆ t := Finset.subset_union_left
    have hy : y.1.support ⊆ t := fun g hg => by
      simp only [t, Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]; exact Or.inr hg
    rw [dist1_eq_sum y x t hy (hx.trans (by exact_mod_cast hst)), ← Finset.sum_sdiff hst,
      add_comm (∑ h ∈ s, |y.1 h - x.1 h|)]
    refine add_le_add ?_ le_rfl
    have h1 : ∑ h ∈ t \ s, |y.1 h - x.1 h| = ∑ h ∈ t \ s, y.1 h := Finset.sum_congr rfl fun h hh => by
      have : x.1 h = 0 := by
        by_contra h0; exact (Finset.mem_sdiff.1 hh).2 (by exact_mod_cast hx h0)
      rw [this, sub_zero, abs_of_nonneg (y.nonneg h)]
    have h2 := y.sum_eq_finset t hy
    rw [← Finset.sum_sdiff hst] at h2
    rw [h1]
    linarith
  have hlim : Filter.Tendsto (fun z => ∑ h ∈ s, |(f z).1 h - x.1 h| + (1 - ∑ h ∈ s, (f z).1 h)) F
      (𝓝 (∑ h ∈ s, |x.1 h - x.1 h| + (1 - ∑ h ∈ s, x.1 h))) :=
    (tendsto_finsetSum _ fun h _ => ((hf h).sub tendsto_const_nhds).abs).add
      (tendsto_const_nhds.sub (tendsto_finsetSum _ fun h _ => hf h))
  rw [x.sum_eq_finset s hx] at hlim
  simp only [sub_self, abs_zero, Finset.sum_const_zero, add_zero] at hlim
  exact squeeze_zero (fun z => dist1_nonneg _ _) (fun z => hbd _) hlim

theorem abs_dist1_sub_le (x y x' y' : EFin G) :
    |dist1 x y - dist1 x' y'| ≤ dist1 x x' + dist1 y y' := by
  rw [abs_le]
  constructor
  · have h1 := dist1_triangle x' x y'
    have h2 := dist1_triangle x y y'
    rw [dist1_comm x' x] at h1
    linarith
  · have h1 := dist1_triangle x x' y
    have h2 := dist1_triangle x' y' y
    rw [dist1_comm y' y] at h2
    linarith

theorem continuous_dist1 {Z : Type*} [TopologicalSpace Z] {f f' : Z → EFin G} (hf : Continuous f)
    (hf' : Continuous f') : Continuous fun z => dist1 (f z) (f' z) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  have h1 := tendsto_dist1 (F := 𝓝 z₀) (f := f) (x := f z₀)
    fun g => (EFin.continuous_apply' hf g).continuousAt
  have h2 := tendsto_dist1 (F := 𝓝 z₀) (f := f') (x := f' z₀)
    fun g => (EFin.continuous_apply' hf' g).continuousAt
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3)
  exact abs_dist1_sub_le _ _ _ _

end Dist

/-! ### Convex combinations -/

section Mix
variable {G : Type u} [Group G]

/-- The point `(1-s) x + s y`. -/
def EFin.mix (s : I) (x y : EFin G) : EFin G :=
  ⟨fun h => (1 - (s : ℝ)) * x.1 h + s * y.1 h,
    fun h => add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (x.nonneg h)) (mul_nonneg s.2.1 (y.nonneg h)),
    (x.finite_supp.union y.finite_supp).subset fun h hh => by
      by_contra h0
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h0
      simp [h0.1, h0.2] at hh, by
    have h1 : (Function.support fun h => (1 - (s : ℝ)) * x.1 h).Finite :=
      x.finite_supp.subset fun h hh => right_ne_zero_of_mul hh
    have h2 : (Function.support fun h => (s : ℝ) * y.1 h).Finite :=
      y.finite_supp.subset fun h hh => right_ne_zero_of_mul hh
    rw [finsum_add_distrib h1 h2, ← mul_finsum _ _ , ← mul_finsum _ _, x.sum_eq, y.sum_eq]
    ring⟩

theorem EFin.mix_apply (s : I) (x y : EFin G) (h : G) :
    (EFin.mix s x y).1 h = (1 - (s : ℝ)) * x.1 h + s * y.1 h := rfl

@[simp] theorem EFin.mix_zero (x y : EFin G) : EFin.mix 0 x y = x := by
  ext h; simp [EFin.mix_apply]

@[simp] theorem EFin.mix_one (x y : EFin G) : EFin.mix 1 x y = y := by
  ext h; simp [EFin.mix_apply]

theorem EFin.smul_mix (g : G) (s : I) (x y : EFin G) :
    g • EFin.mix s x y = EFin.mix s (g • x) (g • y) := by
  ext h; simp [EFin.mix_apply, EFin.smul_apply]

theorem EFin.continuous_mix {Z : Type*} [TopologicalSpace Z] {s : Z → I} {f f' : Z → EFin G}
    (hs : Continuous s) (hf : Continuous f) (hf' : Continuous f') :
    Continuous fun z => EFin.mix (s z) (f z) (f' z) :=
  EFin.continuous_mk' fun g => by
    simp only [EFin.mix_apply]
    have := continuous_subtype_val.comp hs
    exact ((continuous_const.sub this).mul (EFin.continuous_apply' hf g)).add
      (this.mul (EFin.continuous_apply' hf' g))

theorem EFin.support_mix_subset (s : I) (x y : EFin G) :
    (EFin.mix s x y).1.support ⊆ x.1.support ∪ y.1.support := fun h hh => by
  by_contra h0
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h0
  simp [EFin.mix_apply, h0.1, h0.2] at hh

theorem EFin.ncard_mix_le (s : I) (x y : EFin G) :
    (EFin.mix s x y).1.support.ncard ≤ x.1.support.ncard + y.1.support.ncard :=
  (Set.ncard_le_ncard (EFin.support_mix_subset s x y) (x.finite_supp.union y.finite_supp)).trans
    (Set.ncard_union_le _ _)

theorem dist1_mix_le (s : I) (x y x' y' : EFin G) :
    dist1 (EFin.mix s x y) (EFin.mix s x' y') ≤ (1 - (s : ℝ)) * dist1 x x' + s * dist1 y y' := by
  classical
  set t := x.finite_supp.toFinset ∪ y.finite_supp.toFinset ∪ x'.finite_supp.toFinset ∪
    y'.finite_supp.toFinset
  have hx : x.1.support ⊆ t := fun g hg => by simp [t, hg]
  have hy : y.1.support ⊆ t := fun g hg => by simp [t, hg]
  have hx' : x'.1.support ⊆ t := fun g hg => by simp [t, hg]
  have hy' : y'.1.support ⊆ t := fun g hg => by simp [t, hg]
  rw [dist1_eq_sum _ _ t ((EFin.support_mix_subset s x y).trans (Set.union_subset hx hy))
    ((EFin.support_mix_subset s x' y').trans (Set.union_subset hx' hy')),
    dist1_eq_sum x x' t hx hx', dist1_eq_sum y y' t hy hy', Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [EFin.mix_apply, EFin.mix_apply]
  have h1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
  have h2 : 0 ≤ (s : ℝ) := s.2.1
  calc |(1 - (s : ℝ)) * x.1 h + s * y.1 h - ((1 - (s : ℝ)) * x'.1 h + s * y'.1 h)|
      = |(1 - (s : ℝ)) * (x.1 h - x'.1 h) + s * (y.1 h - y'.1 h)| := by ring_nf
    _ ≤ |(1 - (s : ℝ)) * (x.1 h - x'.1 h)| + |s * (y.1 h - y'.1 h)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]

end Mix

/-! ### Normalisation -/

section Normalise
variable {G : Type u} [Group G]

/-- Normalise a nonnegative finitely supported function of positive sum. -/
def EFin.nrm (F : G → ℝ) (h : (∀ g, 0 ≤ F g) ∧ F.support.Finite ∧ 0 < ∑ᶠ g, F g) : EFin G :=
  ⟨fun g => F g / ∑ᶠ g, F g, fun g => div_nonneg (h.1 g) h.2.2.le,
    h.2.1.subset fun g hg => by
      intro h0; simp [h0] at hg, by
    simp only [div_eq_mul_inv]
    rw [← finsum_mul _ _ ]
    exact mul_inv_cancel₀ h.2.2.ne'⟩

open Classical in
/-- Normalise a nonnegative finitely supported function of positive sum; return `x` if this is not
possible. -/
def EFin.ofFun (F : G → ℝ) (x : EFin G) : EFin G :=
  if h : (∀ g, 0 ≤ F g) ∧ F.support.Finite ∧ 0 < ∑ᶠ g, F g then EFin.nrm F h else x

theorem EFin.ofFun_apply {F : G → ℝ} (h0 : ∀ g, 0 ≤ F g) (hf : F.support.Finite)
    (hp : 0 < ∑ᶠ g, F g) (x : EFin G) (g : G) : (EFin.ofFun F x).1 g = F g / ∑ᶠ g, F g := by
  rw [EFin.ofFun, dite_eq_left ⟨h0, hf, hp⟩]
  rfl

theorem EFin.smul_ofFun (g : G) (F : G → ℝ) (x : EFin G) :
    g • EFin.ofFun F x = EFin.ofFun (fun h => F (g⁻¹ * h)) (g • x) := by
  have hsum : ∑ᶠ h, F (g⁻¹ * h) = ∑ᶠ h, F h := finsum_comp_equiv (Equiv.mulLeft g⁻¹) (f := F)
  have hsupp : (fun h => F (g⁻¹ * h)).support.Finite ↔ F.support.Finite := by
    have : (fun h => F (g⁻¹ * h)).support = (Equiv.mulLeft g⁻¹) ⁻¹' F.support := rfl
    rw [this]
    exact ⟨fun h => h.of_preimage (Equiv.mulLeft g⁻¹).surjective,
      fun h => h.preimage (Equiv.mulLeft g⁻¹).injective.injOn⟩
  by_cases h : (∀ g, 0 ≤ F g) ∧ F.support.Finite ∧ 0 < ∑ᶠ g, F g
  · have h' : (∀ h, 0 ≤ F (g⁻¹ * h)) ∧ (fun h => F (g⁻¹ * h)).support.Finite ∧
        0 < ∑ᶠ h, F (g⁻¹ * h) := ⟨fun _ => h.1 _, hsupp.2 h.2.1, by rw [hsum]; exact h.2.2⟩
    ext k
    rw [EFin.smul_apply, EFin.ofFun_apply h.1 h.2.1 h.2.2, EFin.ofFun_apply h'.1 h'.2.1 h'.2.2, hsum]
  · have h' : ¬((∀ h, 0 ≤ F (g⁻¹ * h)) ∧ (fun h => F (g⁻¹ * h)).support.Finite ∧
        0 < ∑ᶠ h, F (g⁻¹ * h)) := by
      rintro ⟨h1, h2, h3⟩
      refine h ⟨fun k => by simpa using h1 (g * k), hsupp.1 h2, by rwa [hsum] at h3⟩
    rw [EFin.ofFun, dite_eq_right h, EFin.ofFun, dite_eq_right h']

end Normalise

end Bost
