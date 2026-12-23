module

public import Bost.LocallyCompact.HaarPropagation
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.LocallyCompact

def ProbabilityPosition (X : Type*) := EFin X

namespace ProbabilityPosition

variable {X G : Type*}

instance : CoeFun (ProbabilityPosition X) (fun _ => X → ℝ) where
  coe x := (show EFin X from x).val

theorem finite_support (p : ProbabilityPosition X) : (Function.support p).Finite :=
  (show EFin X from p).property.2.1

@[ext] theorem ext {p q : ProbabilityPosition X} (h : ∀ a, p a = q a) : p = q :=
  Subtype.ext (funext h)

def distance (p q : ProbabilityPosition X) : ℝ := ∑ᶠ x, |p x-q x|

theorem distance_eq_sum (p q : ProbabilityPosition X) (U : Finset X)
    (hp : Function.support p ⊆ U) (hq : Function.support q ⊆ U) : distance p q = ∑ x ∈ U, |p x-q x| := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra h
  exact hx (by
    have h₁ : p x = 0 := Function.notMem_support.mp fun hp' => h (hp hp')
    have h₂ : q x = 0 := Function.notMem_support.mp fun hq' => h (hq hq')
    simp [h₁,h₂])

instance : MetricSpace (ProbabilityPosition X) where
  dist := distance
  dist_self p := by simp [distance]
  dist_comm p q := finsum_congr fun x => abs_sub_comm (p x) (q x)
  dist_triangle p q r := by
    classical
    let U := p.finite_support.toFinset ∪ q.finite_support.toFinset ∪ r.finite_support.toFinset
    have hp : Function.support p ⊆ U := fun x hx => by simp [U,hx]
    have hq : Function.support q ⊆ U := fun x hx => by simp [U,hx]
    have hr : Function.support r ⊆ U := fun x hx => by simp [U,hx]
    rw [distance_eq_sum p r U hp hr, distance_eq_sum p q U hp hq, distance_eq_sum q r U hq hr,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  eq_of_dist_eq_zero := by
    classical
    intro p q h
    apply ext
    intro x
    let U := p.finite_support.toFinset ∪ q.finite_support.toFinset ∪ {x}
    have hp : Function.support p ⊆ U := fun y hy => by simp [U,hy]
    have hq : Function.support q ⊆ U := fun y hy => by simp [U,hy]
    have hx : x ∈ U := by simp [U]
    rw [distance_eq_sum p q U hp hq] at h
    have H := Finset.single_le_sum (f := fun y => |p y-q y|) (fun _ _ => abs_nonneg _) hx
    rw [h] at H
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm H (abs_nonneg _)))

instance [Group G] [MulAction G X] : MulAction G (ProbabilityPosition X) where
  smul g p := ⟨fun x => p (g⁻¹ • x), fun x => (show EFin X from p).property.1 _,
    p.finite_support.preimage (MulAction.injective _).injOn,
    (finsum_comp (g⁻¹ • ·) (MulAction.toPerm (β := X) g⁻¹).bijective).trans
      (show EFin X from p).property.2.2⟩
  one_smul p := ext (fun x => by change p ((1:G)⁻¹ • x) = _; simp)
  mul_smul g h p := ext (fun x => by change p ((g*h)⁻¹ • x) = p (h⁻¹ • (g⁻¹ • x)); rw [mul_inv_rev, mul_smul])

@[simp] theorem smul_apply [Group G] [MulAction G X] (g : G) (p : ProbabilityPosition X) (x : X) :
    (g • p) x = p (g⁻¹ • x) := rfl

theorem ncard_support_smul [Group G] [MulAction G X] (g : G) (p : ProbabilityPosition X) :
    (Function.support (g • p)).ncard = (Function.support p).ncard := by
  let e : X ≃ X := MulAction.toPerm (β := X) g
  have hs : Function.support (g • p) = e '' Function.support p := by
    ext x
    constructor
    · intro hx
      exact ⟨g⁻¹ • x, hx, by simp [e, smul_smul]⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [Function.mem_support, smul_apply, show ∀ y, e y = g • y from fun _ => rfl,
        ← mul_smul, inv_mul_cancel, one_smul] using hy
  rw [hs, Set.ncard_image_of_injective _ e.injective]

theorem eventually_smul_eq [TopologicalSpace G] [Group G] [TopologicalSpace X]
    [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (p : ProbabilityPosition X) (g : G) : ∀ᶠ h in 𝓝 g, h • p = g • p := by
  have ht (x : X) : ∀ᶠ h in 𝓝 g, h • x = g • x :=
    (continuous_id.smul continuous_const).continuousAt
      ((isOpen_discrete ({g • x} : Set X)).mem_nhds (by simp))
  have hfin := (Filter.eventually_all_finite (l := 𝓝 g)
    (p := fun x h => h • x = g • x) p.finite_support).mpr (fun x _ => ht x)
  filter_upwards [hfin] with h hh
  ext y
  simp only [smul_apply]
  by_cases ha : h⁻¹ • y ∈ Function.support p
  · have he : y = g • (h⁻¹ • y) := by simpa only [smul_inv_smul] using hh _ ha
    have he' : g⁻¹ • y = h⁻¹ • y := by
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) he
    rw [he']
  · by_cases hb : g⁻¹ • y ∈ Function.support p
    · have he : h • (g⁻¹ • y) = y := by simpa only [smul_inv_smul] using hh _ hb
      have he' : g⁻¹ • y = h⁻¹ • y := by
        simpa only [inv_smul_smul] using congrArg (h⁻¹ • ·) he
      rw [he']
    · rw [Function.notMem_support.mp ha,Function.notMem_support.mp hb]

def squaredDistance (p q : ProbabilityPosition X) : ℝ := ∑ᶠ x, (p x-q x)^2

theorem continuous_squaredDistance_smul [TopologicalSpace G] [Group G] [TopologicalSpace X]
    [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (p q : ProbabilityPosition X) : Continuous (fun g : G => squaredDistance p (g • q)) := by
  rw [continuous_iff_continuousAt]
  intro g
  exact continuousAt_const.congr (eventually_smul_eq q g |>.mono fun h he => congrArg (squaredDistance p) he.symm)

instance [Group G] [MulAction G X] : IsIsometricSMul G (ProbabilityPosition X) where
  isometry_smul g := Isometry.of_dist_eq fun p q => by
    change (∑ᶠ x, |p (g⁻¹ • x)-q (g⁻¹ • x)|) = ∑ᶠ x, |p x-q x|
    exact finsum_eq_of_bijective (g⁻¹ • ·) (MulAction.toPerm (β := X) g⁻¹).bijective
      (fun _ => rfl)

theorem dist_le_sqrt_card_mul (p q : ProbabilityPosition X) (U : Finset X)
    (hp : Function.support p ⊆ U) (hq : Function.support q ⊆ U) :
    dist p q ≤ Real.sqrt U.card * Real.sqrt (∑ x ∈ U, (p x-q x)^2) := by
  change distance p q ≤ _
  rw [distance_eq_sum p q U hp hq]
  simpa [mul_comm, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt U (fun x => |p x-q x|) (fun _ => 1)

theorem dist_le_of_euclidean (p q : ProbabilityPosition X) (m : ℕ)
    (hp : (Function.support p).ncard ≤ m) (hq : (Function.support q).ncard ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) (h : squaredDistance p q ≤ ε^2) :
    dist p q ≤ Real.sqrt (2*m : ℝ) * ε := by
  classical
  let U := p.finite_support.toFinset ∪ q.finite_support.toFinset
  have hp' : Function.support p ⊆ U := fun x hx => by simp [U,hx]
  have hq' : Function.support q ⊆ U := fun x hx => by simp [U,hx]
  have hcard : U.card ≤ 2*m := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [← Set.ncard_eq_toFinset_card _ p.finite_support,
      ← Set.ncard_eq_toFinset_card _ q.finite_support, two_mul]
    exact add_le_add hp hq
  have hnorm : Real.sqrt (∑ x ∈ U, (p x-q x)^2) ≤ ε := by
    rw [← Real.sqrt_sq hε]
    apply Real.sqrt_le_sqrt
    rw [← finsum_eq_sum_of_support_subset]
    · exact h
    · intro x hx
      by_contra hn
      exact hx (by
        have hp0 := Function.notMem_support.mp (fun hp0 => hn (hp' hp0))
        have hq0 := Function.notMem_support.mp (fun hq0 => hn (hq' hq0))
        simp [hp0,hq0])
  exact (dist_le_sqrt_card_mul p q U hp' hq').trans
    (mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hcard)) hnorm
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end ProbabilityPosition
end Bost.LocallyCompact
