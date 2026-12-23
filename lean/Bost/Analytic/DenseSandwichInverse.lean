module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.NoncommRing
public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section
open Filter Set
open scoped Ring Topology

namespace Bost.Analytic


variable {A D : Type*} [NormedRing A] [CompleteSpace A] [NormedRing D] [NormOneClass D]

omit [NormOneClass D] in
private theorem exists_near_sandwich_choice (φ : A →+* D) (hφ : Continuous φ)
    (S : Set A) {x : A} (hx : x ∈ closure S) (hsmall : ‖φ x‖ < 1) :
    ∃ d ∈ S, ‖x - d‖ < 1 ∧ ‖φ (d * (1 - (x - d))⁻¹ʳ)‖ < 1 := by
  let t (d : A) := (1 - (x - d))⁻¹ʳ
  have htx : t x = 1 := by simp [t, Ring.inverse_one]
  have hit : ContinuousAt Ring.inverse (1 - (x - x) : A) := by
    simpa only [sub_self, sub_zero, Units.val_one] using
      (NormedRing.inverse_continuousAt (1 : Aˣ))
  have htt : Continuous (fun d : A => 1 - (x - d)) :=
    continuous_const.sub (continuous_const.sub continuous_id)
  have ht : ContinuousAt t x := ContinuousAt.comp (f := fun d : A => 1 - (x - d))
    (x := x) (g := Ring.inverse) hit htt.continuousAt
  have htφ : ContinuousAt (fun d => ‖φ (d * t d)‖) x :=
    (hφ.continuousAt.comp (continuousAt_id.mul ht)).norm
  have hB₁ : ∀ᶠ d in 𝓝 x, ‖x - d‖ < 1 := by
    apply (continuous_const.sub continuous_id).continuousAt.norm.eventually_lt continuousAt_const
    simp
  have hB₂ : ∀ᶠ d in 𝓝 x, ‖φ (d * t d)‖ < 1 :=
    htφ.eventually_lt continuousAt_const (by rwa [htx, mul_one])
  obtain ⟨d, hy, hk⟩ := mem_closure_iff_nhds'.mp hx _ (hB₁.and hB₂)
  exact ⟨d.val, d.property, hy, hk⟩

omit [CompleteSpace A] in
private theorem sandwich_product_pow_bound (φ : A →+* D) (d t : A) (C : ℝ)
    (hC : 0 ≤ C) (hB : ∀ a, ‖d * (a * d)‖ ≤ C * ‖φ a‖) (n : ℕ) :
    ‖(d * t) ^ (n + 2)‖ ≤ (C * ‖φ t‖ * ‖t‖) * ‖φ (d * t)‖ ^ n := by
  let k := d * t
  change ‖k ^ (n+2)‖ ≤ (C * ‖φ t‖ * ‖t‖) * ‖φ k‖ ^ n
  have hp : k ^ (n+2) = (d * ((t * k ^ n) * d)) * t := by
    calc
      k ^ (n+2) = (k * k ^ n) * k := by rw [pow_succ,pow_succ']
      _ = (d * ((t * k ^ n) * d)) * t := by dsimp only [k]; simp only [mul_assoc]
  have hφp : ‖φ (t * k ^ n)‖ ≤ ‖φ t‖ * ‖φ k‖ ^ n := by
    rw [map_mul,map_pow]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
  calc
    _ = ‖(d * ((t * k ^ n) * d)) * t‖ := congrArg norm hp
    _ ≤ ‖d * ((t * k ^ n) * d)‖ * ‖t‖ := norm_mul_le _ _
    _ ≤ (C * ‖φ (t * k ^ n)‖) * ‖t‖ := mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    _ ≤ (C * (‖φ t‖ * ‖φ k‖ ^ n)) * ‖t‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφp hC) (norm_nonneg _)
    _ = _ := by ring

private theorem summable_pow_of_geometric_tail (k : A) (B r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n : ℕ, ‖k ^ (n + 2)‖ ≤ B * r ^ n) :
    Summable (fun n : ℕ => k ^ n) := by
  have hg : Summable (fun n : ℕ => B * r ^ n) :=
    (summable_geometric_of_lt_one hr hr1).mul_left B
  have hs : Summable (fun n : ℕ => k ^ (n + 2)) :=
    Summable.of_norm_bounded (f := fun n : ℕ => k ^ (n + 2)) hg h
  exact (summable_nat_add_iff (f := fun n : ℕ => k ^ n) 2).mp hs

omit [CompleteSpace A] in
private theorem isUnit_one_sub_of_summable_powers (k : A) (hs : Summable (fun n : ℕ => k ^ n)) :
    IsUnit (1-k) := by
  let s : A := ∑' n : ℕ, k ^ n
  have h₀ : (1-k)*s=1 := Summable.one_sub_mul_tsum_pow (x := k) hs
  have h₁ : s*(1-k)=1 := Summable.tsum_pow_mul_one_sub (x := k) hs
  let u : Aˣ := ⟨1-k,s,h₀,h₁⟩
  exact ⟨u,rfl⟩

private theorem isUnit_one_sub_of_sandwich_product (φ : A →+* D) (d t : A)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ a, ‖d * (a * d)‖ ≤ C * ‖φ a‖)
    (hsmall : ‖φ (d * t)‖ < 1) : IsUnit (1 - d * t) := by
  apply isUnit_one_sub_of_summable_powers
  exact summable_pow_of_geometric_tail (d*t) (C * ‖φ t‖ * ‖t‖) ‖φ (d*t)‖
    (norm_nonneg _) hsmall (sandwich_product_pow_bound φ d t C hC hB)

theorem isUnit_one_sub_of_dense_sandwich (φ : A →+* D) (hφ : Continuous φ)
    (S : Set A) (hs : ∀ d ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * d)‖ ≤ C * ‖φ a‖)
    {x : A} (hx : x ∈ closure S) (hsmall : ‖φ x‖ < 1) : IsUnit (1 - x) := by
  obtain ⟨d, hd, hy, hk⟩ := exists_near_sandwich_choice φ hφ S hx hsmall
  let y := x-d
  let t := (1-y)⁻¹ʳ
  let k := d*t
  have hunit : IsUnit (1-y) := isUnit_one_sub_of_norm_lt_one hy
  have htinv : t * (1-y) = 1 := Ring.inverse_mul_cancel _ hunit
  obtain ⟨C, hC, hB⟩ := hs d hd
  have hkU : IsUnit (1-k) := isUnit_one_sub_of_sandwich_product φ d t C hC hB hk
  have hkd : k * (1-y) = d := by
    dsimp only [k]
    rw [mul_assoc,htinv,mul_one]
  have hfactor : (1-k)*(1-y)=1-x := by
    rw [sub_mul,one_mul,hkd]
    dsimp only [y]
    abel
  exact hfactor ▸ hkU.mul hunit

theorem isUnit_of_dense_sandwich {𝕜 : Type*} [Ring 𝕜] (φ : A →+* D) (hφ : Continuous φ)
    (S : Set A) (hs : ∀ d ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * d)‖ ≤ C * ‖φ a‖)
    (p : A →+* 𝕜) (q : D →+* 𝕜) (hcomm : q.comp φ = p)
    (hS : ∀ x, p x = 0 → x ∈ closure S)
    (hd : ∀ b : D, b ∈ closure (φ '' {a | p a = q b}))
    {x : A} (hx : IsUnit (φ x)) : IsUnit x := by
  obtain ⟨v, hv⟩ := hx
  let b := (↑v⁻¹ : D)
  have hb₀ : φ x * b = 1 := hv ▸ v.mul_inv
  have hb₁ : b * φ x = 1 := hv ▸ v.inv_mul
  have hB₀ : ∀ᶠ d in 𝓝 b, ‖1 - φ x * d‖ < 1 := by
    apply (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.norm.eventually_lt continuousAt_const
    simp [hb₀]
  have hB₁ : ∀ᶠ d in 𝓝 b, ‖1 - d * φ x‖ < 1 := by
    apply (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.norm.eventually_lt continuousAt_const
    simp [hb₁]
  obtain ⟨_, hy, ⟨a, ha, rfl⟩⟩ := mem_closure_iff_nhds.mp (hd b) _ (hB₀.and hB₁)
  have ha' : p a = q b := ha
  have hpx : p x = q (φ x) := (DFunLike.congr_fun hcomm x).symm
  have hx₀ : p (1 - x * a) = 0 := by
    rw [map_sub, map_one, map_mul, hpx, ha', ← map_mul, hb₀, map_one, sub_self]
  have hx₁ : p (1 - a * x) = 0 := by
    rw [map_sub, map_one, map_mul, hpx, ha', ← map_mul, hb₁, map_one, sub_self]
  have hz₀ : ‖φ (1 - x * a)‖ < 1 := by simpa only [map_sub, map_one, map_mul] using hy.1
  have hz₁ : ‖φ (1 - a * x)‖ < 1 := by simpa only [map_sub, map_one, map_mul] using hy.2
  have hu₀ : IsUnit (x * a) := by simpa only [sub_sub_cancel] using
    isUnit_one_sub_of_dense_sandwich φ hφ S hs (hS _ hx₀) hz₀
  have hu₁ : IsUnit (a * x) := by simpa only [sub_sub_cancel] using
    isUnit_one_sub_of_dense_sandwich φ hφ S hs (hS _ hx₁) hz₁
  exact isUnit_iff_exists_and_exists.mpr
    ⟨⟨a * (x * a)⁻¹ʳ, by rw [← mul_assoc, Ring.mul_inverse_cancel _ hu₀]⟩,
      ⟨(a * x)⁻¹ʳ * a, by rw [mul_assoc, Ring.inverse_mul_cancel _ hu₁]⟩⟩

end Bost.Analytic

namespace Bost.Analytic

open WithLp

variable {𝕜 : Type} {E R : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing E] [NonUnitalNormedRing R] [CompleteSpace E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

omit [CompleteSpace E] in
theorem includeIdeal_mul_unitization_mul (d e : E) (z : BanachUnitization 𝕜 E) :
    includeIdeal 𝕜 d * (z * includeIdeal 𝕜 e) =
      includeIdeal 𝕜 ((ofLp z).fst • (d * e) + d * ((ofLp z).snd * e)) := by
  apply ofLp_injective 1
  simp only [unitization_mul]
  apply Unitization.ext
  · simp [Unitization.fst_mul, show (ofLp (includeIdeal 𝕜 d)).fst = 0 from rfl]
  · simp only [Unitization.snd_mul, Unitization.fst_mul,
      show (ofLp (includeIdeal 𝕜 d)).fst = 0 from rfl,
      show (ofLp (includeIdeal 𝕜 e)).fst = 0 from rfl, includeIdeal_second,
      zero_smul, mul_zero, zero_add, add_zero, mul_add, mul_smul_comm]

omit [CompleteSpace E] in
theorem norm_unitized_sandwich_le (f : E →ₙₐ[𝕜] R) (d e : E) {C : ℝ}
    (hB : ∀ z, ‖d * (z * e)‖ ≤ C * ‖f z‖) (z : BanachUnitization 𝕜 E) :
    ‖includeIdeal 𝕜 d * (z * includeIdeal 𝕜 e)‖ ≤ max ‖d * e‖ C * ‖unitizedComparison f z‖ := by
  rw [includeIdeal_mul_unitization_mul, includeIdeal_norm, unitization_norm_def, unitizedComparison_apply]
  calc
    _ ≤ ‖(ofLp z).fst‖ * ‖d * e‖ + C * ‖f (ofLp z).snd‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      exact add_le_add le_rfl (hB _)
    _ ≤ max ‖d * e‖ C * ‖(ofLp z).fst‖ + max ‖d * e‖ C * ‖f (ofLp z).snd‖ := by
      rw [mul_comm ‖(ofLp z).fst‖]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = _ := (mul_add _ _ _).symm

theorem isUnit_unitizedComparison_of_dense_sandwich (f : E →ₙₐ[𝕜] R) (hf : Continuous f)
    (hd : DenseRange f) {S : Set E} (hS : Dense S)
    (hs : ∀ d ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * d)‖ ≤ C * ‖f a‖)
    {x : BanachUnitization 𝕜 E} (hx : IsUnit (unitizedComparison f x)) : IsUnit x := by
  let U := BanachUnitization 𝕜 E
  let V := BanachUnitization 𝕜 R
  let φ := (unitizedComparison f).toRingHom
  let p := (scalarQuotient 𝕜 (I := E)).toRingHom
  let q := (scalarQuotient 𝕜 (I := R)).toRingHom
  let T : Set U := includeIdeal 𝕜 '' S
  have hφ : Continuous φ := by
    change Continuous (unitizedComparison f)
    exact continuous_unitizedComparison f hf
  have hcomm : q.comp φ = p := RingHom.ext (unitizedComparison_square f)
  have hclosure (a : U) (ha : p a = 0) : a ∈ closure T := by
    have hi : Continuous (includeIdeal 𝕜 (I := E)) :=
      AddMonoidHomClass.continuous_of_bound _ 1 (fun e => (includeIdeal_norm 𝕜 e).le.trans_eq (one_mul _).symm)
    have he : includeIdeal 𝕜 (ofLp a).snd = a := by
      apply ofLp_injective 1
      apply Unitization.ext
      · exact ha.symm
      · exact rfl
    rw [← he]
    exact map_mem_closure hi (hS (ofLp a).snd) (fun e he' => ⟨e, he', rfl⟩)
  have hfib (b : V) : b ∈ closure (φ '' {a | p a = q b}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_, ⟨e, rfl⟩, he⟩ := Metric.mem_closure_iff.mp (hd (ofLp b).snd) ε hε
    let a : U := toLp 1 ⟨(ofLp b).fst, e⟩
    refine ⟨φ a, ⟨a, rfl, rfl⟩, ?_⟩
    rw [dist_eq_norm, unitization_norm_def]
    change ‖(ofLp b).fst - (ofLp (unitizedComparison f a)).fst‖ +
      ‖(ofLp b).snd - (ofLp (unitizedComparison f a)).snd‖ < ε
    rw [unitizedComparison_apply]
    change ‖(ofLp b).fst - (ofLp b).fst‖ + ‖(ofLp b).snd - f e‖ < ε
    rw [sub_self, norm_zero, zero_add]
    exact (dist_eq_norm (ofLp b).snd (f e)).symm.trans_lt he
  have hbound (a : U) (ha : a ∈ T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖a * (z * a)‖ ≤ C * ‖φ z‖ := by
    rcases ha with ⟨d, hd', rfl⟩
    obtain ⟨C, _, hB⟩ := hs d hd'
    exact ⟨max ‖d * d‖ C, (norm_nonneg (d * d)).trans (le_max_left _ _),
      fun z => norm_unitized_sandwich_le f d d hB z⟩
  exact isUnit_of_dense_sandwich φ hφ T hbound p q hcomm hclosure hfib hx

end Bost.Analytic
