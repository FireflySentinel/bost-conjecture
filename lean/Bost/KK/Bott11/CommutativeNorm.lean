module

public import Bost.KK.Complexify.ClassMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Set Filter Topology Complex
open scoped ZeroAtInfty

namespace Bost.KK.Bott11

open Existence Complexify

universe u

section Extend

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] (R : RealForm B B')
  {C : Type*} [NonUnitalCStarAlgebra C] (f : B →⋆ₙₐ[ℝ] C)

def extendReal : B' →⋆ₙₐ[ℂ] C where
  toFun x := f (R.re x) + I • f (R.im x)
  map_smul' c x := by
    have hs (r : ℝ) (y : C) : r • y = (r : ℂ) • y := (algebraMap_smul ℂ r y).symm
    change f (R.re (c • x)) + I • f (R.im (c • x)) = c • (f (R.re x) + I • f (R.im x))
    rw [R.re_smul, R.im_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, hs, hs, hs,
      hs]
    generalize f (R.re x) = y
    generalize f (R.im x) = z
    have hI : I • I • z = -z := by rw [smul_smul, I_mul_I, neg_one_smul]
    rw [smul_add I, smul_comm I (c.im : ℂ) y, smul_comm I (c.re : ℂ) z]
    conv_rhs => rw [← re_add_im c]
    rw [add_smul, mul_smul, smul_add I, hI, smul_add, smul_add, smul_neg]
    abel
  map_zero' := by simp
  map_add' x y := by
    rw [map_add, map_add, map_add, map_add, smul_add]
    abel
  map_mul' x y := by
    rw [R.re_mul, R.im_mul, map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, I_mul_I,
      neg_one_smul]
    abel
  map_star' x := by
    rw [R.re_star, R.im_star, map_neg, map_star, map_star, star_add, star_smul, smul_neg,
      ← neg_smul]
    simp

theorem extendReal_apply (x : B') : extendReal R f x = f (R.re x) + I • f (R.im x) := rfl

theorem extendReal_commute {c : C} (h : ∀ b, c * f b = f b * c) (x : B') :
    c * extendReal R f x = extendReal R f x * c := by
  rw [extendReal_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h, h]

end Extend

section Nuclear

variable {C : Type*} [NonUnitalCStarAlgebra C]

theorem norm_sum_conjugate_le {κ : Type*} (s : Finset κ) (g c : κ → C)
    (hg : ∀ k, IsSelfAdjoint (g k)) {N : ℝ} (hN : 0 ≤ N) (hc : ∀ k, ‖c k‖ ≤ N)
    (hsum : ‖∑ k ∈ s, g k * g k‖ ≤ 1) :
    ‖∑ k ∈ s, g k * (star (c k) * c k) * g k‖ ≤ N ^ 2 := by
  let : PartialOrder (Unitization ℂ C) := CStarAlgebra.spectralOrder _
  have : StarOrderedRing (Unitization ℂ C) := CStarAlgebra.spectralOrderedRing _
  let j : C →⋆ₙₐ[ℂ] Unitization ℂ C := Unitization.inrNonUnitalStarAlgHom ℂ C
  have hj (x : C) : ‖j x‖ = ‖x‖ := Unitization.norm_inr x
  let G (k : κ) := j (g k)
  have hG (k : κ) : IsSelfAdjoint (G k) := (hg k).map j
  have hpos (k : κ) : 0 ≤ G k * j (star (c k) * c k) * G k := by
    have h : 0 ≤ j (star (c k) * c k) := by
      rw [map_mul, map_star]
      exact star_mul_self_nonneg _
    exact (hG k).conjugate_nonneg h
  have hle (k : κ) : G k * j (star (c k) * c k) * G k ≤ (N ^ 2) • (G k * G k) := by
    have hsa : IsSelfAdjoint (j (star (c k) * c k)) := (IsSelfAdjoint.star_mul_self (c k)).map j
    have h₁ : j (star (c k) * c k) ≤ algebraMap ℝ (Unitization ℂ C) (N ^ 2) := by
      refine hsa.le_algebraMap_norm_self.trans (algebraMap_mono _ ?_)
      rw [hj, CStarRing.norm_star_mul_self, sq]
      exact mul_le_mul (hc k) (hc k) (norm_nonneg _) hN
    refine ((hG k).conjugate_le_conjugate h₁).trans_eq ?_
    rw [← Algebra.commutes (N ^ 2) (G k), Algebra.smul_def, mul_assoc]
  have hone : ∑ k ∈ s, G k * G k ≤ 1 := by
    have he : ∑ k ∈ s, G k * G k = j (∑ k ∈ s, g k * g k) := by
      rw [map_sum]
      simp only [map_mul, G]
    rw [he]
    have hsa : IsSelfAdjoint (j (∑ k ∈ s, g k * g k)) := by
      refine (isSelfAdjoint_sum s fun k _ => ?_).map j
      have h := IsSelfAdjoint.star_mul_self (g k)
      rwa [(hg k).star_eq] at h
    refine hsa.le_algebraMap_norm_self.trans ((algebraMap_mono _ ((hj _).trans_le hsum)).trans_eq ?_)
    exact map_one _
  have htot : ∑ k ∈ s, G k * j (star (c k) * c k) * G k ≤
      algebraMap ℝ (Unitization ℂ C) (N ^ 2) := by
    refine (Finset.sum_le_sum fun k _ => hle k).trans ?_
    rw [← Finset.smul_sum, Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_left hone (sq_nonneg N)
  have he : j (∑ k ∈ s, g k * (star (c k) * c k) * g k) =
      ∑ k ∈ s, G k * j (star (c k) * c k) * G k := by
    rw [map_sum]
    simp only [map_mul, G]
  rw [← hj, he]
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg N)
    (Finset.sum_nonneg fun k _ => hpos k)).2 htot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

def realFunction (φ : C(Y, ℝ)) (hφ : HasCompactSupport φ) : C₀(Y, ℂ) :=
  ⟨⟨fun y => (φ y : ℂ), continuous_ofReal.comp φ.continuous⟩,
    (hφ.comp_left (g := Complex.ofReal) ofReal_zero).is_zero_at_infty⟩

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem norm_map_le_bound (Λ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] C) (h : C₀(Y, ℂ)) {r : ℝ} (hr : 0 ≤ r)
    (hh : ∀ y, ‖h y‖ ≤ r) : ‖Λ h‖ ≤ r :=
  (NonUnitalStarAlgHom.norm_apply_le Λ h).trans ((BoundedContinuousFunction.norm_le hr).2 hh)

variable {ι : Type*} (s : Finset ι) (Λ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] C) (f : ι → C₀(Y, ℂ)) (b : ι → C)
  (hb : ∀ i h, b i * Λ h = Λ h * b i)

include hb in
theorem norm_sum_le_of_pointwise_approx {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, ‖∑ i ∈ s, f i y • b i‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ‖star (∑ i ∈ s, Λ (f i) * b i) * ∑ i ∈ s, Λ (f i) * b i‖ ≤
      M ^ 2 + 2 * δ * ∑ i ∈ s, ∑ i' ∈ s, ‖star (b i) * b i'‖ := by
  classical
  let F (p : ι × ι) : C₀(Y, ℂ) := star (f p.1) * f p.2
  have hsmall : ∀ᶠ y in cocompact Y, ∀ p ∈ s ×ˢ s, ‖F p y‖ < δ := by
    rw [eventually_all_finset]
    intro p _
    exact (tendsto_zero_iff_norm_tendsto_zero.1 (F p).zero_at_infty').eventually_lt_const hδ
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hsmall
  let U (z : Y) : Set Y := {y | ∀ p ∈ s ×ˢ s, ‖F p y - F p z‖ < δ}
  have hU (z : Y) : U z ∈ 𝓝 z := by
    change ∀ᶠ y in 𝓝 z, ∀ p ∈ s ×ˢ s, ‖F p y - F p z‖ < δ
    rw [eventually_all_finset]
    intro p _
    exact (tendsto_iff_norm_sub_tendsto_zero.1 ((map_continuous (F p)).tendsto z)).eventually_lt_const
      hδ
  obtain ⟨T, _, hTK⟩ := hK.elim_nhds_subcover (fun z => interior (U z))
    fun z _ => interior_mem_nhds.2 (hU z)
  have hcover : K ⊆ ⋃ z : T, interior (U z) := by
    refine hTK.trans fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hyz⟩
  obtain ⟨φ, hφs, hφc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hK
    (fun z : T => interior (U z)) (fun _ => isOpen_interior) (locallyFinite_of_finite _) hcover
  have hφ0 (z : T) (y : Y) : 0 ≤ φ z y := φ.nonneg z y
  have hφ1 (y : Y) : ∑ z, φ z y ≤ 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact φ.sum_le_one y
  have hφK (y : Y) (hy : y ∈ K) : ∑ z, φ z y = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact φ.sum_eq_one hy
  have hsq (z : T) : HasCompactSupport fun y => Real.sqrt (φ z y) :=
    (hφc z).comp_left Real.sqrt_zero
  let g (z : T) : C₀(Y, ℂ) :=
    realFunction ⟨fun y => Real.sqrt (φ z y), (φ z).continuous.sqrt⟩ (hsq z)
  let e (z : T) : C₀(Y, ℂ) := realFunction (φ z) (hφc z)
  have hg (z : T) : g z * g z = e z := by
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change (Real.sqrt (φ z y) : ℂ) * (Real.sqrt (φ z y) : ℂ) = (φ z y : ℂ)
    rw [← ofReal_mul, Real.mul_self_sqrt (hφ0 z y)]
  have hgsa (z : T) : IsSelfAdjoint (Λ (g z)) := by
    have h : IsSelfAdjoint (g z) := ZeroAtInftyContinuousMap.ext fun y => conj_ofReal _
    exact h.map Λ
  have happ (p : ι × ι) (y : Y) : ‖F p y - ∑ z : T, (φ z y : ℂ) * F p z‖ ≤
      2 * δ * 1 ∨ p ∉ s ×ˢ s := by
    by_cases hp : p ∈ s ×ˢ s
    swap
    · exact Or.inr hp
    refine Or.inl ?_
    have hd : F p y - ∑ z : T, (φ z y : ℂ) * F p z =
        (∑ z : T, (φ z y : ℂ) * (F p y - F p z)) + ((1 - ∑ z : T, φ z y : ℝ) : ℂ) * F p y := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ofReal_sub, ofReal_one,
        ofReal_sum]
      ring
    have h₁ : ‖∑ z : T, (φ z y : ℂ) * (F p y - F p z)‖ ≤ δ := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (g := fun z => φ z y * δ) fun z _ => ?_) ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ0 z y)]
        by_cases hz : φ z y = 0
        · rw [hz, zero_mul, zero_mul]
        · have hy : y ∈ U z := interior_subset (hφs z (subset_tsupport _ hz))
          exact mul_le_mul_of_nonneg_left (hy p hp).le (hφ0 z y)
      · rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left hδ.le (hφ1 y)
    have h₂ : ‖((1 - ∑ z : T, φ z y : ℝ) : ℂ) * F p y‖ ≤ δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (hφ1 y))]
      by_cases hy : y ∈ K
      · rw [hφK y hy, sub_self, zero_mul]
        exact hδ.le
      · have hF : ‖F p y‖ ≤ δ := (hKs hy p hp).le
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hF
        exact sub_le_self _ (Finset.sum_nonneg fun z _ => hφ0 z y)
    rw [hd]
    exact (norm_add_le _ _).trans (by linarith)
  let c (z : T) : C := ∑ i ∈ s, f i z • b i
  have hmain : ‖∑ z : T, Λ (g z) * (star (c z) * c z) * Λ (g z)‖ ≤ M ^ 2 := by
    refine norm_sum_conjugate_le Finset.univ (fun z => Λ (g z)) c hgsa hM (fun z => h z) ?_
    have he : ∑ z : T, Λ (g z) * Λ (g z) = Λ (∑ z : T, e z) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [← map_mul, hg]
    rw [he]
    refine norm_map_le_bound Λ _ zero_le_one fun y => ?_
    have hv : (∑ z : T, e z) y = ((∑ z : T, φ z y : ℝ) : ℂ) := by
      rw [ofReal_sum]
      exact map_sum (⟨⟨fun u : C₀(Y, ℂ) => u y, rfl⟩, fun _ _ => rfl⟩ : C₀(Y, ℂ) →+ ℂ) e _
    rw [hv, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun z _ => hφ0 z y)]
    exact hφ1 y
  have hbs (i : ι) (k : C₀(Y, ℂ)) : star (b i) * Λ k = Λ k * star (b i) := by
    have h' := congrArg star (hb i (star k))
    simpa only [star_mul, map_star, star_star] using h'.symm
  have hcomm (p : ι × ι) (k : C₀(Y, ℂ)) :
      (star (b p.1) * b p.2) * Λ k = Λ k * (star (b p.1) * b p.2) := by
    rw [mul_assoc, hb, ← mul_assoc, hbs, mul_assoc]
  have hT : star (∑ i ∈ s, Λ (f i) * b i) * ∑ i ∈ s, Λ (f i) * b i =
      ∑ p ∈ s ×ˢ s, Λ (F p) * (star (b p.1) * b p.2) := by
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    have h₁ : star (Λ (f i) * b i) = Λ (star (f i)) * star (b i) := by
      rw [star_mul, ← map_star, hbs]
    rw [h₁, mul_assoc, ← mul_assoc (star (b i)), hbs, mul_assoc (Λ (f i')), ← mul_assoc, ← map_mul]
  have hA : ∑ z : T, Λ (g z) * (star (c z) * c z) * Λ (g z) =
      ∑ p ∈ s ×ˢ s, Λ (∑ z : T, F p z • e z) * (star (b p.1) * b p.2) := by
    have h₁ (z : T) : Λ (g z) * (star (c z) * c z) * Λ (g z) =
        ∑ p ∈ s ×ˢ s, Λ (F p z • e z) * (star (b p.1) * b p.2) := by
      have h₂ : star (c z) * c z = ∑ p ∈ s ×ˢ s, F p z • (star (b p.1) * b p.2) := by
        simp only [c, star_sum, star_smul]
        rw [Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        rfl
      rw [h₂, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, hcomm, ← mul_assoc, ← map_mul, hg, map_smul,
        smul_mul_assoc]
    rw [Finset.sum_congr rfl fun z _ => h₁ z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, Finset.sum_mul]
  have hdiff : ‖(star (∑ i ∈ s, Λ (f i) * b i) * ∑ i ∈ s, Λ (f i) * b i) -
      ∑ z : T, Λ (g z) * (star (c z) * c z) * Λ (g z)‖ ≤
      2 * δ * ∑ p ∈ s ×ˢ s, ‖star (b p.1) * b p.2‖ := by
    rw [hT, hA, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [← sub_mul, ← map_sub]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine norm_map_le_bound Λ _ (by positivity) fun y => ?_
    have hv : (∑ z : T, F p z • e z) y = ∑ z : T, (φ z y : ℂ) * F p z := by
      refine (map_sum (⟨⟨fun u : C₀(Y, ℂ) => u y, rfl⟩, fun _ _ => rfl⟩ : C₀(Y, ℂ) →+ ℂ)
        (fun z : T => F p z • e z) _).trans (Finset.sum_congr rfl fun z _ => ?_)
      exact mul_comm _ _
    change ‖F p y - (∑ z : T, F p z • e z) y‖ ≤ 2 * δ
    rw [hv]
    simpa only [mul_one] using (happ p y).resolve_right (not_not.2 hp)
  rw [← Finset.sum_product']
  have htri := norm_le_insert' (star (∑ i ∈ s, Λ (f i) * b i) * ∑ i ∈ s, Λ (f i) * b i)
    (∑ z : T, Λ (g z) * (star (c z) * c z) * Λ (g z))
  exact htri.trans (add_le_add hmain hdiff)

include hb in
theorem norm_sum_le_of_pointwise {M : ℝ} (hM : 0 ≤ M) (h : ∀ y, ‖∑ i ∈ s, f i y • b i‖ ≤ M) :
    ‖∑ i ∈ s, Λ (f i) * b i‖ ≤ M := by
  set X := ∑ i ∈ s, Λ (f i) * b i with hX
  set Q := ∑ i ∈ s, ∑ i' ∈ s, ‖star (b i) * b i'‖ with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : ‖star X * X‖ ≤ M ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hd : 0 < ε / (2 * Q + 1) := div_pos hε (by positivity)
    refine (norm_sum_le_of_pointwise_approx s Λ f b hb hM h hd).trans (add_le_add le_rfl ?_)
    rw [← hQ, mul_comm 2, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  rw [CStarRing.norm_star_mul_self, ← sq] at hle
  exact (sq_le_sq₀ (norm_nonneg _) hM).1 hle

end Nuclear

end Bost.KK.Bott11
