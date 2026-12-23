module

public import Bost.Index.ConcatBounds

@[expose] public section

noncomputable section
open Function Set MeasureTheory MeasureTheory.VectorMeasure

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

section Central

variable {𝒟 : Type*} [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟]

omit [NormedAlgebra ℝ 𝒟] in
theorem hasSum_mul_pull {ι : Type*} {X0 : Gr 𝒟} (hX : ∀ J (x : 𝒟), X0 J * x = x * X0 J)
    {c : ι → 𝒟} {F : ι → (ℤ → ℝ) → Gr 𝒟} {F' : (ℤ → ℝ) → Gr 𝒟} {w : ℤ → ℝ} (m : ℤ)
    (h : ∀ K, HasSum (fun i => c i * F i (w ∘ Reidx.shift m) K) (F' (w ∘ Reidx.shift m) K))
    (J : Finset ℤ) :
    HasSum (fun i => (c i • (X0 * pull (Reidx.shift m) (F i) w)) J)
      ((X0 * pull (Reidx.shift m) F' w) J) := by
  simp only [Gr.smul_apply, mul_apply, pull, push_shift_apply, smul_eq_mul, Finset.mul_sum]
  refine hasSum_sum fun J1 _ => ?_
  have h1 := ((h ((J \ J1).image (· - m))).mul_left (X0 J1)).const_smul
    ((-1 : ℤ) ^ inv J1 (J \ J1))
  convert h1 using 1
  funext i
  rw [mul_smul_comm, ← mul_assoc, ← hX J1 (c i), mul_assoc]

theorem mapHom_commute (X0 : Gr ℝ) (J : Finset ℤ) (x : 𝒟) :
    mapHom (algebraMap ℝ 𝒟) X0 J * x = x * mapHom (algebraMap ℝ 𝒟) X0 J := by
  rw [mapHom_apply]
  exact Algebra.commutes _ _

end Central

section Expand

variable {G : Type*} [Group G] {X : Type*} {Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh]
  [MeasurableSpace Gh] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]
  (S : Setting G X Gh 𝒟) [Countable X]
  (hmeas : ∀ x y : X, MeasurableSet {h : Gh | S.W.bar h • x = y})

include hmeas

theorem hasSum_Tin (U : ℝ) (k : ℕ) (a' : Setting.Form X ℝ) (f : Setting.Form X 𝒟) {c : ℤ → X}
    (hc : FiniteJumps c) (w' : ℤ → ℝ) (K : Finset ℤ) {M : ℝ}
    (hM : ∀ g' : Fin (k + 1) → Gh, ‖Phi S U k a' f (lab S c g') w' K‖ ≤ M) :
    HasSum (fun y' : range (lab S c (n := k)) =>
      S.W.P (k + 1) (lab S c ⁻¹' {(y' : (ℤ → X) × (ℤ → X))}) * Phi S U k a' f y' w' K)
      (Tin S U k a' f c w' K) := by
  have h := hasSum_vint_label (S.W.P (k + 1)) (lab S c (n := k)) (countable_range_lab S hc k)
    (fun z => meas_lab S hmeas c id (fun j => ⟨j, fun _ => rfl⟩) z)
    (fun z => Phi S U k a' f z w' K) hM
  refine (hasSum_subtype_iff_of_support_subset
    (f := fun z => S.W.P (k + 1) (lab S c ⁻¹' {z}) * Phi S U k a' f z w' K) ?_).2 h
  intro z hz
  by_contra hn
  apply hz
  have he : lab S c (n := k) ⁻¹' {z} = ∅ := by
    ext g
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun h => hn ⟨g, h⟩
  simp only [he, VectorMeasure.empty, zero_mul]

variable {Mθ : ℝ} (hθ : ∀ v b s, Monotone v → Tame b → |S.C.theta v b s| ≤ Mθ) (hMθ : 0 ≤ Mθ)
  {m k : ℕ} {a a' : Setting.Form X ℝ} {f : Setting.Form X 𝒟} {Ma Ma' Mf : Finset ℤ → ℝ}
  (hMa : ∀ J L w, FiniteJumps L → MonoTo m w → ‖a L w J‖ ≤ Ma J)
  (hMa' : ∀ J L w, FiniteJumps L → MonoTo k w → ‖a' L w J‖ ≤ Ma' J)
  (hMf : ∀ K L w, FiniteJumps L → MonoTo 0 w → ‖f L w K‖ ≤ Mf K)
  (hMa0 : ∀ J, 0 ≤ Ma J) (hMa'0 : ∀ J, 0 ≤ Ma' J) (hMf0 : ∀ K, 0 ≤ Mf K)
  (hca : ∀ L, FiniteJumps L → GCD 0 (a L)) (hca' : ∀ L, FiniteJumps L → GCD 0 (a' L))
  (hcf : ∀ L, FiniteJumps L → GCD 0 (f L))
  {v : ℤ → ℝ} (hv : Adm v) {U D : ℝ} (hU : v 0 ≤ U) (hD : U - v 0 ≤ D)

include hθ hMθ hMa hMa' hMf hMa0 hMa'0 hMf0 hca hca' hcf hv hU hD

theorem hasSum_G1 {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m + 1) → Gh) (I : Finset ℤ) :
    HasSum (fun y' : range (lab S (S.col b g) (n := k)) =>
      S.W.P (k + 1) (lab S (S.col b g) ⁻¹' {(y' : (ℤ → X) × (ℤ → X))}) *
        simplex U m (igr S m a (fun _ => Phi S U k a' f y') (lab S b g)) v I)
      (simplex U m (igr S m a (Tin S U k a' f) (lab S b g)) v I) := by
  set c := S.col b g with hcdef
  have hc : FiniteJumps c := jumps_col S hb g
  have hext : FiniteJumps (S.ext b g) := jumps_ext S hb g
  have : Countable (range (lab S c (n := k))) := (countable_range_lab S hc k).to_subtype
  set E' : range (lab S c (n := k)) → Set (Fin (k + 1) → Gh) :=
    fun y' => lab S c ⁻¹' {(y' : (ℤ → X) × (ℤ → X))} with hE'
  set Z := Real.exp (Mθ * D)
  set MP : Finset ℤ → ℝ := fun K => Mig ‖(1 : 𝒟)‖ Z k Ma' Mf (iterIns k K) * D ^ k / k.factorial
  have hD0 : 0 ≤ D := (sub_nonneg.2 hU).trans hD
  have hMP0 : ∀ K, 0 ≤ MP K := fun K => by
    have := Mig_nonneg (norm_nonneg (1 : 𝒟)) (Real.exp_pos (Mθ * D)).le (n := k) hMa'0 hMf0
      (iterIns k K)
    positivity
  have hch : ∀ w, Chain m v w → w m ≤ U → MonoTo m w ∧ MonoTo 0 (w ∘ Reidx.shift m) ∧
      (w ∘ Reidx.shift m) 0 ≤ U ∧ U - (w ∘ Reidx.shift m) 0 ≤ D ∧ |w m - w 0| ≤ D := by
    intro w hw hwU
    have hmono : MonoTo m w := Chain.monoTo hw hv.1
    have h0 : w 0 = v 0 := Chain.zero_eq hw
    have hm0 : v 0 ≤ w m := chain_zero_le hw
    have hs : (w ∘ Reidx.shift m) 0 = w m := by simp
    refine ⟨hmono, (hmono.comp_shift m).mono (by omega), by rw [hs]; exact hwU,
      by rw [hs]; linarith, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hPhi : ∀ (y' : range (lab S c (n := k))) (w' : ℤ → ℝ), MonoTo 0 w' → w' 0 ≤ U →
      U - w' 0 ≤ D → ∀ K, ‖Phi S U k a' f y' w' K‖ ≤ MP K := by
    rintro ⟨_, g', rfl⟩ w' hw' hU' hD' K
    exact norm_Phi_le S hθ hMθ hMa' hMf hMa'0 hMf0 hc g' hw' hU' hD' K
  have hgPhi : ∀ y' : range (lab S c (n := k)), GCD 0 (Phi S U k a' f y') := by
    rintro ⟨_, g', rfl⟩
    exact gcd_simplex U k (gcd_igr S k (jumps_ext S hc g') (hca' _ (jumps_ext S hc g'))
      (hcf _ (jumps_col S hc g')))
  have hgT : ∀ y' : range (lab S c (n := k)),
      GCD 0 (igr S m a (fun _ => Phi S U k a' f y') (lab S b g)) := fun y' =>
    gcd_igr S m hext (hca _ hext) (hgPhi y')
  have key := hasSum_simplexRaw (ι := range (lab S c (n := k))) hU m
    (fun y' w => S.W.P (k + 1) (E' y') • igr S m a (fun _ => Phi S U k a' f y') (lab S b g) w)
    (igr S m a (Tin S U k a' f) (lab S b g))
    (fun J y' => ‖S.W.P (k + 1) (E' y')‖ * Mig ‖(1 : 𝒟)‖ Z m Ma MP J)
    (fun J => (summable_norm_part (S.W.P (k + 1)) E'
      (fun y' => meas_lab S hmeas c id (fun j => ⟨j, fun _ => rfl⟩) _)
      (fun y1 y2 hne => Set.disjoint_left.2 fun g h1 h2 =>
        hne (Subtype.ext (h1.symm.trans h2)))).mul_right _)
    (fun J y' => mul_nonneg (norm_nonneg _)
      (Mig_nonneg (norm_nonneg _) (Real.exp_pos _).le hMa0 hMP0 J))
    (fun y' => gcd_const_smul _ (hgT y'))
    (fun y' w J hw hwU => by
      obtain ⟨hmono, hw', hU', hD', hwD⟩ := hch w hw hwU
      rw [Gr.smul_apply, smul_eq_mul]
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact norm_igr_le S m a _ _ w J (abs_z_le S hθ hMθ hb g hmono hwD)
        (fun J1 => hMa J1 _ w hext hmono) (fun K => hPhi y' _ hw' hU' hD' K))
    (fun w J hw hwU => by
      obtain ⟨hmono, hw', hU', hD', hwD⟩ := hch w hw hwU
      exact hasSum_mul_pull (mapHom_commute _) (m : ℤ)
        (fun K => hasSum_Tin S hmeas U k a' f hc (w ∘ Reidx.shift m) K (M := MP K)
          (fun g' => norm_Phi_le S hθ hMθ hMa' hMf hMa'0 hMf0 hc g' hw' hU' hD' K)) J)
    I
  have e : ∀ y' : range (lab S c (n := k)),
      simplexRaw U m (fun w => S.W.P (k + 1) (E' y') •
        igr S m a (fun _ => Phi S U k a' f y') (lab S b g) w) v I =
      S.W.P (k + 1) (E' y') *
        simplexRaw U m (igr S m a (fun _ => Phi S U k a' f y') (lab S b g)) v I := fun y' => by
    rw [simplexRaw_smul_left U _ m _ (hgT y') v, Gr.smul_apply, smul_eq_mul]
  simp only [e] at key
  have h2 := key.const_smul ((-1 : ℤ) ^ (m * I.card))
  simp only [simplex, Gr.mk_apply]
  convert h2 using 1
  funext y'
  rw [mul_smul_comm]

end Expand

end Bost.Index.Concat
