module

public import Bost.Graph.Bott.Props
public import Bost.Graph.Bott.Scale
public import Bost.Finite.Bridge

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator Topology.Homotopy
open Matrix MeasureTheory MeasureTheory.Measure WithLp ContinuousMap

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

universe u w

theorem continuous_line {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (a e : R) :
    Continuous fun t : I => a + ((t : ℝ) : ℂ) • (e - a) :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)


theorem classAt_pairDifferenceCube_homotopy' {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℕ)
    {p q p' q' : C(axis ℂ 0 (a+1) → I, Idempotent A ι)}
    (h : ∀ x ∈ Cube.boundary (axis ℂ 0 (a+1)), p x = q x)
    (h' : ∀ x ∈ Cube.boundary (axis ℂ 0 (a+1)), p' x = q' x)
    (u v : C(I × (axis ℂ 0 (a+1) → I), Idempotent A ι))
    (hu₀ : ∀ x, u (0, x) = p x) (hv₀ : ∀ x, v (0, x) = q x)
    (hu₁ : ∀ x, u (1, x) = p' x) (hv₁ : ∀ x, v (1, x) = q' x)
    (hb : ∀ t, ∀ x ∈ Cube.boundary (axis ℂ 0 (a+1)), u (t, x) = v (t, x)) :
    classAt (𝕜 := ℂ) (j := 0) a (pairDifferenceCube p q h) =
      classAt (𝕜 := ℂ) (j := 0) a (pairDifferenceCube p' q' h') :=
  classAt_hom a (post_hom (fun z => pairDifference (u z) (v z))
    ((continuous_difference u.continuous.subtype_val v.continuous.subtype_val).subtype_mk _)
    (fun x => congrArg₂ pairDifference (hu₀ x) (hv₀ x))
    (fun x => congrArg₂ pairDifference (hu₁ x) (hv₁ x))
    (fun t x hx => by
      rw [hb t x hx]
      exact Subtype.ext (difference_self (v (t, x)).property)))

theorem classAt_pairDifferenceCube_congr {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℕ)
    {p q p' q' : C(axis ℂ 0 (a+1) → I, Idempotent A ι)} (hp : p = p') (hq : q = q')
    (h : ∀ x ∈ Cube.boundary (axis ℂ 0 (a+1)), p x = q x)
    (h' : ∀ x ∈ Cube.boundary (axis ℂ 0 (a+1)), p' x = q' x) :
    classAt (𝕜 := ℂ) (j := 0) a (pairDifferenceCube p q h) =
      classAt (𝕜 := ℂ) (j := 0) a (pairDifferenceCube p' q' h') := by
  subst hp hq
  rfl

section Scalar

variable {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L] [IsScalarTower ℂ L L]
  [SMulCommClass ℂ L L] {κ : Type} [Fintype κ]

theorem continuous_scalarHom : Continuous (scalarHom (L := L)) :=
  (Analytic.scalarSection ℂ : ℂ →A[ℂ] Analytic.BanachUnitization ℂ L).continuous.comp
    (Analytic.scalarQuotient ℂ).continuous

theorem scalarHom_algebraMap (c : ℂ) :
    scalarHom (L := L) (algebraMap ℂ (Analytic.BanachUnitization ℂ L) c) = algebraMap ℂ _ c := by
  change Analytic.scalarSection ℂ (Analytic.scalarQuotient ℂ (algebraMap ℂ _ c)) = _
  rw [AlgHomClass.commutes, AlgHomClass.commutes]

theorem fst_algebraMap (c : ℂ) :
    (ofLp (algebraMap ℂ (Analytic.BanachUnitization ℂ L) c)).fst = c := by
  change Analytic.scalarQuotient ℂ (algebraMap ℂ (Analytic.BanachUnitization ℂ L) c) = c
  rw [AlgHomClass.commutes]
  rfl

theorem snd_algebraMap (c : ℂ) :
    (ofLp (algebraMap ℂ (Analytic.BanachUnitization ℂ L) c)).snd = 0 := by
  change (algebraMap ℂ (Unitization ℂ L) c).snd = 0
  simp [Unitization.algebraMap_eq_inl]

omit [Fintype κ] in
theorem scalarPart_of_isScalar {M : Matrix κ κ (Analytic.BanachUnitization ℂ L)}
    (h : IsScalarMatrix M) : scalarPart M = M := by
  ext i j
  obtain ⟨c, hc⟩ := h i j
  change scalarHom (M i j) = M i j
  rw [hc, scalarHom_algebraMap]

theorem scalarPart_idemFix [CompleteSpace L] [DecidableEq κ]
    {M : Matrix κ κ (Analytic.BanachUnitization ℂ L)}
    (hM : 4 * ‖M - M * M‖ < 1) (h : IsScalarMatrix M) : scalarPart (idemFix M) = idemFix M := by
  change (idemFix M).map scalarHom = _
  rw [← idemFix_map scalarHom continuous_scalarHom hM]
  exact congrArg idemFix (scalarPart_of_isScalar h)

end Scalar

theorem towerLocal_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (ρ : ℝ) (a : Matrix ι ι R) : ∀ k x, TowerLocal ρ a (fun _ _ => 0) k x
  | 0, _ => trivial
  | k + 1, x => ⟨towerLocal_zero ρ a k _, fun _ _ _ => by norm_num⟩

theorem exists_gap_ge {X : Type*} (z : EFin X) {M : ℕ} (hM : z.val.support.ncard ≤ M)
    (hM0 : 0 < M) : ∃ k < M, 1 / (M : ℝ) ≤ gap z (k + 1) := by
  by_contra! h
  have hlt : ∑ j ∈ Finset.Icc 1 M, gap z j < ∑ j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hM0⟩⟩ fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have := h (j - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  rw [sum_gap z hM, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one_div_cancel (by exact_mod_cast hM0.ne')] at hlt
  exact lt_irrefl _ hlt

theorem Psi_eq_zero {s : ℝ} (h : 3 / 2 ≤ |s|) : Psi s = 0 := by
  unfold Psi ramp
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem abs_lt_of_Psi_ne_zero {s : ℝ} (h : Psi s ≠ 0) : |s| < 3 / 2 := by
  by_contra h'
  exact h (Psi_eq_zero (not_lt.1 h'))

theorem top_eq_of_dist {X : Type*} (z z' : EFin X) {j : ℕ} (hj : 0 < j)
    (h : dist1 z z' < gap z j / (2 * j)) : top z j = top z' j := by
  obtain ⟨hg', hs⟩ := heavy z z' hj h
  have hj' : (0 : ℝ) < 2 * j := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    linarith
  have hg : 0 < gap z j := by
    have h0 : 0 < gap z j / (2 * j) := lt_of_le_of_lt (dist1_nonneg z z') h
    exact (div_pos_iff_of_pos_right hj').1 h0
  have hne : (heavySet z j).Nonempty := by
    rw [← Finset.card_pos, heavySet_card z hg]
    exact hj
  have hne' : (heavySet z' j).Nonempty := hs ▸ hne
  unfold top
  rw [dite_eq_left ⟨hg, hne⟩, dite_eq_left ⟨hg', hne'⟩]
  exact uniformOn_congr hs _ _

theorem bound_aux {C c : ℕ} (hc : 64 * C * 2 ^ C + C + 8 ≤ c) {na ε : ℝ} (hna : 0 ≤ na)
    (hε : 0 ≤ ε) (h : ε * (c * (1 + na) ^ c) < 1) :
    8 * ε ≤ 1 ∧ 4 * (C * (1 + na) ^ C * ε) < 1 ∧
      4 * (C * (2 * (1 + na)) ^ C * (16 * (1 + na) ^ 2 * ε)) < 1 := by
  have hq : 1 ≤ 1 + na := by linarith
  have hqc : 1 ≤ (1 + na) ^ c := one_le_pow₀ hq
  have hcR : (64 * C * 2 ^ C + C + 8 : ℝ) ≤ c := by exact_mod_cast hc
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h2C : (1 : ℝ) ≤ 2 ^ C := one_le_pow₀ (by norm_num)
  have hpow1 : (1 + na) ^ C ≤ (1 + na) ^ c := pow_le_pow_right₀ hq (by omega)
  have hpow2 : (1 + na) ^ (C + 2) ≤ (1 + na) ^ c := pow_le_pow_right₀ hq (by omega)
  have hmain : ε * (c * (1 + na) ^ c) ≥ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have : 8 * ε ≤ ε * (c * (1 + na) ^ c) := by
      have h8 : (8 : ℝ) ≤ c * (1 + na) ^ c := by
        calc (8 : ℝ) = 8 * 1 := by ring
          _ ≤ c * (1 + na) ^ c := by
            apply mul_le_mul _ hqc zero_le_one (by positivity)
            linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hC0)
              (by positivity : (0:ℝ) ≤ 2 ^ C)]
      nlinarith
    linarith
  · have : 4 * (C * (1 + na) ^ C * ε) ≤ ε * (c * (1 + na) ^ c) := by
      have h4 : (4 * C : ℝ) ≤ c := by nlinarith
      have : 4 * (C * (1 + na) ^ C) ≤ c * (1 + na) ^ c :=
        calc 4 * (C * (1 + na) ^ C) = (4 * C) * (1 + na) ^ C := by ring
          _ ≤ c * (1 + na) ^ c := mul_le_mul h4 hpow1 (by positivity) (by positivity)
      nlinarith
    linarith
  · have : 4 * (C * (2 * (1 + na)) ^ C * (16 * (1 + na) ^ 2 * ε)) ≤ ε * (c * (1 + na) ^ c) := by
      have e1 : 4 * (C * (2 * (1 + na)) ^ C * (16 * (1 + na) ^ 2 * ε)) =
          ε * ((64 * C * 2 ^ C) * (1 + na) ^ (C + 2)) := by
        rw [mul_pow, pow_add]; ring
      rw [e1]
      have h64 : (64 * C * 2 ^ C : ℝ) ≤ c := by linarith
      have : (64 * C * 2 ^ C) * (1 + na) ^ (C + 2) ≤ c * (1 + na) ^ c :=
        mul_le_mul h64 hpow2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left this hε
    linarith

theorem path_bounds {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {a e : B} (he : e * e = e)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {D : ℝ} (hd : ‖e - a‖ ≤ D) :
    ‖a + (s : ℂ) • (e - a)‖ ≤ ‖a‖ + D ∧
      ‖(a + (s : ℂ) • (e - a)) - (a + (s : ℂ) • (e - a)) * (a + (s : ℂ) • (e - a))‖ ≤
        D * (1 + 2 * ‖a‖ + 2 * D) := by
  have hsn : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact hs1
  have h1sn : ‖((1 - s : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hD : 0 ≤ D := (norm_nonneg _).trans hd
  have hsd : ‖(s : ℂ) • (e - a)‖ ≤ D :=
    (norm_smul_le _ _).trans (by nlinarith [norm_nonneg (e - a), norm_nonneg (s : ℂ)])
  set x := a + (s : ℂ) • (e - a) with hx
  have hxa : ‖x‖ ≤ ‖a‖ + D := (norm_add_le _ _).trans (by linarith)
  have hxe : x - e = ((1 - s : ℝ) : ℂ) • (a - e) := by
    rw [hx]
    push_cast
    module
  have hxe' : ‖x - e‖ ≤ D := by
    rw [hxe]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_sub_rev] at hd
    nlinarith [norm_nonneg (a - e), norm_nonneg ((1 - s : ℝ) : ℂ)]
  have hen : ‖e‖ ≤ ‖a‖ + D := by
    have : e = a + (e - a) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hid : x - x * x = (x - e) - (x * (x - e) + (x - e) * e) := by
    have : x - x * x = x - x * x - e + e * e := by rw [he]; abel
    rw [this]
    noncomm_ring
  refine ⟨hxa, ?_⟩
  rw [hid]
  calc ‖(x - e) - (x * (x - e) + (x - e) * e)‖
      ≤ ‖x - e‖ + (‖x‖ * ‖x - e‖ + ‖x - e‖ * ‖e‖) := by
        refine (norm_sub_le _ _).trans ?_
        have := (norm_add_le (x * (x - e)) ((x - e) * e)).trans
          (add_le_add (norm_mul_le x (x - e)) (norm_mul_le (x - e) e))
        linarith
    _ = ‖x - e‖ * (1 + ‖x‖ + ‖e‖) := by ring
    _ ≤ D * (1 + (‖a‖ + D) + (‖a‖ + D)) := by
        apply mul_le_mul hxe' (by linarith) (by positivity) hD
    _ = D * (1 + 2 * ‖a‖ + 2 * D) := by ring

section Main

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] {X : Type u} [MulAction G X]
  {A : Type w} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.StronglyContinuous]

omit [T2Space G] in
theorem norm_le_matrixNorm {ι : Type} [Fintype ι]
    (v : Matrix ι ι (Statement.TransferAlgebra α μ)) : ‖v‖ ≤ Statement.matrixNorm v := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim v 0, norm_zero]
    exact Real.iSup_nonneg fun i => Finset.sum_nonneg fun j _ => norm_nonneg _
  · rw [Matrix.linfty_opNorm_def]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
      (fun i => ∑ j, ‖v i j‖₊)
    rw [hi]
    push_cast
    exact le_ciSup (f := fun i => ∑ j, ‖v i j‖) (Set.finite_range _).bddAbove i

theorem towerLocal_shift (hP : TowerPropagates.{u, w}) (hW : EntryWitness.{u, w})
    {N : ℕ} (w : Fin N → EFin X) (r : ℝ) (hr : 0 ≤ r)
    (a : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ))
    (ha : LocallyCompact.HaarCrossedProduct.Propagates
      (fun i => (show LocallyCompact.ProbabilityPosition X from w i)) r a)
    (ρ Lc : ℝ) (hL : 0 ≤ Lc) (s : ℝ) (hs : |s| ≤ 1) (M : ℕ)
    (hsmall : Lc * (2 * M) * 6 ^ M * r < 1 / 2) :
    ∀ k ≤ M, ∀ x, TowerLocal ρ a (fun k i => s * (Lc * min (gap (w i) (k + 1)) 1)) k x := by
  intro k
  induction k with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro hk x
    refine ⟨ih (by omega) _, fun κ ν hne => ?_⟩
    have hprop := hP μ α (fun i => (show LocallyCompact.ProbabilityPosition X from w i)) r hr a ha
      ρ (fun k i => s * (Lc * min (gap (w i) (k + 1)) 1)) k (pairLeft x)
    obtain ⟨g, hg⟩ := hW μ α _ _ _ _ (hprop κ ν) hne
    have hd : dist1 (w (orig k κ)) (translate g (w (orig k ν))) ≤ 6 ^ k * r := hg
    have hgap := abs_gap_sub_le (w (orig k κ)) (translate g (w (orig k ν))) (k + 1)
    rw [gap_translate] at hgap
    set gi := gap (w (orig k κ)) (k + 1)
    set gj := gap (w (orig k ν)) (k + 1)
    have hmin : |min gi 1 - min gj 1| ≤ |gi - gj| := by
      have := abs_min_sub_min_le_max gi 1 gj 1
      simpa using this
    have hkM : ((k : ℝ) + 1) ≤ M := by exact_mod_cast hk
    have h6 : (6 : ℝ) ^ k ≤ 6 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgg : |gi - gj| ≤ 2 * ((k : ℝ) + 1) * (6 ^ k * r) := by
      refine hgap.trans ?_
      push_cast
      have : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by positivity
      exact mul_le_mul_of_nonneg_left hd this
    calc |s * (Lc * min gi 1) - s * (Lc * min gj 1)| = |s| * (Lc * |min gi 1 - min gj 1|) := by
          rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hL]
      _ ≤ 1 * (Lc * |gi - gj|) := by gcongr
      _ ≤ 1 * (Lc * (2 * ((k : ℝ) + 1) * (6 ^ k * r))) := by gcongr
      _ = Lc * (2 * ((k : ℝ) + 1)) * 6 ^ k * r := by ring
      _ ≤ Lc * (2 * M) * 6 ^ M * r := by gcongr
      _ < 1 / 2 := hsmall

end Main

section Estimates

def TowerEstimate (m C : ℕ) : Prop :=
  ∀ {R : Type u} [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (a : Matrix ι ι R) (sh : ℕ → ι → ℝ)
    (x : axis ℂ 0 m → I), TowerLocal ρ a sh m x →
      ‖tower ρ a sh m x‖ ≤ C * (1 + ‖a‖) ^ C ∧
      ‖tower ρ a sh m x - tower ρ a sh m x * tower ρ a sh m x‖ ≤ C * (1 + ‖a‖) ^ C * ‖a - a * a‖

variable {R : Type u} [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
    {K C N : ℕ} {a e : Matrix (Fin N) (Fin N) R}

theorem path_estimate (hCD : TowerEstimate.{u} (K+1) C)
    (hcorr : e * e = e) (h8 : 8 * ‖a - a * a‖ ≤ 1)
    (hd : ‖e - a‖ ≤ (2 * ‖a‖ + 1) * (2 * ‖a - a * a‖))
    (hsecond : 4 * (C * (2 * (1 + ‖a‖)) ^ C * (16 * (1 + ‖a‖) ^ 2 * ‖a - a * a‖)) < 1) :
    ∀ (t : I) (x : axis ℂ 0 (K + 1) → I),
      4 * ‖tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x -
        tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x *
          tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x‖ < 1 := by
  generalize hDg : (2 * ‖a‖ + 1) * (2 * ‖a - a * a‖) = D at hd
  have hD1 : D ≤ 4 * (1 + ‖a‖) * ‖a - a * a‖ := by
    rw [← hDg]
    nlinarith [norm_nonneg a, norm_nonneg (a - a * a)]
  have hD2 : D ≤ (1 + ‖a‖) / 2 := by
    rw [← hDg]
    have h5 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 * ‖a‖ + 1)
    nlinarith [norm_nonneg a]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hd
  intro t x
  obtain ⟨hn, hdd⟩ := path_bounds hcorr t.2.1 t.2.2 hd
  have h5 := (hCD (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) x
    (towerLocal_zero _ _ _ _)).2
  have hat : 1 + ‖a + ((t : ℝ) : ℂ) • (e - a)‖ ≤ 2 * (1 + ‖a‖) := by
    linarith [norm_nonneg a]
  have hdd' : ‖(a + ((t : ℝ) : ℂ) • (e - a)) -
      (a + ((t : ℝ) : ℂ) • (e - a)) * (a + ((t : ℝ) : ℂ) • (e - a))‖ ≤
        16 * (1 + ‖a‖) ^ 2 * ‖a - a * a‖ := by
    refine hdd.trans ?_
    calc D * (1 + 2 * ‖a‖ + 2 * D) ≤ (4 * (1 + ‖a‖) * ‖a - a * a‖) * (4 * (1 + ‖a‖)) :=
          mul_le_mul hD1 (by linarith [norm_nonneg a]) (by positivity) (by positivity)
      _ = 16 * (1 + ‖a‖) ^ 2 * ‖a - a * a‖ := by ring
  calc _ ≤ 4 * (C * (1 + ‖a + ((t : ℝ) : ℂ) • (e - a)‖) ^ C *
        ‖(a + ((t : ℝ) : ℂ) • (e - a)) -
          (a + ((t : ℝ) : ℂ) • (e - a)) * (a + ((t : ℝ) : ℂ) • (e - a))‖) := by linarith
    _ ≤ 4 * (C * (2 * (1 + ‖a‖)) ^ C * (16 * (1 + ‖a‖) ^ 2 * ‖a - a * a‖)) := by
        gcongr
    _ < 1 := hsecond

theorem shift_estimate {X : Type*} (w : Fin N → EFin X) (hCD : TowerEstimate.{u} (K+1) C)
    (hloc1 : ∀ t : I, ∀ x, TowerLocal (LB K) a (shT K w t) (K+1) x)
    (hfirst : 4 * (C * (1 + ‖a‖) ^ C * ‖a - a * a‖) < 1) :
    ∀ (t : I) (x : axis ℂ 0 (K + 1) → I),
      4 * ‖tower (LB K) a (shT K w t) (K + 1) x -
        tower (LB K) a (shT K w t) (K + 1) x * tower (LB K) a (shT K w t) (K + 1) x‖ < 1 := by
  intro t x
  have h5 := (hCD (LB K) a (shT K w t) x (hloc1 t x)).2
  calc _ ≤ 4 * (C * (1 + ‖a‖) ^ C * ‖a - a * a‖) := by linarith
    _ < 1 := hfirst

end Estimates

theorem shift_bounds {X : Type*} (K : ℕ) {N : ℕ} (w : Fin N → EFin X) :
    ∀ t : I, ∀ k i, 0 ≤ shT K w t k i ∧ shT K w t k i + 3 / 2 ≤ 2 * LB K := by
  have hL5 := LB_ge K
  have hLpos : 0 < LB K := by linarith
  intro t k i
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have h2 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have h5 : 0 ≤ min (gap (w i) (k + 1)) 1 := le_min (gap_nonneg _ _) zero_le_one
  have h6 : min (gap (w i) (k + 1)) 1 ≤ 1 := min_le_right _ _
  have h7 : (1 - (t : ℝ)) * (LB K * min (gap (w i) (k + 1)) 1) ≤ 1 * (LB K * 1) :=
    mul_le_mul h2 (mul_le_mul_of_nonneg_left h6 hLpos.le) (mul_nonneg hLpos.le h5) zero_le_one
  exact ⟨mul_nonneg h1 (mul_nonneg hLpos.le h5), by unfold shT; linarith⟩

end Bost.Graph.Bott
