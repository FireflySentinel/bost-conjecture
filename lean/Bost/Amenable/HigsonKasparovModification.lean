module

public import Bost.Amenable.HigsonKasparovStageLifted
public import Bost.Amenable.HigsonKasparovMixLimit
public import Bost.Amenable.HigsonKasparovRootChoice

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action} (τ : ExtensionLift P E)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V
local notation "val" => E.normContinuousEndomorphism

def liftValue (w : StageData P) (a : A) (g : G) : C :=
  τ.lift (w.element * a * P.obj.alg.action g w.element)

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem continuous_liftValue (w : StageData P) (a : A) : Continuous (liftValue τ w a) :=
  τ.lift.continuous.comp (continuous_const.mul
    (IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) w.element))

structure GoodLift (w : StageData P) where
  lift : CrossedLift P E
  continuous (a : A) : Continuous fun g => lift.map g a
  sub_mem (g : G) (a : A) : lift.map g a - liftValue τ w a g ∈ compactPart E

theorem exists_modification (hD : ∀ (g : G) (b : B), D.alg.action g b = b) {w w' : StageData P}
    (L : GoodLift τ w) (M : GoodLift τ w') {n : ℕ} (d : Fin n → A) {K : Set G} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ g ∈ K, ∀ j, ‖w.element * d j * P.obj.alg.action g w.element - d j‖ < ε)
    (hw' : ∀ g ∈ K, ∀ j, ‖w'.element * d j * P.obj.alg.action g w'.element - d j‖ < ε) :
    ∃ N : GoodLift τ w', ∀ g ∈ K, ∀ j,
      ‖N.lift.map g (d j) - L.lift.map g (d j)‖ ≤ ε * (2 * ‖d j‖ + 5) := by
  classical
  have hcont (j : Fin n) : Continuous fun g =>
      (M.lift.map g (d j) - liftValue τ w' (d j) g) -
        (L.lift.map g (d j) - liftValue τ w (d j) g) :=
    ((M.continuous _).sub (continuous_liftValue τ w' _)).sub
      ((L.continuous _).sub (continuous_liftValue τ w _))
  let S : Set C := ⋃ j, ((fun g => L.lift.map g (d j)) '' K ∪ (fun g => M.lift.map g (d j)) '' K)
  let T : Set C := ⋃ j, (fun g => (M.lift.map g (d j) - liftValue τ w' (d j) g) -
    (L.lift.map g (d j) - liftValue τ w (d j) g)) '' K
  have hS : IsCompact S := isCompact_iUnion fun j =>
    (hK.image (L.continuous _)).union (hK.image (M.continuous _))
  have hT : IsCompact T := isCompact_iUnion fun j => hK.image (hcont j)
  have hTJ : ∀ k ∈ T, k ∈ (compactStarIdeal (E := E)).ideal := by
    intro k hk
    obtain ⟨j, g, _, rfl⟩ := mem_iUnion.mp hk
    exact (mem_compactStarIdeal _).mpr ((compactPart E).sub_mem (M.sub_mem _ _) (L.sub_mem _ _))
  obtain ⟨p, q, hp, hq, hpq, hpJ, hqJ, hcomm, hT', hinv⟩ :=
    exists_quasicentralPair E.normContinuousEndomorphismAction compactStarIdeal
      (fun g a ha => (mem_compactStarIdeal _).mpr
        (compactPart_translate E g ((mem_compactStarIdeal _).mp ha))) hS hT hTJ hK hε
  let part : Partition2 E := ⟨p, q, hp, hq, hpq⟩
  have hpK : p ∈ compactPart E := (mem_compactStarIdeal _).mp hpJ
  have hqK : q - 1 ∈ compactPart E := (mem_compactStarIdeal _).mp hqJ
  have hmap (g : G) (a : A) : (L.lift.mix part M.lift hD).map g a =
      p * (L.lift.map g a * E.normContinuousEndomorphismAction g p) +
        q * (M.lift.map g a * E.normContinuousEndomorphismAction g q) := rfl
  have hc (a : A) : Continuous fun g => (L.lift.mix part M.lift hD).map g a := by
    simp only [hmap]
    exact (continuous_const.mul ((L.continuous a).mul
        (IsometricAction.StronglyContinuous.continuous_orbit
          (α := E.normContinuousEndomorphismAction) p))).add
      (continuous_const.mul ((M.continuous a).mul
        (IsometricAction.StronglyContinuous.continuous_orbit
          (α := E.normContinuousEndomorphismAction) q)))
  have hm (g : G) (a : A) :
      (L.lift.mix part M.lift hD).map g a - liftValue τ w' a g ∈ compactPart E := by
    have h1 : E.normContinuousEndomorphismAction g q - 1 ∈ compactPart E := by
      have h := compactPart_translate E g hqK
      have h2 : E.normContinuousEndomorphismAction g 1 = 1 :=
        E.normContinuousEndomorphism_injective (E.conjugation_one g)
      rwa [map_sub, h2] at h
    set α' := E.normContinuousEndomorphismAction g q
    set α'' := E.normContinuousEndomorphismAction g p
    have he : (L.lift.mix part M.lift hD).map g a - liftValue τ w' a g =
        p * (L.lift.map g a * α'') + (q - 1) * (M.lift.map g a * α') +
          M.lift.map g a * (α' - 1) + (M.lift.map g a - liftValue τ w' a g) := by
      rw [hmap]
      noncomm_ring
    rw [he]
    exact (compactPart E).add_mem ((compactPart E).add_mem ((compactPart E).add_mem
      (compactPart_mul_right E _ hpK) (compactPart_mul_right E _ hqK))
      (compactPart_mul_left E _ h1)) (M.sub_mem g a)
  refine ⟨⟨L.lift.mix part M.lift hD, hc, hm⟩, fun g hg j => ?_⟩
  change ‖(L.lift.mix part M.lift hD).map g (d j) - L.lift.map g (d j)‖ ≤ _
  set X := L.lift.map g (d j) with hX
  set Y := M.lift.map g (d j) with hY
  set p' := E.normContinuousEndomorphismAction g p with hp'
  set q' := E.normContinuousEndomorphismAction g q with hq'
  have hXS : X ∈ S := mem_iUnion.mpr ⟨j, Or.inl ⟨g, hg, rfl⟩⟩
  have hYS : Y ∈ S := mem_iUnion.mpr ⟨j, Or.inr ⟨g, hg, rfl⟩⟩
  have hXn : ‖X‖ ≤ ‖d j‖ := L.lift.norm_le g (d j)
  have hYn : ‖Y‖ ≤ ‖d j‖ := M.lift.norm_le g (d j)
  have hpart (r : C) (hr : star r = r) (s : C) (hs : star s = s) (h : r * r + s * s = 1) :
      ‖r‖ ≤ 1 := by
    let : PartialOrder C := CStarAlgebra.spectralOrder _
    let : StarOrderedRing C := CStarAlgebra.spectralOrderedRing _
    have h0 : star r * r ≤ 1 := by
      rw [hr, ← h]
      refine le_add_of_nonneg_right ?_
      have := star_mul_self_nonneg s
      rwa [hs] at this
    have h1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg r)).mpr h0
    rw [CStarRing.norm_star_mul_self] at h1
    nlinarith [norm_nonneg r]
  have hpn : ‖p‖ ≤ 1 := hpart p hp q hq hpq
  have hqn : ‖q‖ ≤ 1 := hpart q hq p hp (by rw [add_comm]; exact hpq)
  have he : (L.lift.mix part M.lift hD).map g (d j) - X =
      p * (X * (p' - p)) + (p * X - X * p) * p + q * (Y * (q' - q)) + (q * Y - Y * q) * q +
        (Y - X) * (q * q) := by
    have h : X * (p * p) + X * (q * q) = X := by rw [← mul_add, hpq, mul_one]
    rw [hmap, ← hX, ← hY, ← hp', ← hq']
    conv_lhs => arg 2; rw [← h]
    noncomm_ring
  have hsm (r : C) (hr : ‖r‖ ≤ 1) (Z : C) (hZ : ‖Z‖ ≤ ‖d j‖) (s : C) (hs : ‖s‖ ≤ ε) :
      ‖r * (Z * s)‖ ≤ ‖d j‖ * ε := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hr ?_ (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
    exact (norm_mul_le _ _).trans (mul_le_mul hZ hs (norm_nonneg _) (norm_nonneg _))
  have hsm' (s : C) (hs : ‖s‖ ≤ ε) (r : C) (hr : ‖r‖ ≤ 1) : ‖s * r‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_mul hs hr (norm_nonneg _) hε.le).trans_eq (mul_one _))
  have h1 := hsm p hpn X hXn (p' - p) (hinv g hg).1.le
  have h2 := hsm' _ (hcomm X hXS).1.le p hpn
  have h3 := hsm q hqn Y hYn (q' - q) (hinv g hg).2.le
  have h4 := hsm' _ (hcomm Y hYS).2.le q hqn
  have h5 : ‖(Y - X) * (q * q)‖ ≤ ε + 2 * ε := by
    let k : C := (Y - liftValue τ w' (d j) g) - (X - liftValue τ w (d j) g)
    have hk : k ∈ T := mem_iUnion.mpr ⟨j, g, hg, rfl⟩
    have h6 : (Y - X) * (q * q) =
        k * (q * q) + (liftValue τ w' (d j) g - liftValue τ w (d j) g) * (q * q) := by
      rw [← add_mul]
      congr 1
      simp only [k]
      abel
    have h7 : ‖liftValue τ w' (d j) g - liftValue τ w (d j) g‖ ≤ 2 * ε := by
      rw [liftValue, liftValue, ← map_sub]
      refine (τ.norm_le _).trans ?_
      refine (norm_sub_le_norm_sub_add_norm_sub _ (d j) _).trans ?_
      rw [norm_sub_rev (d j), two_mul]
      exact add_le_add (hw' g hg j).le (hw g hg j).le
    have h8 : ‖q * q‖ ≤ 1 := (norm_mul_le _ _).trans ((by nlinarith [norm_nonneg q] : ‖q‖ * ‖q‖ ≤ 1))
    rw [h6]
    refine (norm_add_le _ _).trans (add_le_add (hT' k hk).le ?_)
    exact (norm_mul_le _ _).trans ((mul_le_mul h7 h8 (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _))
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_
  nlinarith

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem nonempty_goodLift [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (c : Cutoff μ P)
    (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (w : StageData P) :
    Nonempty (GoodLift τ w) :=
  ⟨⟨stageLift c τ w hD, stage_continuous c τ w, stage_sub_lift_mem c τ w⟩⟩

theorem exists_crossedLift (hD : ∀ (g : G) (b : B), D.alg.action g b = b) :
    ∃ F : CrossedLift P E, (∀ a, Continuous fun g => F.map g a) ∧
      ∀ g a, F.map g a - τ.lift a ∈ compactPart E := by
  classical
  borelize G
  obtain ⟨c⟩ := nonempty_cutoff (haar : Measure G) P
  have : SeparableSpace A := P.obj.admissible.2.2
  let d : ℕ → A := denseSeq A
  let X : CompactExhaustion G := CompactExhaustion.choice G
  let K (n : ℕ) : Set G := insert 1 (X n)
  have hK (n : ℕ) : IsCompact (K n) := (X.isCompact n).insert 1
  have hKm {m n : ℕ} (h : m ≤ n) : K m ⊆ K n := insert_subset_insert (X.subset h)
  have h1K (n : ℕ) : (1 : G) ∈ K n := mem_insert _ _
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have he (n : ℕ) : 0 < e n := by positivity
  have hw (n : ℕ) := exists_stageData (P := P) ((Finset.range (n + 1)).image d) (hK n) (he n)
  choose w hw using hw
  have hwd (n : ℕ) {g : G} (hg : g ∈ K n) {j : ℕ} (hj : j ≤ n) :
      ‖(w n).element * d j * P.obj.alg.action g (w n).element - d j‖ < e n :=
    hw n g hg _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hM (n : ℕ) : Nonempty (GoodLift τ (w n)) := nonempty_goodLift τ c hD (w n)
  have hstep (n : ℕ) (L : GoodLift τ (w n)) : ∃ N : GoodLift τ (w (n + 1)),
      ∀ g ∈ K n, ∀ j : Fin (n + 1),
        ‖N.lift.map g (d j) - L.lift.map g (d j)‖ ≤ e n * (2 * ‖d j‖ + 5) := by
    obtain ⟨M⟩ := hM (n + 1)
    refine exists_modification τ hD L M (fun j : Fin (n + 1) => d j) (hK n) (he n)
      (fun g hg j => hwd n hg (Nat.le_of_lt_succ j.isLt)) (fun g hg j => ?_)
    refine (hwd (n + 1) (hKm (Nat.le_succ n) hg)
      ((Nat.le_of_lt_succ j.isLt).trans (Nat.le_succ n))).trans_le ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  choose next hnext using hstep
  obtain ⟨L₀⟩ := hM 0
  let L (n : ℕ) : GoodLift τ (w n) := Nat.rec L₀ next n
  have hL (n j : ℕ) (hj : j ≤ n) (g : G) (hg : g ∈ K n) :
      ‖(L (n + 1)).lift.map g (d j) - (L n).lift.map g (d j)‖ ≤ e n * (2 * ‖d j‖ + 5) :=
    hnext n (L n) g hg ⟨j, Nat.lt_succ_of_le hj⟩
  have hbound (n : ℕ) (g : G) (a b : A) :
      ‖(L n).lift.map g a - (L n).lift.map g b‖ ≤ ‖a - b‖ := by
    rw [← map_sub]
    exact (L n).lift.norm_le g _
  have hcd (m j : ℕ) : UniformCauchySeqOn (fun n g => (L n).lift.map g (d j)) atTop (K m) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    let c₀ : ℝ := 2 * ‖d j‖ + 5
    have hc₀ : 0 < c₀ := by positivity
    have ht : Tendsto (fun n => 2 * c₀ * e n) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * c₀)
      rwa [mul_zero] at h
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ht.eventually_lt_const (half_pos hε)).and (eventually_ge_atTop (max m j)))
    refine ⟨N, fun k hk l hl g hg => ?_⟩
    have hmj : max m j ≤ N := (hN N le_rfl).2
    have htail (k : ℕ) (hk : N ≤ k) :
        dist ((L N).lift.map g (d j)) ((L k).lift.map g (d j)) ≤
          2 * c₀ * e N - 2 * c₀ * e k := by
      induction k, hk using Nat.le_induction with
      | base => rw [dist_self, sub_self]
      | succ k hk ih =>
        have h1 : dist ((L k).lift.map g (d j)) ((L (k + 1)).lift.map g (d j)) ≤ e k * c₀ := by
          rw [dist_comm, dist_eq_norm]
          exact hL k j ((le_max_right _ _).trans (hmj.trans hk)) g
            (hKm ((le_max_left _ _).trans (hmj.trans hk)) hg)
        have h2 : e (k + 1) = e k * (1 / 2) := pow_succ _ _
        refine (dist_triangle _ ((L k).lift.map g (d j)) _).trans ?_
        rw [h2]
        linarith
    have h3 (k : ℕ) (hk : N ≤ k) :
        dist ((L N).lift.map g (d j)) ((L k).lift.map g (d j)) ≤ 2 * c₀ * e N :=
      (htail k hk).trans (sub_le_self _ (mul_nonneg (by positivity) (he k).le))
    have h5 : 2 * c₀ * e N < ε / 2 := (hN N le_rfl).1
    refine (dist_triangle_left _ _ ((L N).lift.map g (d j))).trans_lt ?_
    linarith [h3 k hk, h3 l hl]
  have hca (m : ℕ) (a : A) : UniformCauchySeqOn (fun n g => (L n).lift.map g a) atTop (K m) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨b, ⟨j, rfl⟩, hab⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq A a)
      (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hcd m j) (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl g hg => ?_⟩
    have hclose (k : ℕ) : dist ((L k).lift.map g a) ((L k).lift.map g (d j)) < ε / 3 := by
      rw [dist_eq_norm]
      exact (hbound k g _ _).trans_lt ((dist_eq_norm a (d j)) ▸ hab)
    have h := dist_triangle4 ((L k).lift.map g a) ((L k).lift.map g (d j))
      ((L l).lift.map g (d j)) ((L l).lift.map g a)
    rw [dist_comm ((L l).lift.map g (d j))] at h
    linarith [hclose k, hclose l, hN k hk l hl g hg]
  have hmem (g : G) : ∃ m, K m ∈ 𝓝 g := by
    obtain ⟨m, hm⟩ := X.exists_mem g
    exact ⟨m + 1, mem_of_superset (mem_interior_iff_mem_nhds.mp (X.subset_interior_succ m hm))
      (subset_insert _ _)⟩
  have hlim (g : G) (a : A) : ∃ x : C, Tendsto (fun n => (L n).lift.map g a) atTop (𝓝 x) := by
    obtain ⟨m, hm⟩ := hmem g
    exact cauchySeq_tendsto_of_complete ((hca m a).cauchySeq (mem_of_mem_nhds hm))
  choose f hf using hlim
  obtain ⟨F, hF⟩ := exists_limitLift (fun n => (L n).lift) f hf
  refine ⟨F, fun a => ?_, fun g a => ?_⟩
  · simp only [hF]
    refine continuous_iff_continuousAt.mpr fun g => ?_
    obtain ⟨m, hm⟩ := hmem g
    have h := (hca m a).tendstoUniformlyOn_of_tendsto fun x _ => hf x a
    exact (h.continuousOn (Frequently.of_forall fun n =>
      ((L n).continuous a).continuousOn)).continuousAt hm
  rw [hF]
  obtain ⟨m, hm⟩ := hmem g
  have hg : g ∈ K m := mem_of_mem_nhds hm
  have hwa : Tendsto (fun n => (w n).element * a * P.obj.alg.action g (w n).element) atTop
      (𝓝 a) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨b, ⟨j, rfl⟩, hab⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq A a)
      (ε / 3) (by positivity)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ht.eventually_lt_const (by positivity : 0 < ε / 3)).and (eventually_ge_atTop (max m j)))
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hwd n (hKm ((le_max_left _ _).trans (hN n hn).2) hg)
      ((le_max_right _ _).trans (hN n hn).2)
    have h2 : ‖a - d j‖ < ε / 3 := (dist_eq_norm a (d j)) ▸ hab
    have h3 : ‖(w n).element * (a - d j) * P.obj.alg.action g (w n).element‖ ≤ ‖a - d j‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [P.obj.alg.action.norm_apply]
      refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
      have h4 := (w n).norm_le
      have h5 : ‖(w n).element‖ * ‖a - d j‖ * ‖(w n).element‖ ≤ 1 * ‖a - d j‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) h4 (norm_nonneg _)
          (by positivity)
      simpa only [one_mul, mul_one] using h5
    have h6 : (w n).element * a * P.obj.alg.action g (w n).element - a =
        (w n).element * (a - d j) * P.obj.alg.action g (w n).element +
          ((w n).element * d j * P.obj.alg.action g (w n).element - d j) - (a - d j) := by
      rw [mul_sub, sub_mul]
      abel
    have h7 : e n < ε / 3 := (hN n hn).1
    rw [dist_eq_norm, h6]
    refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt (add_le_add (norm_add_le _ _) le_rfl) ?_)
    linarith
  have h1 : Tendsto (fun n => (L n).lift.map g a - liftValue τ (w n) a g) atTop
      (𝓝 (f g a - τ.lift a)) :=
    (hf g a).sub ((τ.lift.continuous.tendsto a).comp hwa)
  exact (isClosed_compactPart E).mem_of_tendsto h1
    (Eventually.of_forall fun n => (L n).sub_mem g a)

end Bost.Amenable.HigsonKasparov.ProperExtension
