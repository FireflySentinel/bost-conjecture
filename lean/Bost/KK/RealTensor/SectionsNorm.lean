module

public import Bost.KK.RealTensor.SectionsConstant

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {E A : Type u}
  [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

theorem central_absorb (q h : C(T, ℝ)) (hq : q * h = q) (y c : Carrier C(T, E) A) :
    centralMultiplier q (c + centralMultiplier h (y - c)) = centralMultiplier q y := by
  rw [map_add, centralMultiplier_comp, hq, ← map_add, add_sub_cancel]

theorem exists_partition_data {ι : Type*} [Finite ι] (U : ι → Set T) (hU : ∀ i, IsOpen (U i))
    (hc : (Set.univ : Set T) ⊆ ⋃ i, U i) : ∃ g h : ι → C(T, ℝ),
      (∀ t, ∑ᶠ i, (g i * g i) t = 1) ∧ (∀ i, g i * g i * h i = g i * g i) ∧
        (∀ i t, h i t ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i t, h i t ≠ 0 → t ∈ U i := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hc
  let g (i : ι) : C(T, ℝ) := ⟨fun t => Real.sqrt (ρ i t), (ρ i).continuous.sqrt⟩
  have hgg (i : ι) (t : T) : (g i * g i) t = ρ i t := Real.mul_self_sqrt (ρ.nonneg i t)
  have hex (i : ι) : ∃ h : C(T, ℝ), Set.EqOn h 0 (U i)ᶜ ∧ Set.EqOn h 1 (tsupport (ρ i)) ∧
      ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 :=
    exists_continuous_zero_one_of_isClosed (hU i).isClosed_compl (isClosed_tsupport _)
      (Set.disjoint_left.2 fun t ht ht' => ht (hρ i ht'))
  choose h h0 h1 h01 using hex
  refine ⟨g, h, fun t => ?_, fun i => ContinuousMap.ext fun t => ?_, h01, fun i t ht => ?_⟩
  · rw [← ρ.sum_eq_one (Set.mem_univ t)]
    exact finsum_congr fun i => hgg i t
  · change (g i * g i) t * h i t = (g i * g i) t
    rw [hgg]
    by_cases ht : t ∈ tsupport (ρ i)
    · rw [show h i t = 1 from h1 i ht, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  · by_contra hn
    exact ht (h0 i hn)

omit [T2Space T] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E] [NonUnitalNormedRing A]
  [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A] [IsScalarTower ℝ A A]
  [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem exists_finite_cover (S : Finset (C(T, E) × A)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset T, (Set.univ : Set T) ⊆
        ⋃ i : F, ⋂ p ∈ S, {t | ‖p.1 t - p.1 i.1‖ < δ} := by
  let U (x : T) : Set T := ⋂ p ∈ S, {t | ‖p.1 t - p.1 x‖ < δ}
  have hU (x : T) : IsOpen (U x) := isOpen_biInter_finset fun p _ =>
    isOpen_lt (p.1.continuous.sub continuous_const).norm continuous_const
  have hxU (x : T) : x ∈ U x := Set.mem_iInter₂.2 fun p _ => by
    change ‖p.1 x - p.1 x‖ < δ
    rwa [sub_self, norm_zero]
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  refine ⟨F, fun t ht => ?_⟩
  obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.1 (hF ht)
  exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, htx⟩

theorem norm_le_of_evaluations (z : Carrier C(T, E) A) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ t, ‖map (evaluationHom (E := E) t) (NonUnitalStarAlgHom.id ℝ A) z‖ ≤ M) :
    ‖z‖ ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.mem_closure_iff.1
    (denseRange_tens (D := C(T, E)) (A := A) z) (ε / 4) (by positivity)
  rw [dist_eq_norm] at hs
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset s
  have hy : tens C(T, E) A s = ∑ p ∈ S, tmul p.1 p.2 := by
    rw [hS, map_sum]
    rfl
  rw [hy] at hs
  let N : ℝ := ∑ p ∈ S, ‖p.2‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ : ℝ := ε / (4 * (1 + N))
  have hδ : 0 < δ := by positivity
  have hδN : δ * N ≤ ε / 4 := by
    have h : δ * (1 + N) = ε / 4 := by
      simp only [δ]
      field_simp
    nlinarith
  obtain ⟨F, hcover⟩ := exists_finite_cover (A := A) (E := E) S hδ
  obtain ⟨g, h, hg1, hgh, h01, hsupp⟩ := exists_partition_data
    (fun i : F => ⋂ p ∈ S, {t | ‖p.1 t - p.1 i.1‖ < δ})
    (fun i => isOpen_biInter_finset fun p _ =>
      isOpen_lt (p.1.continuous.sub continuous_const).norm continuous_const) hcover
  have hg : ∑ i, g i * g i = 1 := ContinuousMap.ext fun t => by
    rw [ContinuousMap.sum_apply, ContinuousMap.one_apply, ← hg1 t, finsum_eq_sum_of_fintype]
  let y : Carrier C(T, E) A := ∑ p ∈ S, tmul p.1 p.2
  let c (i : F) : Carrier C(T, E) A := constantReplacement (A := A) i.1 y
  let v (i : F) : Carrier C(T, E) A := c i + centralMultiplier (h i) (y - c i)
  have hv (i : F) : ‖v i‖ ≤ M + ε / 2 := by
    have h₁ : ‖c i‖ ≤ M + ε / 4 := norm_constantReplacement_tens i.1 z y (hM i.1) hs.le
    have h₂ : ‖centralMultiplier (h i) (y - c i)‖ ≤ δ * N :=
      norm_central_sub_constant S i.1 (h i) (h01 i) hδ.le fun t ht p hp =>
        le_of_lt (Set.mem_iInter₂.1 (hsupp i t ht) p hp)
    exact (norm_add_le _ _).trans ((add_le_add h₁ (h₂.trans hδN)).trans_eq (by ring))
  have htot : ∑ i, centralMultiplier (g i * g i) (v i) = y := by
    rw [Finset.sum_congr rfl fun i _ => central_absorb (g i * g i) (h i) (hgh i) y (c i),
      ← centralMultiplier_sum, hg, centralMultiplier_one]
  have hsn := norm_sum_central_le g hg v (by positivity) hv
  rw [htot] at hsn
  have hfin := norm_le_insert' z y
  linarith

end Bost.KK.RealTensor
