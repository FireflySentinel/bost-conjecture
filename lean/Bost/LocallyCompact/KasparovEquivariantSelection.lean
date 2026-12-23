module

public import Bost.LocallyCompact.KasparovEquivariantCombination
public import Bost.LocallyCompact.NormContinuousCompactApproximateUnit
public import Bost.Analytic.KasparovTechnicalSelection
public import Bost.Analytic.CStarSqrtUniform

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)
    [E.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ]

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "J" => E.hilbert.compactIdeal
local notation "t" => HilbertModule.technicalTolerance

local instance equivariantSelectionOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance equivariantSelectionStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


private theorem tolerance_pos (n : ℕ) : 0 < t n := by unfold HilbertModule.technicalTolerance; positivity
private theorem tolerance_summable : Summable t :=
  summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem compactExhaustion_bounds_summable (K : CompactExhaustion G) (f : ℕ → G → ℝ)
    (hAll : ∀ i g, f i g ≤ 2)
    (hEventually : ∀ i, 1 ≤ i → ∀ g ∈ K i, f i g ≤ t i) :
    ∀ C : Set G, IsCompact C → ∃ b : ℕ → ℝ, Summable b ∧ ∀ i g, g ∈ C → f i g ≤ b i := by
  intro C hC
  obtain ⟨N,hN⟩ := K.exists_superset_of_isCompact hC
  let L := max N 1
  let b (i : ℕ) : ℝ := if L ≤ i then t i else 2
  have hb : Summable b := tolerance_summable.of_norm_bounded_eventually_nat (by
    filter_upwards [eventually_ge_atTop L] with i hi
    simp only [b,ite_eq_left hi,Real.norm_of_nonneg (tolerance_pos i).le,le_rfl])
  refine ⟨b,hb,fun i g hg => ?_⟩
  by_cases hi : L ≤ i
  · rw [show b i=t i from ite_eq_left hi]
    exact hEventually i ((le_max_right N 1).trans hi) g (K.subset ((le_max_left N 1).trans hi) (hN hg))
  · rw [show b i=2 from ite_eq_right hi]
    exact hAll i g

omit [T2Space G] in
include μ in
theorem exists_haarTechnicalSelection [SeparableSpace (M).V] (K : CompactExhaustion G) (a b c v : ℕ → D)
    (hS : ∀ n, a n ∈ E.normContinuousEndomorphisms ∧ b n ∈ E.normContinuousEndomorphisms ∧
      c n ∈ E.normContinuousEndomorphisms)
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hva : ∀ n j, j ≤ n → ‖(1-v n)*a j‖ ≤ t n)
    (hvb : ∀ n j, j ≤ n → v n*b j ∈ J)
    (hvc : ∀ n j, j ≤ n → ‖v n*c j-c j*v n‖ ≤ t n)
    (hvEq : ∀ n g, g ∈ K n → ‖E.translate g (v n)-v n‖ ≤ t n) :
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g k) ∧
      (∀ g, E.translate g m-m ∈ J ∧ E.translate g k-k ∈ J) ∧
      (∀ j, k*a j ∈ J) ∧ (∀ j, m*b j ∈ J) ∧ (∀ j, m*c j-c j*m ∈ J) := by
  choose θ hθ hSqrt using fun n => exists_sqrt_sub_sqrt_bound («D» := (D)) (tolerance_pos n)
  let ε (n : ℕ) := min (θ n/4) (θ (n+1)/4)
  let P (u : ℕ → D) : Prop := ∀ n g, g ∈ K (n+1) → ‖E.translate g (u (n+1))-u (n+1)‖ < ε n
  have hε (n : ℕ) : 0 < ε n := lt_min (div_pos (hθ n) (by norm_num)) (div_pos (hθ (n+1)) (by norm_num))
  obtain ⟨u,hu₀,huMon,huEq,huJ,hu₁,huStrong,hA,hB,hC⟩ := (M).exists_compactTechnicalSeries a b c v
    hv hva hvb hvc E.normContinuousEndomorphisms hS P (by
      intro F W δ hδ hW hF
      obtain ⟨u,hu₀,huMon,hu,hA,hC,hEq⟩ := E.exists_monotoneHaarCompactSequence μ (fun n => K (n+1))
        (fun n => K.isCompact (n+1)) F W δ ε hδ hε hF hW
      exact ⟨u,hu₀,huMon,hEq,hu,hA,hC⟩)
  have hpos (n : ℕ) : 0 ≤ u n := by simpa only [hu₀] using huMon (Nat.zero_le n)
  let p (n : ℕ) := u (n+1)-u n
  let q (n : ℕ) := CFC.sqrt (p n)
  have hp (n : ℕ) : 0 ≤ p n := sub_nonneg.mpr (huMon (Nat.le_succ n))
  have hp₁ (n : ℕ) : p n ≤ 1 := (sub_le_self _ (hpos n)).trans (hu₁ _)
  have hq₁ (n : ℕ) : ‖q n‖ ≤ 1 := by
    change ‖CFC.sqrt (p n)‖ ≤ 1
    rw [CFC.norm_sqrt _ (hp n)]
    exact Real.sqrt_le_one.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (hp n)).mpr (hp₁ n))
  let f (n : ℕ) (g : G) := ‖E.translate g (q n)-q n‖
  let g' (n : ℕ) (g : G) := ‖E.translate g (v n)-v n‖
  have bound (z : D) (hz : ‖z‖ ≤ 1) (g : G) : ‖E.translate g z-z‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [show ‖E.translate g z‖=‖z‖ from E.norm_translateMap_apply g z.val]
      linarith)
  have hq (n : ℕ) (hn : 1 ≤ n) (g : G) (hg : g ∈ K n) : f n g ≤ t n := by
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, n=i+1 := ⟨n-1,by omega⟩
    let j := i+1
    let e := E.conjugationStarAlgHom g
    have hh : ‖e (p j)-p j‖ < θ j := by
      have h₁ := huEq i g hg
      have h₂ := huEq (i+1) g (K.subset_succ _ hg)
      have h₃ : ε i+ε (i+1) < θ (i+1) := ((add_le_add (min_le_right _ _) (min_le_left _ _))).trans_lt
        (by linarith [hθ (i+1)])
      change ‖e (u (j+1)-u j)-(u (j+1)-u j)‖ < θ j
      rw [map_sub,show e (u (j+1))-e (u j)-(u (j+1)-u j)=
          (e (u (j+1))-u (j+1))-(e (u j)-u j) by abel]
      exact ((norm_sub_le _ _).trans_lt (add_lt_add h₂ h₁)).trans (by rw [add_comm]; exact h₃)
    have he₁ : e (p j) ≤ 1 := sub_nonneg.mp (by
      simpa only [map_sub,map_one] using starAlgHom_preserves_nonneg e (sub_nonneg.mpr (hp₁ j)))
    have hh' := hSqrt j (e (p j)) (p j) (starAlgHom_preserves_nonneg e (hp j)) he₁ (hp j) (hp₁ j) hh
    change ‖e (CFC.sqrt (p j))-CFC.sqrt (p j)‖ ≤ t j
    rw [starAlgHom_map_sqrt e (hp j)]
    exact hh'.le
  have hBound (C : Set G) (hC : IsCompact C) : ∃ b c : ℕ → ℝ, Summable b ∧ Summable c ∧
      ∀ i g, g ∈ C → f i g ≤ b i ∧ g' i g ≤ c i := by
    obtain ⟨b,hb,hfb⟩ := compactExhaustion_bounds_summable K f (fun i => bound _ (hq₁ i)) hq C hC
    obtain ⟨c,hc,hgc⟩ := compactExhaustion_bounds_summable K g'
      (fun i => bound _ ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (hv i).1).mpr (hv i).2))
      (fun i _ => hvEq i) C hC
    exact ⟨b,c,hb,hc,fun i g hg => ⟨hfb i g hg,hgc i g hg⟩⟩
  obtain ⟨m,k,hm,hk,hmk,hmC,hkC,hEq,hA',hB',hC'⟩ :=
    E.exists_equivariantTechnicalCombination u v hu₀ huJ huMon hu₁ hv huStrong hBound
  exact ⟨m,k,hm,hk,hmk,hmC,hkC,hEq,fun j => hA' (a j) (hA j),fun j => hB' (b j) (hB j),
    fun j => hC' (c j) (hC j)⟩

omit [T2Space G] in
include μ in
theorem exists_haarTechnicalPartition [SeparableSpace (M).V] {R₀ : Type*}
    [CStarAlgebra R₀] [PartialOrder R₀] [StarOrderedRing R₀]
    (ξ : IsometricAction ℂ G R₀) [ξ.PreservesStar] [ξ.StronglyContinuous] (φ : R₀ →⋆ₐ[ℂ] D)
    (hφ : ∀ g x, φ (ξ g x)=E.translate g (φ x)) (I : OAI.Pureness.ClosedStarIdeal R₀)
    (hI : ∀ g x, x ∈ I.ideal → ξ g x ∈ I.ideal) (a c : ℕ → R₀) (b : ℕ → D)
    (ha : ∀ n, a n ∈ I.ideal) (hb : ∀ x ∈ I.ideal, ∀ n, φ x*b n ∈ J)
    (hbC : ∀ n, b n ∈ E.normContinuousEndomorphisms) :
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g k) ∧
      (∀ g, E.translate g m-m ∈ J ∧ E.translate g k-k ∈ J) ∧
      (∀ j, k*φ (a j) ∈ J) ∧ (∀ j, m*b j ∈ J) ∧ (∀ j, m*φ (c j)-φ (c j)*m ∈ J) := by
  classical
  let K := CompactExhaustion.choice G
  let F (n : ℕ) := (Finset.range (n+1)).image c
  let W (n : ℕ) := (Finset.range (n+1)).image a
  have hW (n : ℕ) (x : R₀) (hx : x ∈ W n) : x ∈ I.ideal := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha j
  choose e he he₀ he₁ heEq heC heA using fun n => Bost.LocallyCompact.exists_haarEquivariantQuasicentralContraction
    ξ μ I hI (K.isCompact n) (F n) (W n) (hW n) (tolerance_pos n)
  let v (n : ℕ) := φ (e n)
  have hV (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := ⟨starAlgHom_preserves_nonneg φ (he₀ n),sub_nonneg.mp (by
    simpa only [v,map_sub,map_one] using starAlgHom_preserves_nonneg φ (sub_nonneg.mpr (he₁ n)))⟩
  have hφC (x : R₀) : φ x ∈ E.normContinuousEndomorphisms :=
    ((φ.toAlgHom.toLinearMap.mkContinuous 1 (fun y =>
      (NonUnitalStarAlgHom.norm_apply_le φ y).trans_eq (one_mul _).symm)).continuous.comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := ξ) x)).congr (fun g => hφ g x)
  have hφN (x : R₀) : ‖φ x‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le φ x
  refine E.exists_haarTechnicalSelection μ K (φ ∘ a) b (φ ∘ c) v
    (fun n => ⟨hφC (a n),hbC n,hφC (c n)⟩)
    hV ?_ (fun n j _ => hb (e n) (he n) j) ?_ ?_
  · intro n j hj
    have h : ‖φ (a j-e n*a j)‖ < t n := (hφN _).trans_lt
      (heA n _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
    rw [map_sub,map_mul] at h
    simpa only [v,Function.comp_apply,sub_mul,one_mul] using h.le
  · intro n j hj
    have h : ‖φ (c j*e n-e n*c j)‖ < t n := (hφN _).trans_lt
      (heC n _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
    rw [map_sub,map_mul,map_mul,norm_sub_rev] at h
    exact h.le
  · intro n g hg
    have h : ‖φ (ξ g (e n)-e n)‖ < t n := (hφN _).trans_lt (heEq n g hg)
    rw [map_sub,hφ] at h
    exact h.le

end Bost.Analytic.EquivariantHilbertModule
