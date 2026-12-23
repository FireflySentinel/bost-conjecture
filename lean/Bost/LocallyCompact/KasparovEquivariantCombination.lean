module

public import Bost.LocallyCompact.KasparovEquivariantSeries
public import Bost.Analytic.KasparovTechnicalCombination

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap
open scoped Topology CStarAlgebra

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β) [E.StronglyContinuous]

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "J" => E.hilbert.compactIdeal

local instance seriesOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance seriesStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B] [E.StronglyContinuous] in
private theorem translate_mul (g : G) (a b : D) : E.translate g (a*b)=E.translate g a*E.translate g b :=
  Subtype.ext (E.translateMap_mul g a.val b.val)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B] [E.StronglyContinuous] in
private theorem translate_sub (g : G) (a b : D) : E.translate g (a-b)=E.translate g a-E.translate g b :=
  Subtype.ext (map_sub (E.translateMap g) a.val b.val)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B] [E.StronglyContinuous] in
private theorem translate_one (g : G) : E.translate g 1=(1 : D) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact fun x => E.act_inv g x

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B] [E.StronglyContinuous] in
private theorem norm_translate (g : G) (a : D) : ‖E.translate g a‖=‖a‖ :=
  E.norm_translateMap_apply g a.val

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B] [E.StronglyContinuous] in
theorem norm_translate_sandwich_sub_le (g : G) (q a : D) (hq : ‖q‖ ≤ 1) (ha : ‖a‖ ≤ 1) :
    ‖E.translate g (q*a*q)-q*a*q‖ ≤
      ‖E.translate g q-q‖+‖E.translate g a-a‖+‖E.translate g q-q‖ := by
  let r := E.translate g q
  let b := E.translate g a
  have hr : ‖r‖ ≤ 1 := (E.norm_translate g q).trans_le hq
  have hb : ‖b‖ ≤ 1 := (E.norm_translate g a).trans_le ha
  have hEq : r*b*r-q*a*q = (r-q)*b*r+q*(b-a)*r+q*a*(r-q) := by noncomm_ring
  have hLeft (x y : D) (hx : ‖x‖ ≤ 1) : ‖x*y‖ ≤ ‖y‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _))
  have hRight (x y : D) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ ‖x‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_one _))
  rw [E.translate_mul,E.translate_mul]
  change ‖r*b*r-q*a*q‖ ≤ _
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((hRight _ r hr).trans (hRight _ b hb)) ((hRight _ r hr).trans (hLeft q _ hq))))
    (hLeft _ _ (hRight q a ha |>.trans hq)))

omit [IsTopologicalGroup G] [PartialOrder B] [StarOrderedRing B] in
private theorem strongSum_sandwich_translate (q v : ℕ → D) (m : D)
    (hq : ∀ i, q i ∈ J) (hqNorm : ∀ i, ‖q i‖ ≤ 1) (hvNorm : ∀ i, ‖v i‖ ≤ 1)
    (hSum : ∀ x, Tendsto (fun n => (∑ i ∈ Finset.range n, q i * v i * q i).val x)
      atTop (𝓝 (m.val x)))
    (hBound : ∀ K : Set G, IsCompact K → ∃ b c : ℕ → ℝ, Summable b ∧ Summable c ∧
      ∀ i g, g ∈ K → ‖E.translate g (q i) - q i‖ ≤ b i ∧ ‖E.translate g (v i) - v i‖ ≤ c i) :
    Continuous (fun g : G => E.translate g m) ∧ ∀ g, E.translate g m - m ∈ J := by
  let r (i : ℕ) := q i * v i * q i
  have hR (i : ℕ) : (r i).val ∈ (M).compactOperators :=
    ((M).mem_compactIdeal _).mp ((J).mul_mem_right _ _ ((J).mul_mem_right _ _ (hq i)))
  have hRBound (K : Set G) (hK : IsCompact K) :
      ∃ d : ℕ → ℝ, Summable d ∧ ∀ i g, g ∈ K → ‖E.translate g (r i) - r i‖ ≤ d i := by
    obtain ⟨b,c,hb,hc,h⟩ := hBound K hK
    refine ⟨fun i => b i + c i + b i, (hb.add hc).add hb, fun i g hg => ?_⟩
    have hi := h i g hg
    exact (E.norm_translate_sandwich_sub_le g (q i) (v i) (hqNorm i) (hvNorm i)).trans
      (add_le_add (add_le_add hi.1 hi.2) hi.1)
  obtain ⟨hCont,hEq⟩ := E.strongSum_compact_translate r m hR hSum hRBound
  exact ⟨hCont, fun g => ((M).mem_compactIdeal _).mpr (hEq g)⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [PartialOrder B] [StarOrderedRing B]
    [E.StronglyContinuous] in
private theorem translate_complement (m k : D) (hmk : m + k = 1)
    (hmCont : Continuous (fun g : G => E.translate g m))
    (hmEq : ∀ g, E.translate g m - m ∈ J) :
    Continuous (fun g : G => E.translate g k) ∧ ∀ g, E.translate g k - k ∈ J := by
  have hke : k = 1 - m := calc
    _ = (m + k) - m := by abel
    _ = _ := congrArg (· - m) hmk
  refine ⟨?_, fun g => ?_⟩
  · refine ((continuous_const (y := (1 : D))).sub hmCont).congr (fun g => ?_)
    change 1 - E.translate g m = E.translate g k
    rw [hke, E.translate_sub, E.translate_one]
  · have hEq : E.translate g k - k = -(E.translate g m - m) := by
      rw [hke, E.translate_sub, E.translate_one]
      abel
    rw [hEq]
    exact (J).neg_mem (hmEq g)

private theorem norm_of_nonneg_le_one {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {a : R} (ha : 0 ≤ a) (ha₁ : a ≤ 1) : ‖a‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg a ha).mpr ha₁

private theorem norm_sqrt_increment_le_one {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖CFC.sqrt (b - a)‖ ≤ 1 := by
  have h₀ : 0 ≤ b - a := sub_nonneg.mpr hab
  have h₁ : b - a ≤ 1 := (sub_le_self _ ha).trans hb
  rw [CFC.norm_sqrt _ h₀]
  exact Real.sqrt_le_one.mpr (norm_of_nonneg_le_one h₀ h₁)

omit [IsTopologicalGroup G] [PartialOrder B] [StarOrderedRing B] in
private theorem sqrtCombinationOrbits (u v : ℕ → D) (m k : D) (hzero : u 0 = 0)
    (huJ : ∀ n, u n ∈ J) (hMono : Monotone u) (hu₁ : ∀ n, u n ≤ 1)
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (hmk : m + k = 1) :
    let q (i : ℕ) := CFC.sqrt (u (i+1) - u i)
    (∀ x, Tendsto (fun n => (∑ i ∈ Finset.range n, q i * v i * q i).val x)
      atTop (𝓝 (m.val x))) →
    (∀ K : Set G, IsCompact K → ∃ b c : ℕ → ℝ, Summable b ∧ Summable c ∧
      ∀ i g, g ∈ K → ‖E.translate g (q i) - q i‖ ≤ b i ∧ ‖E.translate g (v i) - v i‖ ≤ c i) →
    Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g k) ∧
      ∀ g, E.translate g m - m ∈ J ∧ E.translate g k - k ∈ J := by
  intro q hmStrong hBound
  have hQ (i : ℕ) : q i ∈ J :=
    (M).sqrt_mem_compactIdeal ((J).sub_mem (huJ (i+1)) (huJ i)) (sub_nonneg.mpr (hMono (Nat.le_succ i)))
  have hu₀ (i : ℕ) : 0 ≤ u i := hzero ▸ hMono (Nat.zero_le i)
  have hqNorm (i : ℕ) : ‖q i‖ ≤ 1 :=
    norm_sqrt_increment_le_one (R := D) (hu₀ i) (hMono (Nat.le_succ i)) (hu₁ (i+1))
  have hvNorm (i : ℕ) : ‖v i‖ ≤ 1 := norm_of_nonneg_le_one (R := D) (hv i).1 (hv i).2
  obtain ⟨hmCont,hmEq⟩ := E.strongSum_sandwich_translate q v m hQ hqNorm hvNorm hmStrong hBound
  obtain ⟨hkCont,hkEq⟩ := E.translate_complement m k hmk hmCont hmEq
  exact ⟨hmCont,hkCont,fun g => ⟨hmEq g,hkEq g⟩⟩

omit [IsTopologicalGroup G] in
theorem exists_equivariantTechnicalCombination (u v : ℕ → D) (hzero : u 0=0)
    (huJ : ∀ n, u n ∈ J) (hMono : Monotone u) (hu₁ : ∀ n, u n ≤ 1)
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (hu : ∀ x, Tendsto (fun n => (u n).val x) atTop (𝓝 x)) :
    let q (i : ℕ) := CFC.sqrt (u (i+1)-u i)
    let r (i : ℕ) := q i*v i*q i
    let s (i : ℕ) := q i*(1-v i)*q i
    (∀ K : Set G, IsCompact K → ∃ b c : ℕ → ℝ, Summable b ∧ Summable c ∧
      ∀ i g, g ∈ K → ‖E.translate g (q i)-q i‖ ≤ b i ∧ ‖E.translate g (v i)-v i‖ ≤ c i) →
    ∃ m k : D, 0 ≤ m ∧ 0 ≤ k ∧ m+k=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g k) ∧
      (∀ g, E.translate g m-m ∈ J ∧ E.translate g k-k ∈ J) ∧
      (∀ a : D, Summable (fun i => ‖s i*a‖) → k*a ∈ J) ∧
      (∀ b : D, Summable (fun i => ‖r i*b‖) → m*b ∈ J) ∧
      (∀ c : D, Summable (fun i => ‖r i*c-c*r i‖) → m*c-c*m ∈ J) := by
  intro _q _r _s hBound
  obtain ⟨m,k,hm,hk,hmk,ha,hb,hc,hmStrong,_⟩ :=
    (M).exists_technicalCombination_with_strongSums u v hzero huJ hMono hu₁ hv hu
  obtain ⟨hmCont,hkCont,hEq⟩ := E.sqrtCombinationOrbits u v m k hzero huJ hMono hu₁ hv hmk hmStrong hBound
  apply Exists.intro m
  apply Exists.intro k
  exact And.intro hm (And.intro hk (And.intro hmk (And.intro hmCont (And.intro hkCont
    (And.intro hEq (And.intro ha (And.intro hb hc)))))))

end Bost.Analytic.EquivariantHilbertModule
