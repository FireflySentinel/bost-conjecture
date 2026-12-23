module

public import Bost.CoefficientAssembly.GroupoidGluingAlong
public import Bost.CoefficientAssembly.TransportIsoFamily
public import Bost.Proper.Homotopy
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval
open Matrix Function Set
open Bost.CrossedProduct

namespace Bost.CoefficientAssembly

variable {G : Type*} [Group G]
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]

private theorem extendPosition (b : Proper.Simplex G) {S U : Set Z}
    (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (x : Z → Proper.Simplex G) (hx : ContinuousOn x U) :
    ∃ y : C(Z, Proper.Simplex G), EqOn y x S := by
  obtain ⟨cutoff, heq, _, hs, hr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hS.isCompact hU hSU
  let time : C(Z, I) :=
    ⟨fun z => ⟨1 - cutoff z, sub_nonneg.mpr (hr z).2, sub_le_self 1 (hr z).1⟩,
      (continuous_const.sub cutoff.continuous).subtype_mk _⟩
  let y : Z → Proper.Simplex G := fun z => Proper.straight (time z) b (x z)
  have h₀ (z : Z) (h : cutoff z = 0) : y z = b := by
    have ht : time z = 1 := Subtype.ext (by change 1 - cutoff z = 1; rw [h, sub_zero])
    apply Proper.val_injective
    change (Proper.straight (time z) b (x z)).val = b.val
    rw [ht]
    exact EFin.mix_one _ _
  refine ⟨⟨y, continuous_iff_continuousAt.mpr fun z => ?_⟩, fun z hz => ?_⟩
  · by_cases hz : z ∈ U
    · exact (Proper.cont_straight b).continuousAt.comp
        (time.continuous.continuousAt.prodMk ((hx z hz).continuousAt (hU.mem_nhds hz)))
    · have hn : z ∉ tsupport cutoff := fun h => hz (hs h)
      refine (continuousAt_const (y := b)).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with w hw
      exact (h₀ w (not_ne_iff.mp (fun h => hw (subset_tsupport _ h)))).symm
  · have ht : time z = 0 := Subtype.ext (by change 1 - cutoff z = 0; rw [heq hz]; simp)
    apply Proper.val_injective
    change (Proper.straight (time z) b (x z)).val = (x z).val
    rw [ht]
    exact EFin.mix_zero _ _

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {J : Type} [Fintype J] {κ : J → Type} [∀ i, Fintype (κ i)]

structure ProjectionCharts (α : IsometricAction 𝕜 G A) (Z : Type*) [TopologicalSpace Z]
    (κ : J → Type) [∀ i, Fintype (κ i)] where
  chart : J → Set Z
  isOpen_chart : ∀ i, IsOpen (chart i)
  cover : (⋃ i, chart i) = univ
  position : ∀ i, Z → κ i → Proper.Simplex G
  continuous_position : ∀ i, ContinuousOn (position i) (chart i)
  arrow : ∀ i j, Z → Matrix (κ i) (κ j) (CrossedProduct α)
  continuous_arrow : ∀ i j, ContinuousOn (arrow i j) (chart i ∩ chart j)
  compose : ∀ i j k z, z ∈ chart i → z ∈ chart j → z ∈ chart k →
    arrow i j z * arrow j k z = arrow i k z
  match_positions : ∀ i j z, z ∈ chart i → z ∈ chart j →
    MatchesPositions (position i z) (position j z) (arrow i j z)

namespace ProjectionCharts

variable (P : ProjectionCharts α Z κ) (b : Proper.Simplex G)

theorem hasPartition :
    ∃ f : PartitionOfUnity J Z univ, f.IsSubordinate P.chart :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ P.chart P.isOpen_chart P.cover.ge

def partition : PartitionOfUnity J Z univ := P.hasPartition.choose

theorem partition_subordinate : P.partition.IsSubordinate P.chart := P.hasPartition.choose_spec

def weight (i : J) (z : Z) : 𝕜 := (Real.sqrt (P.partition i z) : ℝ)

theorem continuous_weight (i : J) : Continuous (P.weight i) :=
  RCLike.continuous_ofReal.comp (Real.continuous_sqrt.comp (P.partition i).continuous)

theorem tsupport_weight (i : J) : tsupport (P.weight i) ⊆ P.chart i := by
  refine (closure_mono fun z hz => ?_).trans (P.partition_subordinate i)
  intro h
  exact hz (by simp [weight, h])

theorem weight_chart (i : J) {z : Z} (h : P.weight i z ≠ 0) : z ∈ P.chart i :=
  P.tsupport_weight i (subset_tsupport _ h)

theorem sum_weight_sq (z : Z) : ∑ i, P.weight i z ^ 2 = 1 := by
  simp only [weight, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum, Real.sq_sqrt (P.partition.nonneg _ _)]
  norm_cast
  exact P.partition.sum_finsupport' (mem_univ z) (Finset.subset_univ _)

def data (z : Z) : ProjectionGluing (𝕜 := 𝕜) κ (CrossedProduct α) where
  weight i := P.weight i z
  sum_weight_sq := P.sum_weight_sq z
  arrow i j := P.arrow i j z
  compose {i j k} hi hj hk := P.compose i j k z
    (P.weight_chart i hi) (P.weight_chart j hj) (P.weight_chart k hk)

theorem hasPosition (b : Proper.Simplex G) (i : J) (a : κ i) :
    ∃ y : C(Z, Proper.Simplex G),
      EqOn y (fun z => P.position i z a) (tsupport (P.weight i)) :=
  extendPosition b (isClosed_tsupport _) (P.isOpen_chart i) (P.tsupport_weight i) _
    ((continuous_apply a).comp_continuousOn (P.continuous_position i))

def positions (z : Z) (i : Σ i, κ i) : Proper.Simplex G :=
  (P.hasPosition b i.1 i.2).choose z

theorem continuous_positions : Continuous (P.positions b) :=
  continuous_pi fun ⟨i, a⟩ => (P.hasPosition b i a).choose.continuous

theorem positions_eq (z : Z) (i : J) (a : κ i) (h : P.weight i z ≠ 0) :
    P.positions b z ⟨i,a⟩ = P.position i z a :=
  (P.hasPosition b i a).choose_spec (subset_tsupport _ h)

variable [DecidableEq (Σ i, κ i)]

def glued : C(Z, CrossedPositioned α (Proper.Simplex G) (Σ i, κ i)) :=
  ⟨fun z => ⟨(P.positions b z, ⟨(P.data z).glued, (P.data z).glued_idempotent⟩),
    (mem_crossedEndomorphisms _ _).2 ((P.data z).glued_matches
      (fun i a => P.positions b z ⟨i,a⟩) fun i j hi hj a c g he => by
        rw [P.positions_eq b z i a hi, P.positions_eq b z j c hj]
        exact P.match_positions i j z (P.weight_chart i hi) (P.weight_chart j hj) a c g he)⟩,
    (P.continuous_positions b |>.prodMk
      ((ProjectionGluing.continuous_glued_of_overlaps P.chart P.isOpen_chart P.continuous_weight
        P.tsupport_weight P.continuous_arrow).subtype_mk _)).subtype_mk _⟩

variable {Y : Type*} {L : Type} [TopologicalSpace Y] [Fintype L] [DecidableEq L]
  (e : C(Y, Z)) (p : C(Y, CrossedPositioned α (Proper.Simplex G) L))

structure Comparison where
  toChart : ∀ i, Y → Matrix (κ i) L (CrossedProduct α)
  fromChart : ∀ i, Y → Matrix L (κ i) (CrossedProduct α)
  continuous_toChart : ∀ i, ContinuousOn (toChart i) (e ⁻¹' P.chart i)
  continuous_fromChart : ∀ i, ContinuousOn (fromChart i) (e ⁻¹' P.chart i)
  to_positions : ∀ i z, e z ∈ P.chart i → MatchesPositions (P.position i (e z)) (p z).val.1 (toChart i z)
  from_positions : ∀ i z, e z ∈ P.chart i → MatchesPositions (p z).val.1 (P.position i (e z)) (fromChart i z)
  to_corner : ∀ i z, e z ∈ P.chart i → toChart i z * (p z).val.2.val = toChart i z
  from_corner : ∀ i z, e z ∈ P.chart i → (p z).val.2.val * fromChart i z = fromChart i z
  to_from : ∀ i j z, e z ∈ P.chart i → e z ∈ P.chart j → toChart i z * fromChart j z = P.arrow i j (e z)
  from_to : ∀ i z, e z ∈ P.chart i → fromChart i z * toChart i z = (p z).val.2.val

def Comparison.isoGlued (u : P.Comparison e p) : TransportIsoFamily p ((P.glued b).comp e) where
  hom := ⟨fun z => (P.data (e z)).columnAlong (fun i => u.toChart i z),
    ProjectionGluing.continuous_columnAlong (fun i => e ⁻¹' P.chart i)
      (fun i => (P.isOpen_chart i).preimage e.continuous)
      (fun i => (P.continuous_weight i).comp e.continuous)
      (fun i => (tsupport_comp_subset_preimage (P.weight i) e.continuous).trans
        (preimage_mono (P.tsupport_weight i))) u.continuous_toChart⟩
  inv := ⟨fun z => (P.data (e z)).rowAlong (fun i => u.fromChart i z),
    ProjectionGluing.continuous_rowAlong (fun i => e ⁻¹' P.chart i)
      (fun i => (P.isOpen_chart i).preimage e.continuous)
      (fun i => (P.continuous_weight i).comp e.continuous)
      (fun i => (tsupport_comp_subset_preimage (P.weight i) e.continuous).trans
        (preimage_mono (P.tsupport_weight i))) u.continuous_fromChart⟩
  hom_positions z := by
    refine (P.data (e z)).columnAlong_matches (fun i => u.toChart i z)
      (fun i a => P.positions b (e z) ⟨i,a⟩) (p z).val.1 ?_
    intro i hi a c g he
    rw [P.positions_eq b (e z) i a hi]
    exact u.to_positions i z (P.weight_chart i hi) a c g he
  inv_positions z := by
    refine (P.data (e z)).rowAlong_matches (fun i => u.fromChart i z)
      (fun i a => P.positions b (e z) ⟨i,a⟩) (p z).val.1 ?_
    intro i hi a c g he
    rw [P.positions_eq b (e z) i c hi]
    exact u.from_positions i z (P.weight_chart i hi) a c g he
  hom_corner z := by
    let c := (P.data (e z)).columnAlong (fun i => u.toChart i z)
    let r := (P.data (e z)).rowAlong (fun i => u.fromChart i z)
    let q := (p z).val.2.val
    have h₁ : c * r = (P.data (e z)).glued :=
      (P.data (e z)).columnAlong_rowAlong _ _ (fun i j hi hj =>
        u.to_from i j z (P.weight_chart i hi) (P.weight_chart j hj))
    have h₂ : r * c = q :=
      (P.data (e z)).rowAlong_columnAlong _ _ _ (fun i hi => u.from_to i z (P.weight_chart i hi))
    have h₃ : c * q = c :=
      (P.data (e z)).columnAlong_local _ _ (fun i hi => u.to_corner i z (P.weight_chart i hi))
    change (P.data (e z)).glued * c * q = c
    rw [← h₁, Matrix.mul_assoc c r c, h₂, h₃, h₃]
  inv_corner z := by
    let c := (P.data (e z)).columnAlong (fun i => u.toChart i z)
    let r := (P.data (e z)).rowAlong (fun i => u.fromChart i z)
    let q := (p z).val.2.val
    have h₁ : c * r = (P.data (e z)).glued :=
      (P.data (e z)).columnAlong_rowAlong _ _ (fun i j hi hj =>
        u.to_from i j z (P.weight_chart i hi) (P.weight_chart j hj))
    have h₂ : r * c = q :=
      (P.data (e z)).rowAlong_columnAlong _ _ _ (fun i hi => u.from_to i z (P.weight_chart i hi))
    have h₃ : q * r = r :=
      (P.data (e z)).local_rowAlong _ _ (fun i hi => u.from_corner i z (P.weight_chart i hi))
    change q * r * (P.data (e z)).glued = r
    rw [h₃, ← h₁, ← Matrix.mul_assoc r c r, h₂, h₃]
  hom_inv z := (P.data (e z)).columnAlong_rowAlong _ _ (fun i j hi hj =>
    u.to_from i j z (P.weight_chart i hi) (P.weight_chart j hj))
  inv_hom z := (P.data (e z)).rowAlong_columnAlong _ _ _ (fun i hi => u.from_to i z (P.weight_chart i hi))

end ProjectionCharts
end Bost.CoefficientAssembly
