module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Asymptotic

open OAI.Pureness

variable {J M : Type*} [NonUnitalCStarAlgebra J] [CStarAlgebra M]

theorem exists_rangeIdeal (ι : J →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι)
    (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k) :
    ∃ K : ClosedStarIdeal M, ∀ x, x ∈ K.ideal ↔ x ∈ range ι := by
  have hιi : Isometry ι :=
    AddMonoidHomClass.isometry_of_norm ι fun k => NonUnitalStarAlgHom.norm_map ι hι k
  have hrstar {x : M} (hx : x ∈ range ι) : star x ∈ range ι := by
    obtain ⟨k, rfl⟩ := hx
    exact ⟨star k, map_star ι k⟩
  have hrright {x : M} (hx : x ∈ range ι) (m : M) : x * m ∈ range ι := by
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨k', hk'⟩ := hideal (star m) (star k)
    exact ⟨star k', by rw [map_star, hk', map_star, star_mul, star_star, star_star]⟩
  have hrleft (m : M) {x : M} (hx : x ∈ range ι) : m * x ∈ range ι := by
    obtain ⟨k, rfl⟩ := hx
    exact hideal m k
  let R : TwoSidedIdeal M := TwoSidedIdeal.mk' (range ι) ⟨0, map_zero ι⟩
    (fun {x y} hx hy => by
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩)
    (fun {x} hx => by
      obtain ⟨a, ha⟩ := hx
      exact ⟨-a, by rw [map_neg, ha]⟩)
    (fun {x y} hy => hrleft x hy) (fun {x y} hx => hrright hx y)
  have hR (x : M) : x ∈ R ↔ x ∈ range ι := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  refine ⟨⟨R, fun {x} hx => (hR _).mpr (hrstar ((hR x).mp hx)), ?_⟩, hR⟩
  have h : (R : Set M) = range ι := Set.ext hR
  rw [h]
  exact hιi.isClosedEmbedding.isClosed_range

theorem isSeparable_range_of_mod_ideal {A : Type*} [SeparableSpace J] [NonUnitalCStarAlgebra A]
    [SeparableSpace A] (ι : J →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι)
    (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k) (s : A → M)
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range ι)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range ι)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range ι) : IsSeparable (range s) := by
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  have hιn (k : J) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  obtain ⟨KM, hKM⟩ := exists_rangeIdeal ι hι hideal
  let q := KM.quotientStarHom
  have hq {x y : M} (h : x - y ∈ range ι) : q x = q y := by
    rw [← sub_eq_zero, ← map_sub, KM.quotientStarHom_eq_zero]
    exact (hKM _).mpr h
  have hq' {x y : M} (h : q x = q y) : x - y ∈ range ι := by
    rw [← sub_eq_zero, ← map_sub, KM.quotientStarHom_eq_zero] at h
    exact (hKM _).mp h
  let π : A →⋆ₙₐ[ℂ] KM.Quotient :=
    { toFun := fun a => q (s a)
      map_smul' := fun c a => (hq (hsmul c a)).trans (map_smul q c _)
      map_zero' := by
        have h := hsmul 0 0
        rw [zero_smul, zero_smul] at h
        exact (hq h).trans (map_zero q)
      map_add' := fun a b => (hq (hadd a b)).trans (map_add q _ _)
      map_mul' := fun a b => (hq (hmul a b)).trans (map_mul q _ _)
      map_star' := fun a => (hq (hstar a)).trans (map_star q _) }
  have : Nonempty J := ⟨0⟩
  have : Nonempty A := ⟨0⟩
  have hc : (range fun p : ℕ × ℕ => s (denseSeq A p.1) + ι (denseSeq J p.2)).Countable :=
    countable_range _
  refine hc.isSeparable.closure.mono ?_
  rintro _ ⟨x, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := (denseRange_denseSeq A).exists_dist_lt x (show 0 < ε / 4 by positivity)
  have hqn : ‖q (s x - s (denseSeq A k))‖ ≤ ‖x - denseSeq A k‖ := by
    rw [map_sub]
    change ‖π x - π (denseSeq A k)‖ ≤ _
    rw [← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le π _
  obtain ⟨y, hy, hyn⟩ :=
    KM.quotient_norm_lt_rep (q (s x - s (denseSeq A k))) (show 0 < ε / 4 by positivity)
  have hy' : q (s x - s (denseSeq A k)) = q y := hy.symm
  obtain ⟨z, hz⟩ := hq' hy'
  obtain ⟨l, hl⟩ := (denseRange_denseSeq J).exists_dist_lt z (show 0 < ε / 4 by positivity)
  refine ⟨_, ⟨(k, l), rfl⟩, ?_⟩
  have hsx : s x = s (denseSeq A k) + y + ι z := by
    rw [hz]
    abel
  rw [dist_eq_norm, hsx]
  have h : s (denseSeq A k) + y + ι z - (s (denseSeq A k) + ι (denseSeq J l)) =
      y + (ι z - ι (denseSeq J l)) := by abel
  rw [h]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have h1 : ‖ι z - ι (denseSeq J l)‖ < ε / 4 := by
    rw [← map_sub, hιn, ← dist_eq_norm]
    exact hl
  rw [dist_eq_norm] at hk
  change ‖y‖ < ‖q (s x - s (denseSeq A k))‖ + ε / 4 at hyn
  linarith

end Bost.Asymptotic
