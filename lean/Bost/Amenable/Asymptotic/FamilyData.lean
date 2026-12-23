module

public import Bost.Amenable.Asymptotic.FamilySymbol
public import Bost.Amenable.Asymptotic.ProductLift
public import Bost.Amenable.Asymptotic.QuotientTranslate

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

open OAI.Pureness

local notation "T" => Set.Ici (1 : ℝ)

variable {G J M : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J] [CStarAlgebra M]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)

structure FamilyData (m n P Q : M) (U : T → M) : Prop where
  product : ProductData αM (fun x => x ∈ range ι) m n P Q
  positive (t : T) : ∃ b, U t = star b * b
  norm_le (t : T) : ‖U t‖ ≤ 1
  commute_first : Tendsto (fun t => U t * P - P * U t) atTop (𝓝 0)
  commute_second (t : T) : U t * Q - Q * U t ∈ range ι
  square_first : Tendsto (fun t => (1 - U t) * (P * P - P)) atTop (𝓝 0)
  adjoint_first : Tendsto (fun t => (1 - U t) * (star P - P)) atTop (𝓝 0)
  square_second (t : T) : U t * (Q * Q - Q) ∈ range ι
  adjoint_second (t : T) : U t * (star Q - Q) ∈ range ι
  commutator (t : T) : U t * (P * Q - Q * P) ∈ range ι
  invariant (g : G) : Tendsto (fun t => αM g (U t) - U t) atTop (𝓝 0)
  invariant_first (g : G) : Tendsto (fun t => (1 - U t) * (αM g P - P)) atTop (𝓝 0)
  invariant_second (g : G) (t : T) : U t * (αM g Q - Q) ∈ range ι

theorem one_sub_mul_mem (K : ClosedStarIdeal M) [PartialOrder M] [StarOrderedRing M]
    (m n x : M) (hm : 0 ≤ m) (hsq : m * m + n * n = 1) (hx : n * x ∈ K.ideal) :
    (1 - m) * x ∈ K.ideal := by
  have hu : IsUnit (1 + m) := CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right hm)
  obtain ⟨u, hu⟩ := hu
  have h1 : (1 + m) * ((1 - m) * x) = n * (n * x) := by
    rw [← mul_assoc, ← mul_assoc, show (1 + m) * (1 - m) = n * n by
      rw [eq_sub_of_add_eq' hsq, add_mul, one_mul, mul_sub, mul_one]
      abel]
  have h2 : (1 - m) * x = ↑u⁻¹ * (n * (n * x)) := by
    rw [← h1, ← hu, Units.inv_mul_cancel_left]
  rw [h2]
  exact K.ideal.mul_mem_left _ _ (K.ideal.mul_mem_left _ _ hx)

variable {αM ι} {m n P Q : M} {U : T → M} (h : FamilyData αM ι m n P Q U) (hUc : Continuous U)
  (K : ClosedStarIdeal M) (hK : ∀ x, x ∈ K.ideal ↔ x ∈ range ι)

omit [αM.PreservesStar] in
include h hUc hK in
theorem FamilyData.pairFamily [PartialOrder M] [StarOrderedRing M] :
    PairFamily (K.quotientStarHom (1 - m)) (K.quotientStarHom P) (K.quotientStarHom Q)
      (fun t => K.quotientStarHom (U t)) := by
  let q := K.quotientStarHom
  have hqc : Continuous q := K.quotientStarHom_continuous
  have hq0 {x : M} (hx : x ∈ range ι) : q x = 0 := K.quotientStarHom_eq_zero.mpr ((hK x).mpr hx)
  have hm : 0 ≤ m := by
    obtain ⟨b, hb⟩ := h.product.positive_left
    rw [hb]
    exact star_mul_self_nonneg _
  have hn : 0 ≤ n := by
    obtain ⟨b, hb⟩ := h.product.positive_right
    rw [hb]
    exact star_mul_self_nonneg _
  have msa : IsSelfAdjoint m := .of_nonneg hm
  have nsa : IsSelfAdjoint n := .of_nonneg hn
  have hm1 : m ≤ 1 := by
    have h1 : ‖m * m‖ ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ msa.mul_self_nonneg).mpr ?_
      rw [← h.product.square]
      exact le_add_of_nonneg_right nsa.mul_self_nonneg
    rw [msa.norm_mul_self] at h1
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hm).mp (by nlinarith [norm_nonneg m])
  have hU (t : T) : IsSelfAdjoint (U t) := by
    obtain ⟨b, hb⟩ := h.positive t
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  have hlim {X : T → M} (hX : Tendsto X atTop (𝓝 0)) :
      Tendsto (fun t => q (X t)) atTop (𝓝 0) := by
    have h1 := (hqc.tendsto 0).comp hX
    rwa [map_zero] at h1
  have hkey (x : M) (hx : n * x ∈ range ι) : q ((1 - m) * x) = 0 :=
    K.quotientStarHom_eq_zero.mpr (one_sub_mul_mem K m n x hm h.product.square ((hK _).mpr hx))
  have hcom {x y : M} (hxy : x * y - y * x ∈ range ι) : Commute (q x) (q y) := by
    change q x * q y = q y * q x
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact hq0 hxy
  exact
    { selfAdjoint_left := ((IsSelfAdjoint.one M).sub msa).map q
      selfAdjoint_right := fun t => (hU t).map q
      norm_left := (K.quotientMap_norm_le _).trans
        ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hm1)).mpr
          (sub_le_self _ hm))
      norm_right := fun t => (K.quotientMap_norm_le _).trans (h.norm_le t)
      continuous := hqc.comp hUc
      commute_first := hcom (by
        have e : (1 - m) * P - P * (1 - m) = -(m * P - P * m) := by
          rw [sub_mul, mul_sub, one_mul, mul_one]
          abel
        rw [e]
        exact (hK _).mp (K.ideal.neg_mem ((hK _).mpr h.product.commute_left_first)))
      commute_second := hcom (by
        have e : (1 - m) * Q - Q * (1 - m) = -(m * Q - Q * m) := by
          rw [sub_mul, mul_sub, one_mul, mul_one]
          abel
        rw [e]
        exact (hK _).mp (K.ideal.neg_mem ((hK _).mpr h.product.commute_left_second)))
      square_first := by
        rw [← map_one q, ← map_mul q, ← map_sub q, ← map_sub q, ← map_mul q, sub_sub_cancel]
        exact hq0 h.product.square_first
      adjoint_first := by
        rw [← map_one q, ← map_star q, ← map_sub q, ← map_sub q, ← map_mul q, sub_sub_cancel]
        exact hq0 h.product.adjoint_first
      square_second := by
        rw [← map_mul q, ← map_sub q, ← map_mul q]
        exact hkey _ h.product.square_second
      adjoint_second := by
        rw [← map_star q, ← map_sub q, ← map_mul q]
        exact hkey _ h.product.adjoint_second
      commutator := by
        rw [← map_mul q, ← map_mul q, ← map_sub q, ← map_mul q]
        exact hkey _ h.product.commutator
      asymptotic_commute_first := by
        refine (hlim h.commute_first).congr fun t => ?_
        rw [map_sub, map_mul, map_mul]
      asymptotic_commute_second := fun t => hcom (h.commute_second t)
      asymptotic_square_first := by
        refine (hlim h.square_first).congr fun t => ?_
        rw [map_mul, map_sub, map_one, map_sub, map_mul]
      asymptotic_adjoint_first := by
        refine (hlim h.adjoint_first).congr fun t => ?_
        rw [map_mul, map_sub, map_one, map_sub, map_star]
      right_square_second := fun t => by
        rw [← map_mul q, ← map_sub q, ← map_mul q]
        exact hq0 (h.square_second t)
      right_adjoint_second := fun t => by
        rw [← map_star q, ← map_sub q, ← map_mul q]
        exact hq0 (h.adjoint_second t)
      right_commutator := fun t => by
        rw [← map_mul q, ← map_mul q, ← map_sub q, ← map_mul q]
        exact hq0 (h.commutator t) }

end Bost.Asymptotic
