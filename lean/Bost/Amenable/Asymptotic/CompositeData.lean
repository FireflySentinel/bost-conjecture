module

public import Bost.Amenable.Asymptotic.FamilyData
public import Bost.Amenable.Asymptotic.CentralUnit
public import Bost.Amenable.Asymptotic.ProjectionPair

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction

namespace Bost.Asymptotic

open OAI.Pureness

local notation "T" => Set.Ici (1 : ℝ)

variable {G A J D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra J] [CStarAlgebra D]
  {αA : IsometricAction ℂ G A} [αA.StronglyContinuous]
  {αD : IsometricAction ℂ G D} [αD.PreservesStar] {ι : J →⋆ₙₐ[ℂ] D}

theorem exists_familyData (φ : A →⋆ₙₐ[ℂ] D) (hφg : ∀ g a, αD g (φ a) = φ (αA g a))
    (K : ClosedStarIdeal D) (hK : ∀ x, x ∈ K.ideal ↔ x ∈ range ι) {m n P Q : D}
    (h : ProductData αD (fun x => x ∈ range ι) m n P Q) (u : QuasicentralUnit αA φ {P})
    (hPl : ∀ a, φ a * P ∈ range φ) (hP2 : P * P - P ∈ range φ) (hPs : star P - P ∈ range φ)
    (hPg : ∀ g, αD g P - P ∈ range φ) (hQc : ∀ a, φ a * Q - Q * φ a ∈ K.ideal)
    (hQ2 : ∀ a, φ a * (Q * Q - Q) ∈ K.ideal) (hQs : ∀ a, φ a * (star Q - Q) ∈ K.ideal)
    (hQg : ∀ g a, φ a * (αD g Q - Q) ∈ K.ideal) :
    ∃ U : contFns αD, (∀ t, U.val t = φ (u.unit t)) ∧ FamilyData αD ι m n P Q U.val := by
  have hφc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm
  have hn (t : T) : ‖φ (u.unit t)‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le φ _).trans (u.norm_le_one t)
  have hmem {x : D} (hx : x ∈ K.ideal) : x ∈ range ι := (hK x).mp hx
  have hsmall (c : D) (hc : c ∈ range φ) :
      Tendsto (fun t => (1 - φ (u.unit t)) * c) atTop (𝓝 0) := by
    obtain ⟨a, rfl⟩ := hc
    have h1 := (hφc.tendsto 0).comp (u.approximate a)
    rw [map_zero] at h1
    have h2 := h1.neg
    rw [neg_zero] at h2
    refine h2.congr fun t => ?_
    change -φ (u.unit t * a - a) = _
    rw [map_sub, map_mul, sub_mul, one_mul, neg_sub]
  let U₀ : T →ᵇ D := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => φ (u.unit t))
    (hφc.comp u.continuous_unit) 1 hn
  have hUc : U₀ ∈ contFns αD := by
    change Continuous fun g : G => translateFun αD g U₀
    refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hm : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀
    filter_upwards [hm.eventually (eventually_norm_unit_translate_sub_le αA φ u
      (half_pos hε))] with g hg
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
      fun t => ?_) (half_lt_self hε)
    change ‖αD g (φ (u.unit t)) - αD g₀ (φ (u.unit t))‖ ≤ ε / 2
    have e : αA g (u.unit t) = αA g₀ (αA (g₀⁻¹ * g) (u.unit t)) := by
      have e := DFunLike.congr_fun (map_mul αA.toMonoidHom g₀ (g₀⁻¹ * g)) (u.unit t)
      rwa [mul_inv_cancel_left] at e
    rw [hφg, hφg, ← map_sub, e, ← map_sub]
    refine (NonUnitalStarAlgHom.norm_apply_le φ _).trans ?_
    rw [αA.norm_toMonoidHom]
    exact hg t
  refine ⟨⟨U₀, hUc⟩, fun _ => rfl, ?_⟩
  change FamilyData αD ι m n P Q fun t => φ (u.unit t)
  exact
    { product := h
      positive := fun t => by
        obtain ⟨b, hb⟩ := u.positive t
        exact ⟨φ b, by rw [hb, map_mul, map_star]⟩
      norm_le := hn
      commute_first := u.central P rfl
      commute_second := fun t => hmem (hQc _)
      square_first := hsmall _ hP2
      adjoint_first := hsmall _ hPs
      square_second := fun t => hmem (hQ2 _)
      adjoint_second := fun t => hmem (hQs _)
      commutator := fun t => by
        obtain ⟨c, hc⟩ := hPl (u.unit t)
        refine hmem ?_
        have e : φ (u.unit t) * (P * Q - Q * P) =
            (φ c * Q - Q * φ c) - (φ (u.unit t) * Q - Q * φ (u.unit t)) * P := by
          rw [mul_sub, ← mul_assoc, ← hc, sub_mul, mul_assoc Q, ← hc, mul_assoc (φ (u.unit t))]
          abel
        rw [e]
        exact sub_mem (hQc c) (K.ideal.mul_mem_right _ _ (hQc _))
      invariant := fun g => by
        have h1 := Metric.tendstoUniformlyOn_iff.mp (u.invariant {g} isCompact_singleton)
        have h2 : Tendsto (fun t => αA g (u.unit t) - u.unit t) atTop (𝓝 0) := by
          refine Metric.tendsto_nhds.mpr fun ε hε => (h1 ε hε).mono fun t ht => ?_
          rw [dist_comm]
          exact ht g rfl
        have h3 := (hφc.tendsto 0).comp h2
        rw [map_zero] at h3
        refine h3.congr fun t => ?_
        change φ (αA g (u.unit t) - u.unit t) = _
        rw [map_sub, hφg]
      invariant_first := fun g => hsmall _ (hPg g)
      invariant_second := fun g t => hmem (hQg g _) }

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [αD.PreservesStar] in
theorem projectionPair_of_productData (K : ClosedStarIdeal D) {C : D → Prop}
    (hK : ∀ x, x ∈ K.ideal ↔ C x) {m n P Q : D} [TopologicalSpace G]
    (h : ProductData αD C m n P Q) [PartialOrder D] [StarOrderedRing D] :
    ProjectionPair (K.quotientStarHom (1 - m)) (K.quotientStarHom P) (K.quotientStarHom Q) := by
  let q := K.quotientStarHom
  have hq0 {x : D} (hx : C x) : q x = 0 := K.quotientStarHom_eq_zero.mpr ((hK x).mpr hx)
  have hm : 0 ≤ m := by
    obtain ⟨b, hb⟩ := h.positive_left
    rw [hb]
    exact star_mul_self_nonneg _
  have hkey (x : D) (hx : C (n * x)) : q ((1 - m) * x) = 0 :=
    K.quotientStarHom_eq_zero.mpr (one_sub_mul_mem K m n x hm h.square ((hK _).mpr hx))
  have hcom {x : D} (hx : C (m * x - x * m)) : Commute (q (1 - m)) (q x) := by
    change q (1 - m) * q x = q x * q (1 - m)
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    refine K.quotientStarHom_eq_zero.mpr ?_
    have e : (1 - m) * x - x * (1 - m) = -(m * x - x * m) := by
      rw [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [e]
    exact K.ideal.neg_mem ((hK _).mpr hx)
  exact
    { selfAdjoint := ((IsSelfAdjoint.one D).sub (.of_nonneg hm)).map q
      commute_first := hcom h.commute_left_first
      commute_second := hcom h.commute_left_second
      square_first := by
        rw [← map_one q, ← map_mul q, ← map_sub q, ← map_sub q, ← map_mul q, sub_sub_cancel]
        exact hq0 h.square_first
      adjoint_first := by
        rw [← map_one q, ← map_star q, ← map_sub q, ← map_sub q, ← map_mul q, sub_sub_cancel]
        exact hq0 h.adjoint_first
      square_second := by
        rw [← map_mul q, ← map_sub q, ← map_mul q]
        exact hkey _ h.square_second
      adjoint_second := by
        rw [← map_star q, ← map_sub q, ← map_mul q]
        exact hkey _ h.adjoint_second
      commutator := by
        rw [← map_mul q, ← map_mul q, ← map_sub q, ← map_mul q]
        exact hkey _ h.commutator }

end Bost.Asymptotic
