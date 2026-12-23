module

public import Bost.Amenable.Asymptotic.RangeIdeal
public import Bost.Amenable.Asymptotic.QuotientRange
public import Bost.Amenable.Asymptotic.ContinuousElements

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

open OAI.Pureness

variable {G M : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra M]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar] (K : ClosedStarIdeal M)

omit [TopologicalSpace G] in
theorem exists_quotientTranslate (g : G) (hK : ∀ x ∈ K.ideal, αM g x ∈ K.ideal) :
    ∃ τ : K.Quotient →⋆ₐ[ℂ] K.Quotient, Continuous τ ∧
      ∀ m, τ (K.quotientStarHom m) = K.quotientStarHom (αM g m) := by
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  let q := K.quotientStarHom
  have hqs : Function.Surjective q := K.quotientMap_surjective
  let r := Function.surjInv hqs
  have hr (z) : q (r z) = z := Function.surjInv_eq hqs z
  have hwd (m m' : M) (h : q m = q m') : q (αM g m) = q (αM g m') := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, K.quotientStarHom_eq_zero]
    refine hK _ ?_
    rw [← K.quotientStarHom_eq_zero, map_sub]
    exact sub_eq_zero.mpr h
  have hτq (m : M) : q (αM g (r (q m))) = q (αM g m) := hwd _ _ (hr _)
  let τ : K.Quotient →⋆ₐ[ℂ] K.Quotient :=
    { toFun := fun z => q (αM g (r z))
      map_one' := by
        rw [← map_one q, hτq, map_one (αM g)]
      map_mul' := fun a b => by
        obtain ⟨x, rfl⟩ := hqs a
        obtain ⟨y, rfl⟩ := hqs b
        rw [← map_mul q, hτq, hτq, hτq, map_mul (αM g), map_mul q]
      map_zero' := by
        rw [← map_zero q, hτq, map_zero (αM g)]
      map_add' := fun a b => by
        obtain ⟨x, rfl⟩ := hqs a
        obtain ⟨y, rfl⟩ := hqs b
        rw [← map_add q, hτq, hτq, hτq, map_add (αM g), map_add q]
      commutes' := fun c => by
        have h : algebraMap ℂ K.Quotient c = q (algebraMap ℂ M c) := (AlgHomClass.commutes q c).symm
        rw [h, hτq, Algebra.algebraMap_eq_smul_one, αM.smul_toMonoidHom, map_one]
      map_star' := fun a => by
        obtain ⟨x, rfl⟩ := hqs a
        rw [← map_star q, hτq, hτq, IsometricAction.PreservesStar.map_star (α := αM), map_star q] }
  exact ⟨τ, AddMonoidHomClass.continuous_of_bound τ 1 fun z =>
    (NonUnitalStarAlgHom.norm_apply_le τ z).trans_eq (one_mul _).symm, hτq⟩

theorem isClosed_quotientImage_contElems :
    IsClosed (((contElems αM).map K.quotientStarHom : StarSubalgebra ℂ K.Quotient) :
      Set K.Quotient) := by
  let : PartialOrder M := CStarAlgebra.spectralOrder _
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder (contElems αM) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (contElems αM) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨I, hI⟩ : ∃ I : ClosedStarIdeal (contElems αM), ∀ x, x ∈ I.ideal ↔ x.val ∈ K.ideal := by
    have hE (x : contElems αM) : x ∈ K.ideal.comap (contElems αM).subtype ↔ x.val ∈ K.ideal :=
      TwoSidedIdeal.mem_comap _
    refine ⟨⟨K.ideal.comap (contElems αM).subtype, fun {x} hx => (hE _).mpr
      (K.star_mem ((hE x).mp hx)), ?_⟩, hE⟩
    have h : (K.ideal.comap (contElems αM).subtype : Set (contElems αM)) =
        (fun x : contElems αM => x.val) ⁻¹' (K.ideal : Set M) := Set.ext hE
    rw [h]
    exact K.isClosed.preimage continuous_subtype_val
  refine isClosed_of_closure_subset fun y hy => ?_
  have hS : IsClosed (I.quotientStarHom '' (univ : Set (contElems αM))) := by
    rw [image_univ, (show Function.Surjective I.quotientStarHom from
      I.quotientMap_surjective).range_eq]
    exact isClosed_univ
  obtain ⟨z, -, hz⟩ := exists_mem_of_quotient_approximation I K (contElems αM).subtype
    (fun x => (hI x).symm) univ hS y fun ε hε => by
      obtain ⟨_, ⟨m, hm, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hy ε hε
      exact ⟨⟨m, hm⟩, mem_univ _, by rwa [dist_eq_norm] at h⟩
  exact ⟨z.val, z.property, hz⟩

theorem mem_contElems_of_tendsto [ContinuousMul G] [ContinuousInv G] (x : M)
    (h : Tendsto (fun g : G => αM g x - x) (𝓝 1) (𝓝 0)) : x ∈ contElems αM := by
  change Continuous fun g : G => αM g x
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hm : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀
  have h' := (h.comp hm).norm
  rw [norm_zero] at h'
  refine h'.congr fun g => ?_
  have e : αM g x = αM g₀ (αM (g₀⁻¹ * g) x) := by
    have e := DFunLike.congr_fun (map_mul αM.toMonoidHom g₀ (g₀⁻¹ * g)) x
    rwa [mul_inv_cancel_left] at e
  change ‖αM (g₀⁻¹ * g) x - x‖ = ‖αM g x - αM g₀ x‖
  rw [e, ← map_sub, αM.norm_toMonoidHom]

end Bost.Asymptotic
