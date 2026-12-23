module

public import Bost.LieQuotient.SymmetricChart

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.LieQuotient

section Quotient

variable {H Q : Type*} [Group H] [Group Q] (f : H →* Q) (K : Subgroup Q)

def quotientComapMap (x : H ⧸ K.comap f) : Q ⧸ K :=
  Quotient.liftOn' x (fun h : H => QuotientGroup.mk (f h)) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    apply QuotientGroup.eq.mpr
    rw [← map_inv,← map_mul]
    exact hab

theorem quotientComapMap_mk (h : H) :
    quotientComapMap f K (QuotientGroup.mk h) = QuotientGroup.mk (f h) := rfl

theorem quotientComapMap_bijective (hf : Function.Surjective f) :
    Function.Bijective (quotientComapMap f K) := by
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    apply QuotientGroup.eq.mpr
    have h := QuotientGroup.eq.mp hxy
    change f (a⁻¹ * b) ∈ K
    rw [map_mul,map_inv]
    exact h
  · intro x
    obtain ⟨q,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h,rfl⟩ := hf q
    exact ⟨QuotientGroup.mk h,rfl⟩

theorem quotientComapMap_smul (h : H) (x : H ⧸ K.comap f) :
    quotientComapMap f K (h • x) = f h • quotientComapMap f K x := by
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk (f (h*k)) : Q ⧸ K) = QuotientGroup.mk (f h*f k)
  rw [map_mul]

variable [TopologicalSpace H] [TopologicalSpace Q] [IsTopologicalGroup H] [IsTopologicalGroup Q]

def quotientComapHomeomorph (hc : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f) :
    (H ⧸ K.comap f) ≃ₜ Q ⧸ K :=
  (Equiv.ofBijective _ (quotientComapMap_bijective f K hs)).toHomeomorphOfContinuousOpen
    ((QuotientGroup.isQuotientMap_mk (K.comap f)).continuous_iff.mpr (QuotientGroup.continuous_mk.comp hc))
    (IsOpenMap.of_comp (f := QuotientGroup.mk) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
      ((QuotientGroup.isOpenMap_coe (N := K)).comp ho))

omit [IsTopologicalGroup H] in
@[simp] theorem quotientComapHomeomorph_apply (hc : Continuous f) (ho : IsOpenMap f)
    (hs : Function.Surjective f) (x : H ⧸ K.comap f) :
    quotientComapHomeomorph f K hc ho hs x = quotientComapMap f K x := rfl

end Quotient

namespace SymmetricModel

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] (M : SymmetricModel H)

def homogeneousChart : (H ⧸ M.Ktilde) ≃ₜ M.rangeSymGroup.V :=
  (quotientComapHomeomorph M.toChartGroup M.chartK M.continuous_toChartGroup
    M.isOpenMap_rangeRestrict M.surjective_toChartGroup).trans M.chartHomeomorph.symm

theorem homogeneousChart_smul (h : H) (x : H ⧸ M.Ktilde) :
    M.homogeneousChart (h • x) = M.toChartGroup h • M.homogeneousChart x := by
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective x
  change M.chartHomeomorph.symm (QuotientGroup.mk (M.toChartGroup (h*k))) =
    M.toChartGroup h • M.chartHomeomorph.symm (QuotientGroup.mk (M.toChartGroup k))
  rw [map_mul]
  exact M.chartHomeomorph_symm_smul (M.toChartGroup h) (QuotientGroup.mk (M.toChartGroup k))

theorem homogeneousChart_base :
    M.homogeneousChart (QuotientGroup.mk (1 : H)) = 0 := by
  change M.chartHomeomorph.symm (QuotientGroup.mk (M.toChartGroup 1)) = 0
  rw [map_one,← M.chartHomeomorph_zero,M.chartHomeomorph.symm_apply_apply]

end SymmetricModel

end Bost.LieQuotient
