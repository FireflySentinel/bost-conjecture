module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Quotient

@[expose] public section

namespace Bost.LieQuotient

open LieAlgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

def radicalQuotientMap : L →ₗ⁅R⁆ L ⧸ radical R L :=
  { (LieSubmodule.Quotient.mk' (radical R L) : L →ₗ[R] L ⧸ radical R L) with
    map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket (radical R L) x y }

theorem radicalQuotientMap_surjective : Function.Surjective (radicalQuotientMap R L) :=
  LieSubmodule.Quotient.surjective_mk' _

theorem radicalQuotientMap_eq_zero {x : L} : radicalQuotientMap R L x = 0 ↔ x ∈ radical R L :=
  LieSubmodule.Quotient.mk_eq_zero (radical R L)

variable [IsNoetherian R L]

instance hasTrivialRadical_quotient : HasTrivialRadical R (L ⧸ radical R L) := by
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro A hA
  set f := radicalQuotientMap R L
  set A' := LieIdeal.comap f A
  have h1 : derivedSeriesOfIdeal R L 1 A' ≤ radical R L := by
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
    refine (LieIdeal.comap_bracket_le f).trans ?_
    have hAA : ⁅A, A⁆ = ⊥ := by
      have := (LieAlgebra.abelian_iff_derived_one_eq_bot A).mp hA
      rwa [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero] at this
    rw [hAA]
    intro x hx
    rw [LieIdeal.mem_comap, LieSubmodule.mem_bot] at hx
    exact (radicalQuotientMap_eq_zero R L).mp hx
  obtain ⟨m, hm⟩ := (isSolvable_iff R (radical R L)).mp inferInstance
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hm
  have h2 : derivedSeriesOfIdeal R L (m + 1) A' = ⊥ := by
    rw [LieAlgebra.derivedSeriesOfIdeal_add]
    exact le_bot_iff.mp ((LieAlgebra.derivedSeriesOfIdeal_mono h1 m).trans hm.le)
  have hsol : IsSolvable A' := by
    rw [isSolvable_iff R A']
    exact ⟨m + 1, (LieIdeal.derivedSeries_eq_bot_iff A' (m + 1)).mpr h2⟩
  have h3 : A' ≤ radical R L := (LieIdeal.solvable_iff_le_radical R L A').mp hsol
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := radicalQuotientMap_surjective R L y
  have hx : x ∈ A' := LieIdeal.mem_comap.mpr hy
  exact (LieSubmodule.mem_bot _).mpr ((radicalQuotientMap_eq_zero R L).mpr (h3 hx))

theorem map_mem_radical (e : L ≃ₗ[R] L) (he : ∀ x y : L, e ⁅x, y⁆ = ⁅e x, e y⁆)
    {x : L} (hx : x ∈ radical R L) : e x ∈ radical R L := by
  let φ : L →ₗ⁅R⁆ L := { (e : L →ₗ[R] L) with map_lie' := fun {x y} => he x y }
  have hφ : Function.Surjective φ := e.surjective
  have hk : ∀ k, derivedSeriesOfIdeal R L k (LieIdeal.map φ (radical R L)) =
      LieIdeal.map φ (derivedSeriesOfIdeal R L k (radical R L)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ, ih,
        LieIdeal.map_bracket_eq φ hφ]
  obtain ⟨m, hm⟩ := (isSolvable_iff R (radical R L)).mp inferInstance
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hm
  have hsol : IsSolvable (LieIdeal.map φ (radical R L)) := by
    rw [isSolvable_iff R]
    refine ⟨m, (LieIdeal.derivedSeries_eq_bot_iff _ m).mpr ?_⟩
    rw [hk, hm]; exact LieIdeal.map_eq_bot_iff.mpr bot_le
  exact (LieIdeal.solvable_iff_le_radical R L _).mp hsol (LieIdeal.mem_map hx)

end Bost.LieQuotient
