module

public import Mathlib.Algebra.Lie.LieTheorem
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Solvable

@[expose] public section

namespace Bost.LieQuotient

open LieModule

universe v w

variable (𝔤 : Type w) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

def lieStab (W : Type v) [AddCommGroup W] [Module ℂ W] [LieRingModule 𝔤 W] [LieModule ℂ 𝔤 W]
    [FiniteDimensional ℂ W] : Subgroup (W ≃ₗ[ℂ] W) where
  carrier := {g | ∀ N : LieSubmodule ℂ 𝔤 W, ∀ w ∈ N, g w ∈ N}
  one_mem' := fun _ _ hw => hw
  mul_mem' := fun hg hh N w hw => hg N _ (hh N w hw)
  inv_mem' := by
    intro g hg N w hw
    have hle : N.toSubmodule.map (g : W →ₗ[ℂ] W) ≤ N.toSubmodule := by
      rintro _ ⟨x, hx, rfl⟩
      exact hg N x hx
    have heq := Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq g N.toSubmodule)
    have hw' : w ∈ N.toSubmodule.map (g : W →ₗ[ℂ] W) := by rw [heq]; exact hw
    obtain ⟨x, hx, rfl⟩ := hw'
    simpa using hx

theorem isSolvable_lieStab [LieAlgebra.IsSolvable 𝔤] (n : ℕ) :
    ∀ (W : Type v) [AddCommGroup W] [Module ℂ W] [LieRingModule 𝔤 W] [LieModule ℂ 𝔤 W]
      [FiniteDimensional ℂ W], Module.finrank ℂ W = n → Group.IsSolvable (lieStab 𝔤 W) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ _ _ _ hn
  rcases subsingleton_or_nontrivial W with hW | hW
  · have : Subsingleton (lieStab 𝔤 W) :=
      ⟨fun a b => Subtype.ext (LinearEquiv.ext fun w => Subsingleton.elim _ _)⟩
    infer_instance
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ 𝔤 W
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace W χ)
  have hv0 : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  rw [mem_weightSpace] at hv
  let N : LieSubmodule ℂ 𝔤 W :=
    { toSubmodule := ℂ ∙ v
      lie_mem := fun {x w} hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [lie_smul, hv x, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v) }
  have hvN : v ∈ N := Submodule.mem_span_singleton_self v
  have : FiniteDimensional ℂ (W ⧸ N) := inferInstanceAs (FiniteDimensional ℂ (W ⧸ N.toSubmodule))
  have hQ : Module.finrank ℂ (W ⧸ N) < n := by
    have h1 := Submodule.finrank_quotient_add_finrank N.toSubmodule
    have h2 : Module.finrank ℂ N.toSubmodule = 1 := finrank_span_singleton hv0
    change Module.finrank ℂ (W ⧸ N.toSubmodule) < n
    omega
  have := ih _ hQ (W ⧸ N) rfl
  have hmap : ∀ g : lieStab 𝔤 W,
      N.toSubmodule.map ((g : W ≃ₗ[ℂ] W) : W →ₗ[ℂ] W) = N.toSubmodule := by
    intro g
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ N.toSubmodule)
    rintro _ ⟨x, hx, rfl⟩
    exact g.2 N x hx
  let q : lieStab 𝔤 W → ((W ⧸ N) ≃ₗ[ℂ] (W ⧸ N)) := fun g =>
    Submodule.Quotient.equiv N.toSubmodule N.toSubmodule (g : W ≃ₗ[ℂ] W) (hmap g)
  have hqmem : ∀ g, q g ∈ lieStab 𝔤 (W ⧸ N) := by
    intro g P y hy
    obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (N := N) y
    have hw : w ∈ P.comap (LieSubmodule.Quotient.mk' N) := hy
    exact g.2 _ w hw
  let ψ₁ : lieStab 𝔤 W →* lieStab 𝔤 (W ⧸ N) :=
    { toFun := fun g => ⟨q g, hqmem g⟩
      map_one' := by
        refine Subtype.ext (LinearEquiv.ext fun y => ?_)
        obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (N := N) y
        rfl
      map_mul' := fun g h => by
        refine Subtype.ext (LinearEquiv.ext fun y => ?_)
        obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (N := N) y
        rfl }
  have hc : ∀ g : lieStab 𝔤 W, ∃ c : ℂ, c • v = (g : W ≃ₗ[ℂ] W) v := fun g =>
    Submodule.mem_span_singleton.mp (g.2 N v hvN)
  let c : lieStab 𝔤 W → ℂ := fun g => (hc g).choose
  have hcv : ∀ g, c g • v = (g : W ≃ₗ[ℂ] W) v := fun g => (hc g).choose_spec
  have hcinj : ∀ a b : ℂ, a • v = b • v → a = b := fun a b h => smul_left_injective ℂ hv0 h
  let ψ₂' : lieStab 𝔤 W →* ℂ :=
    { toFun := c
      map_one' := hcinj _ _ ((hcv 1).trans (one_smul ℂ v).symm)
      map_mul' := fun g h => hcinj _ _ (by
        rw [hcv (g * h), mul_comm (c g), mul_smul, hcv g]
        change (g : W ≃ₗ[ℂ] W) ((h : W ≃ₗ[ℂ] W) v) = c h • (g : W ≃ₗ[ℂ] W) v
        rw [← hcv h, map_smul]) }
  let ψ : lieStab 𝔤 W →* lieStab 𝔤 (W ⧸ N) × ℂˣ := ψ₁.prod ψ₂'.toHomUnits
  have hker : ∀ g ∈ ψ.ker, (∀ w, (g : W ≃ₗ[ℂ] W) w - w ∈ N) ∧ (g : W ≃ₗ[ℂ] W) v = v := by
    intro g hg
    rw [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one] at hg
    refine ⟨fun w => ?_, ?_⟩
    · have h : (Submodule.Quotient.mk ((g : W ≃ₗ[ℂ] W) w) : W ⧸ N.toSubmodule) =
          Submodule.Quotient.mk w :=
        congrArg (fun k : lieStab 𝔤 (W ⧸ N) => (k : (W ⧸ N) ≃ₗ[ℂ] (W ⧸ N))
          (LieSubmodule.Quotient.mk w)) hg.1
      exact (Submodule.Quotient.eq N.toSubmodule).mp h
    · have h := congrArg Units.val hg.2
      have h1 : c g = 1 := h
      rw [← hcv, h1, one_smul]
  have hfix : ∀ g ∈ ψ.ker, ∀ x ∈ N, (g : W ≃ₗ[ℂ] W) x = x := by
    intro g hg x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, (hker g hg).2]
  have : Group.IsSolvable ψ.ker := Group.isSolvable_of_comm fun a b => by
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun w => ?_))
    have ha := hker _ a.2
    have hb := hker _ b.2
    change (a.1 : W ≃ₗ[ℂ] W) ((b.1 : W ≃ₗ[ℂ] W) w) = (b.1 : W ≃ₗ[ℂ] W) ((a.1 : W ≃ₗ[ℂ] W) w)
    have e1 : (b.1 : W ≃ₗ[ℂ] W) w = w + ((b.1 : W ≃ₗ[ℂ] W) w - w) := by abel
    have e2 : (a.1 : W ≃ₗ[ℂ] W) w = w + ((a.1 : W ≃ₗ[ℂ] W) w - w) := by abel
    rw [e1, map_add, hfix _ a.2 _ (hb.1 w), e2, map_add, hfix _ b.2 _ (ha.1 w)]
    abel
  exact Group.isSolvable_of_ker_le_range ψ.ker.subtype ψ (Subgroup.range_subtype _).ge

end Bost.LieQuotient
