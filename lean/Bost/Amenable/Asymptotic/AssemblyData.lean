module

public import Bost.Amenable.Asymptotic.MultiplierExtension
public import Bost.Amenable.Asymptotic.Cycle
public import Bost.Amenable.Asymptotic.ModuleAction
public import Bost.Amenable.Asymptotic.QuasicentralUnit
public import Bost.Amenable.Asymptotic.Cycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

local instance assemblyCoefficientA : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance assemblyCoefficientB : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "MA" => selfHilbertModule (𝕜 := ℂ) (B := A.alg.carrier)

local instance assemblySelfAlgebra : CStarAlgebra (MA).adjointable :=
  HilbertModule.complexAdjointable _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem exists_multiplierData [A.alg.action.PreservesStar] (y : OddCycle A B)
    (hnd : Dense (Submodule.span ℂ (range fun p : A.alg.carrier × y.target.module.hilbert.V =>
      (y.representation p.1).val p.2) : Set y.target.module.hilbert.V))
    (Q : (MA).adjointable) (hQsa : star Q = Q)
    (hQsq : ∃ c, Q * Q - Q = selfLeftAdjointable c)
    (hQg : ∀ g, ∃ c, (selfEquivariantModule A.alg.action).translate g Q - Q =
      selfLeftAdjointable c)
    (hQc : Continuous fun g => (selfEquivariantModule A.alg.action).translate g Q)
    (u : QuasicentralUnit A.alg.action (selfLeftHom (C := A.alg.carrier)) {Q})
    (Φ : (MA).adjointable →⋆ₐ[ℂ] y.target.module.hilbert.adjointable)
    (hΦ : ∀ (T : (MA).adjointable) a, Φ T * y.representation a = y.representation (T.val a)) :
      (Continuous fun g : G => y.target.module.translate g (Φ Q)) ∧
      (∀ a, y.representation a * Φ Q ∈ range y.representation) ∧
      Φ Q * Φ Q - Φ Q ∈ range y.representation ∧ star (Φ Q) - Φ Q ∈ range y.representation ∧
      (∀ g, multiplierAction y.target.module g (Φ Q) - Φ Q ∈ range y.representation) ∧
      ∃ u' : QuasicentralUnit A.alg.action y.representation {Φ Q}, u'.unit = u.unit := by
  have : A.alg.action.StronglyContinuous := A.continuous
  have : SeparableSpace A.alg.carrier := A.admissible.2.2
  have hΦc : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom x).trans_eq (one_mul _).symm
  have hΦl (a : A.alg.carrier) : Φ ((selfLeftHom (C := A.alg.carrier)) a) = y.representation a :=
    multiplierExtension_selfLeft y.target.module.hilbert y.representation hnd Φ hΦ a
  have htr (g : G) (T : (MA).adjointable) : y.target.module.translate g (Φ T) =
      Φ ((selfEquivariantModule A.alg.action).translate g T) :=
    translate_multiplierExtension y.target.module A.alg.action y.representation y.representation_equivariant hnd Φ hΦ
      g T
  have hPsa : star (Φ Q) = (Φ Q) := by
    rw [← map_star, hQsa]
  have hP : Continuous fun g : G => y.target.module.translate g (Φ Q) :=
    (hΦc.comp hQc).congr fun g => (htr g Q).symm
  have hPl (a : A.alg.carrier) : (Φ Q) * y.representation a ∈ range y.representation := ⟨_, (hΦ Q a).symm⟩
  have hPr (a : A.alg.carrier) : y.representation a * (Φ Q) ∈ range y.representation :=
    ⟨_, (mul_multiplierExtension y.target.module.hilbert y.representation Φ hΦ Q a).symm⟩
  have hP2 : (Φ Q) * (Φ Q) - (Φ Q) ∈ range y.representation := by
    obtain ⟨c, hc⟩ := hQsq
    refine ⟨c, ?_⟩
    rw [← map_mul, ← map_sub, hc]
    exact (hΦl c).symm
  have hPs : star (Φ Q) - (Φ Q) ∈ range y.representation := by
    rw [hPsa, sub_self]
    exact ⟨0, map_zero _⟩
  have hPg (g : G) : multiplierAction y.target.module g (Φ Q) - (Φ Q) ∈ range y.representation := by
    obtain ⟨c, hc⟩ := hQg g
    refine ⟨c, ?_⟩
    change y.representation c = y.target.module.translate g (Φ Q) - Φ Q
    rw [htr, ← map_sub, hc]
    exact (hΦl c).symm
  have hu (t) : IsSelfAdjoint (u.unit t) := by
    obtain ⟨b, hb⟩ := u.positive t
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  have hU : ∃ u' : QuasicentralUnit A.alg.action y.representation {Φ Q}, u'.unit = u.unit := by
    refine ⟨?_, ?_⟩
    · exact
      { unit := u.unit
        continuous_unit := u.continuous_unit
        positive := u.positive
        norm_le_one := u.norm_le_one
        approximate := u.approximate
        central := fun x hx => by
          rw [show x = Φ Q from hx]
          have h := (hΦc.tendsto 0).comp (u.central Q rfl)
          rw [map_zero] at h
          refine h.congr fun t => ?_
          rw [Function.comp_apply, map_sub, map_mul, map_mul, hΦl]
        invariant := u.invariant }
    · rfl
  exact ⟨hP, hPr, hP2, hPs, hPg, hU⟩

end Bost.Asymptotic
