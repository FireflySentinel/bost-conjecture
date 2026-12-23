module

public import Bost.Amenable.Asymptotic.RhoCalkin

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G}

local instance rhoCalkinAddCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

variable (c : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)

theorem calkin_rhoEntry_neg (a : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    calkinMap c.target (rhoEntry c (-a)) = -calkinMap c.target (rhoEntry c a) := by
  have h := (calkinMap_eq_iff c.target _ _).mpr (negligible_rhoEntry_smul c (-1) a)
  rw [neg_one_smul ℂ a, neg_one_smul ℂ (rhoEntry c a)] at h
  exact h.trans (map_neg _ _)

theorem calkin_rhoEntry_add (a b : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    calkinMap c.target (rhoEntry c (a + b)) =
      calkinMap c.target (rhoEntry c a) + calkinMap c.target (rhoEntry c b) :=
  ((calkinMap_eq_iff c.target _ _).mpr (negligible_rhoEntry_add c a b)).trans (map_add _ _ _)

theorem calkin_rhoEntry_neg_add (a b : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    calkinMap c.target (rhoEntry c (-a + b)) =
      -calkinMap c.target (rhoEntry c a) + calkinMap c.target (rhoEntry c b) := by
  rw [calkin_rhoEntry_add, calkin_rhoEntry_neg]

end Bost.Asymptotic
