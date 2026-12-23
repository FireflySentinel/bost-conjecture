module

public import Bost.KK.Orbit.Reconstruction
public import Bost.KK.Orbit.Restriction

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U) (Y : Obj.{u} 𝕜 G)

local instance orbitAdjunctionCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance orbitAdjunctionSource : Fact (IsCStar 𝕜 (indObj U X).alg.carrier) := ⟨(indObj U X).admissible.2.1⟩
local instance orbitAdjunctionIndStar : (indObj U X).alg.action.PreservesStar := (indObj U X).admissible.1
local instance orbitAdjunctionTargetStar : (indObj U (Y.res U.toSubgroup)).alg.action.PreservesStar :=
  (indObj U (Y.res U.toSubgroup)).admissible.1
local instance orbitAdjunctionIndCoeff : Fact (IsCStar 𝕜 (indObj U (Y.res U.toSubgroup)).alg.carrier) :=
  ⟨(indObj U (Y.res U.toSubgroup)).admissible.2.1⟩

theorem induction_restriction (x : indObj U X ⟶ Y) :
    induction U X Y (restriction U X Y x) = x := by
  obtain ⟨c,hc,hsa⟩ := exists_sa_cls x
  obtain ⟨d,hd,hs,hess⟩ := exists_essential c hsa
  rw [← hc,← hd,restriction_cls,induction_cls]
  let r := restrictedCycle U X Y d
  have hrs : star r.operator = r.operator := hs
  have hps := indCycle_sa U r hrs
  have hqs : star (counitPullback U Y).operator = (counitPullback U Y).operator := star_zero _
  obtain ⟨z,hprod⟩ := exists_isKasparovProduct_cycle (indCycle U r) (counitPullback U Y) hps hqs
  rw [comp_eq_of_isKasparovProduct _ _ _ hprod]
  obtain ⟨-, -, hzs, T, hT⟩ := hprod
  have hqg : (counitPullback U Y).grading = 1 := rfl
  have hqc : ∀ b, (counitPullback U Y).representation b ∈ (counitPullback U Y).E.hilbert.compactOperators :=
    counitPullback_compact U (Y := Y)
  let z' := compactCorrProduct (indCycle U r) (counitPullback U Y) z hT hps hqg hqc
  have hz' : cls z' = cls z := compactCorrProduct_cls _ _ _ hT hps hzs hqg hqc
  rw [← hz']
  have hzs' : star z'.operator = z'.operator := by
    exact compactCorr_star (indCycle U r) (counitPullback U Y) z hT hps
  exact (reconstructRotation U d z hT hps hqg hqc hs hess).sameClass
    (Coproduct.dense_products (indObj U X)) hzs' hs

def adjunction : (indObj U X ⟶ Y) ≃+ (X ⟶ Y.res U.toSubgroup) where
  toFun := restriction U X Y
  invFun := induction U X Y
  left_inv := induction_restriction U X Y
  right_inv := restriction_induction U X Y
  map_add' x y := by
    unfold restriction
    rw [Functor.map_add,Preadditive.comp_add]

theorem induction_unique (x : X ⟶ Y.res U.toSubgroup) :
    ∃! y : indObj U X ⟶ Y, restriction U X Y y = x :=
  ⟨induction U X Y x,restriction_induction U X Y x,fun y hy =>
    (induction_restriction U X Y y).symm.trans (congrArg (induction U X Y) hy)⟩

end Bost.KK.Orbit
