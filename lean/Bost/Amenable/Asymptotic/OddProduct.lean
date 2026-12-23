module

public import Bost.Amenable.Asymptotic.OddProductKasparov
public import Bost.Amenable.Asymptotic.OddProductReplace
public import Bost.Amenable.Asymptotic.OddProductCalkin
public import Bost.KK.Suspension

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace ContinuousLinearMap

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}
  (x : OddCycle (Obj.unit (G := G)) A) (y : OddCycle A B)
  (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddProductCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem oddClass_comp_susp_oddClass (hx : SelfIdentification x κ)
    (hdense : Dense (Submodule.span ℂ (Set.range fun p :
      A.alg.carrier × y.target.module.hilbert.V => (y.representation p.1).val p.2) :
        Set y.target.module.hilbert.V))
    (hQ : Continuous fun g : G => y.target.module.translate g y.operator)
    (P M N : y.target.module.hilbert.adjointable)
    (hP : Lifts y.target y.representation x κ x.operator P)
    (hd : ProductData (multiplierAction y.target.module)
      (fun z => z.val ∈ y.target.module.hilbert.compactOperators) M N P y.operator)
    (hM : ∀ a, (M * y.representation a).val ∈ y.target.module.hilbert.compactOperators)
    (h : ScalarFredholm y.target
      (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1)))) :
    oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x) ≫
        suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y)) =
      cls (weightCycle y.target
        (star (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1))))
        (h.adjoint y.target)).suspensionCycle := by
  have hπ : EssentialRepresentation y.target y.representation :=
    ⟨hdense, y.representation_equivariant⟩
  have hsource := exists_sourceSymmetry hx hπ hP
  have hTc : Continuous fun g : G => y.target.module.translate g y.symmetry := by
    have e (g : G) : y.target.module.translate g y.symmetry =
        y.target.module.translate g y.operator +
          star (y.target.module.translate g y.operator) - 1 := by
      change multiplierAction y.target.module g (y.operator + star y.operator - 1) = _
      rw [map_sub, map_add, map_one,
        IsometricAction.PreservesStar.map_star (α := multiplierAction y.target.module)]
      rfl
    simp only [e]
    exact (hQ.add hQ.star).sub continuous_const
  have hC := calkinRelations y.target y.representation hd hM hsource.square
    (fun a => by
      obtain ⟨ρ, hρ⟩ := hsource.left
      exact ⟨ρ a, hρ a⟩) y.symmetry_commutator
  have input : OddProductInput y.target y.representation (P + star P - 1) y.symmetry M N :=
    { essential := hπ
      source := hsource
      operator_star := y.symmetry_star
      operator_commutator := y.symmetry_commutator
      operator_square := y.symmetry_square
      operator_translate := y.symmetry_translate_mem
      operator_continuous := hTc
      left_continuous := hd.continuous_left
      right_continuous := hd.continuous_right
      left_representation := hC.left_representation
      right_representation := hC.right_representation }
  obtain ⟨α, β, hw⟩ := exists_oddWeights y.target y.representation input
  have coeffs := oddProductCoefficients y.target y.representation input hw hC hd.positive_left
    hd.positive_right
  have hk := oddProduct_isKasparovProduct x y κ
    (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1))) h hx hP input hw _ coeffs
  have hcomp := comp_eq_of_isKasparovProduct (X := Obj.unit) (Y := A.susp) (Z := B.susp.susp)
    x.suspensionCycle
    (show A.susp.Cycle B.susp.susp from
      Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1 y.suspensionCycle)
    (productCycle y.target (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1))) h α
      (cycleCoefficient y.target α β (P + star P - 1) y.symmetry)
      (targetCoefficient y.target (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1))))
      (liftCoefficient y.target (P + star P - 1)) coeffs) hk
  refine Eq.trans ?_ (hcomp.trans ?_)
  · rfl
  exact cls_productCycle y.target
    (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1))) h α
    (cycleCoefficient y.target α β (P + star P - 1) y.symmetry)
    (liftCoefficient y.target (P + star P - 1)) coeffs

end Bost.Asymptotic
