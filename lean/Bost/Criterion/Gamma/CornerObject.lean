module

public import Bost.Criterion.Gamma.CompactValue
public import Bost.Criterion.Universal.Morita
public import Bost.KK.Descent.Factorization.ComparisonLeftProduct
public import Bost.KK.Zero

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap

namespace Bost.Criterion.Gamma

open KK KK.Group Analytic Statement KK.Factorization Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} Y.alg.action) [E.StronglyContinuous]
  (hcg : E.hilbert.CountablyGenerated) (φ : X.alg.carrier →⋆ₙₐ[𝕜] ↥(E.hilbert.adjointable))
  (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (heφ : ∀ (g : G) a, E.translate g (φ a) = φ (X.alg.action g a))
  (hφC : ∀ a, (φ a).val ∈ E.hilbert.compactOperators)

local instance cornerObjectModule (c : X.Cycle Y) : c.E.StronglyContinuous := c.continuous_module

local instance cornerObjectSeparable (c : X.Cycle Y) : SeparableSpace c.E.hilbert.V :=
  moduleSeparable c

local instance cornerObjectCoefficient : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

def linkCycle : X.Cycle Y :=
  sumCycleC (compactCycle E hcg φ hφ heφ hφC) (selfCycle (EquivHom.zero X Y))

def linkCorner : CornerData Y where
  E := (linkCycle E hcg φ hφ heφ hφC).E
  strong := (linkCycle E hcg φ hφ heφ hφC).continuous_module
  separable := moduleSeparable (linkCycle E hcg φ hφ heφ hφC)
  countablyGenerated := (linkCycle E hcg φ hφ heφ hφC).countablyGenerated
  create := (sumCoordL E.hilbert (selfCycle (EquivHom.zero X Y)).E.hilbert).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr 𝕜 E.hilbert.V Y.alg.carrier)
  annihilate := (ContinuousLinearMap.snd 𝕜 E.hilbert.V Y.alg.carrier).comp
    (sumCoordL E.hilbert (selfCycle (EquivHom.zero X Y)).E.hilbert).toContinuousLinearMap
  adjoint b x := by
    change E.hilbert.inner 0 x.1 + star b * (show Y.alg.carrier from x.2) =
      star b * (show Y.alg.carrier from x.2)
    rw [E.hilbert.inner_zero_left, zero_add]
  annihilate_create _ := rfl
  create_equivariant g b := by
    refine Prod.ext ?_ rfl
    change E.act g 0 = 0
    exact map_zero _
  annihilate_equivariant _ _ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem linkCycle_mem (a : X.alg.carrier) :
    (repHom (linkCycle E hcg φ hφ heφ hφC) a).val ∈
      (linkCycle E hcg φ hφ heφ hφC).E.hilbert.compactOperators := by
  have h0 : (selfCycle (EquivHom.zero X Y)).representation a = 0 := by
    refine ContinuousLinearMap.ext fun y => ?_
    change (0 : Y.alg.carrier) * (show Y.alg.carrier from y) = 0
    exact zero_mul _
  exact diagOp_mem_compact _ _ (hφC a) (by
    change (selfCycle (EquivHom.zero X Y)).representation a ∈ _
    rw [h0]
    exact zero_mem _)

def linkHom : EquivHom X (compactObj (linkCorner E hcg φ hφ heφ hφC).E) :=
  compactRepHom (linkCycle E hcg φ hφ heφ hφC) (linkCycle_mem E hcg φ hφ heφ hφC)

theorem compactCycle_class_corner :
    cls (compactCycle E hcg φ hφ heφ hφC) ≫ ofHom (linkCorner E hcg φ hφ heφ hφC).corner =
      ofHom (linkHom E hcg φ hφ heφ hφC) := by
  let P := linkCorner E hcg φ hφ heφ hφC
  let ψ := linkHom E hcg φ hφ heφ hφC
  have hsa : Uniqueness.IsSA (CornerData.moritaCycle P) :=
    star_zero (CornerData.moritaCycle P).E.hilbert.adjointable
  have hop : (linkCycle E hcg φ hφ heφ hφC).operator = 0 := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    exact SumSpace.ext rfl rfl
  have hg : (linkCycle E hcg φ hφ heφ hφC).grading = 1 := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    exact SumSpace.ext rfl rfl
  have h₁ : ofHom ψ ≫ cls (CornerData.moritaCycle P) = cls (linkCycle E hcg φ hφ heφ hφC) := by
    rw [left_hom_class ψ (CornerData.moritaCycle P) hsa]
    refine CycleEquiv.mk_eq
      { map := ContinuousLinearEquiv.refl 𝕜 _
        right := fun _ _ => rfl
        inner := fun _ _ => rfl
        action := fun _ _ => rfl
        grading := fun x => ?_
        representation := fun _ _ => rfl
        operator := fun x => ?_ }
    · rw [hg]
      rfl
    · rw [hop]
      rfl
  have h₂ : cls (linkCycle E hcg φ hφ heφ hφC) = cls (compactCycle E hcg φ hφ heφ hφC) := by
    refine (cls_add_cls (compactCycle E hcg φ hφ heφ hφC)
      (selfCycle (EquivHom.zero X Y))).symm.trans ?_
    rw [← ofHom_eq_cls_selfCycle, ofHom_zero, add_zero]
  rw [← h₂, ← h₁, Category.assoc, CornerData.morita_right_inverse]
  exact Category.comp_id _

theorem class_corner_of_eq (x : X ⟶ Y) (hx : x = cls (compactCycle E hcg φ hφ heφ hφC)) :
    x ≫ ofHom (linkCorner E hcg φ hφ heφ hφC).corner = ofHom (linkHom E hcg φ hφ heφ hφC) := by
  rw [hx]
  exact compactCycle_class_corner E hcg φ hφ heφ hφC

end Bost.Criterion.Gamma
