module

public import Bost.LocallyCompact.HaarTaggedMerge
public import Bost.LocallyCompact.IntegratedRepresentation

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic WithLp

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

variable (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

def taggedRepresentationLinear : A₁ →L[𝕜] (V →L[𝕜] V) :=
  ({ toFun := P.representation
     map_add' := map_add P.representation
     map_smul' := map_smul P.representation } : A₁ →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous
    1 (fun a => (P.representation_bound a).trans_eq (one_mul _).symm)

def taggedVectorTest (x : HaarLabel G → V) (g : HaarLabel G) : A₁ →L[ℝ] V :=
  (((ContinuousLinearMap.apply 𝕜 V (P.group (HaarLabel.groupValue g) (x g))).comp
    (taggedRepresentationLinear α P)).restrictScalars ℝ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CompleteSpace V]
    [α.StronglyContinuous] [P.StronglyContinuous] in
theorem taggedVectorTest_apply (x : HaarLabel G → V) (g : HaarLabel G) (a : A₁) :
    taggedVectorTest α P x g a = P.homogeneous (HaarLabel.groupValue g) a (x g) := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CompleteSpace V]
    [α.StronglyContinuous] in
theorem continuous_taggedVectorTest_apply {x : HaarLabel G → V} (hx : Continuous x) (a : A₁) :
    Continuous (fun g => taggedVectorTest α P x g a) :=
  (P.representation a).continuous.comp (P.continuous_group.comp (HaarLabel.continuous_groupValue.prodMk hx))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CompleteSpace V] [α.StronglyContinuous] [P.StronglyContinuous] in
theorem norm_taggedVectorTest_le (x : HaarLabel G → V) (g : HaarLabel G) :
    ‖taggedVectorTest α P x g‖ ≤ ‖x g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a => ?_)
  rw [taggedVectorTest_apply]
  exact ((P.homogeneous (HaarLabel.groupValue g) a).le_opNorm (x g)).trans
    ((mul_le_mul_of_nonneg_right (P.homogeneous_bound _ _) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem integral_taggedVectorTest_merge (p : B) (hp : p*p = p)
    (x : HaarLabel G → V) (hx : Continuous x) {M : ℝ} (hM : ∀ g, ‖x g‖ ≤ M) :
    (∫ g, taggedVectorTest α P x g (taggedCoefficient α p g) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G, taggedVectorTest α P x (HaarLabel.mul z.1 z.2)
        (taggedPairCoefficient α p p z) ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) := by
  have h := integral_taggedPair_merge_of_continuous_apply α p p (taggedVectorTest α P x)
    (continuous_taggedVectorTest_apply α P hx)
    (fun g => (norm_taggedVectorTest_le α P x g).trans (hM g))
  rwa [hp] at h

def restrictUnitizedCovariant : CovariantRepresentation α V where
  representation := P.representation.comp (includeIdeal 𝕜)
  group := P.group
  representation_bound a := (P.representation_bound (includeIdeal 𝕜 a)).trans_eq (includeIdeal_norm 𝕜 a)
  group_bound := P.group_bound
  covariant g a := by
    change P.group g * P.representation (includeIdeal 𝕜 a) = P.representation (includeIdeal 𝕜 (α g a))*P.group g
    rw [P.covariant,unitizationAction_include]

instance : (restrictUnitizedCovariant α P).StronglyContinuous :=
  ⟨CovariantRepresentation.StronglyContinuous.continuous_orbit (P := P)⟩

def integratedTagged : B →ₐ[𝕜] (V →L[𝕜] V) :=
  (Unitization.lift ((restrictUnitizedCovariant α P).integratedHaarAlgHom μ)).comp
    (unitizationAlgEquiv 𝕜).toAlgHom

theorem integratedTagged_eq (p : B) : integratedTagged α P p =
    scalarQuotient 𝕜 p • (1 : V →L[𝕜] V) +
      (restrictUnitizedCovariant α P).integratedHaarAlgHom μ (ofLp p).snd := rfl

theorem norm_integratedTagged_le (p : B) : ‖integratedTagged α P p‖ ≤ ‖p‖ := by
  rw [integratedTagged_eq,unitization_norm_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((restrictUnitizedCovariant α P).integratedHaarAlgHom_norm_le μ _))
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_id_le : ‖(1 : V →L[𝕜] V)‖ ≤ 1)

end Bost.LocallyCompact.HaarWords
