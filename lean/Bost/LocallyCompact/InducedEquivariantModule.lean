module

public import Bost.LocallyCompact.InducedHilbertModule
public import Bost.LocallyCompact.KasparovCycle
public import Bost.LocallyCompact.OpenInducedAction

@[expose] public section

noncomputable section
open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G X B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x)
    {β : IsometricAction 𝕜 (MulAction.stabilizer G o) B} (E : EquivariantHilbertModule β)

def inducedVectorTranslate (g : G) (v : C₀(X, E.hilbert.V)) : C₀(X, E.hilbert.V) where
  toFun x := E.act (inducedCocycle o s hs g x) (v (g⁻¹ • x))
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have h : Tendsto (fun x : X => g⁻¹ • x) (cocompact X) (cocompact X) := by
      rw [cocompact_eq_cofinite]
      exact (MulAction.injective g⁻¹).tendsto_cofinite
    have hv := (zero_at_infty v).comp h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with x hx
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map, Function.comp_apply] using hx

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [StarModule 𝕜 B]
    [CompleteSpace B] in
@[simp] theorem inducedVectorTranslate_apply (g : G) (v : C₀(X, E.hilbert.V)) (x : X) :
    E.inducedVectorTranslate o s hs g v x = E.act (inducedCocycle o s hs g x) (v (g⁻¹ • x)) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [StarModule 𝕜 B]
    [CompleteSpace B] in
theorem inducedVectorTranslate_one (v : C₀(X, E.hilbert.V)) : E.inducedVectorTranslate o s hs 1 v = v := by
  ext x
  simp [E.act_one]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [StarModule 𝕜 B]
    [CompleteSpace B] in
theorem inducedVectorTranslate_mul (g h : G) (v : C₀(X, E.hilbert.V)) :
    E.inducedVectorTranslate o s hs (g*h) v =
      E.inducedVectorTranslate o s hs g (E.inducedVectorTranslate o s hs h v) := by
  ext x
  simp only [inducedVectorTranslate_apply, inducedCocycle_mul, mul_inv_rev, mul_smul, E.act_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [StarModule 𝕜 B]
    [CompleteSpace B] in
theorem inducedVectorTranslate_norm_le (g : G) (v : C₀(X, E.hilbert.V)) :
    ‖E.inducedVectorTranslate o s hs g v‖ ≤ ‖v‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun x => by
    change ‖E.inducedVectorTranslate o s hs g v x‖ ≤ ‖v‖
    rw [inducedVectorTranslate_apply, LinearIsometryEquiv.norm_map]
    exact v.toBCF.norm_coe_le_norm (g⁻¹ • x)

def inducedVectorAction (g : G) : C₀(X, E.hilbert.V) ≃ₗᵢ[𝕜] C₀(X, E.hilbert.V) where
  toFun := E.inducedVectorTranslate o s hs g
  invFun := E.inducedVectorTranslate o s hs g⁻¹
  left_inv v := by rw [← E.inducedVectorTranslate_mul, inv_mul_cancel, E.inducedVectorTranslate_one]
  right_inv v := by rw [← E.inducedVectorTranslate_mul, mul_inv_cancel, E.inducedVectorTranslate_one]
  map_add' v w := by ext x; simp
  map_smul' r v := by ext x; simp
  norm_map' v := by
    refine le_antisymm (E.inducedVectorTranslate_norm_le o s hs g v) ?_
    have h := E.inducedVectorTranslate_norm_le o s hs g⁻¹ (E.inducedVectorTranslate o s hs g v)
    rwa [← E.inducedVectorTranslate_mul, inv_mul_cancel, E.inducedVectorTranslate_one] at h

abbrev inducedEquivariantModule : EquivariantHilbertModule (inducedAction o s hs β) where
  hilbert := E.hilbert.inducedSectionHilbertModule
  act := E.inducedVectorAction o s hs
  act_one := E.inducedVectorTranslate_one o s hs
  act_mul := E.inducedVectorTranslate_mul o s hs
  act_right g v b := ZeroAtInftyContinuousMap.ext fun x =>
    E.act_right (inducedCocycle o s hs g x) (v (g⁻¹ • x)) (b (g⁻¹ • x))
  act_inner g v w := ZeroAtInftyContinuousMap.ext fun x =>
    E.act_inner (inducedCocycle o s hs g x) (v (g⁻¹ • x)) (w (g⁻¹ • x))

omit [CompleteSpace B] in
omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [StarModule 𝕜 B] in
@[simp] theorem inducedEquivariantModule_act_apply (g : G) (v : C₀(X, E.hilbert.V)) (x : X) :
    (E.inducedEquivariantModule o s hs).act g v x = E.act (inducedCocycle o s hs g x) (v (g⁻¹ • x)) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
private theorem inducedCocycle_inv (g : G) (x : X) :
    inducedCocycle o s hs g⁻¹ (g⁻¹ • x) = (inducedCocycle o s hs g x)⁻¹ := by
  have h := inducedCocycle_mul o s hs g g⁻¹ x
  rw [mul_inv_cancel, inducedCocycle_one] at h
  calc
    _ = (inducedCocycle o s hs g x)⁻¹ *
        (inducedCocycle o s hs g x * inducedCocycle o s hs g⁻¹ (g⁻¹ • x)) := (inv_mul_cancel_left _ _).symm
    _ = _ := by rw [← h, mul_one]

omit [CompleteSpace B] in
omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [StarModule 𝕜 B] in
theorem inducedEquivariantModule_translateMap_apply (g : G)
    (T : C₀(X, E.hilbert.V) →L[𝕜] C₀(X, E.hilbert.V)) (F : X → (E.hilbert.V →L[𝕜] E.hilbert.V))
    (hF : ∀ v x, T v x = F x (v x)) (v : C₀(X, E.hilbert.V)) (x : X) :
    (E.inducedEquivariantModule o s hs).translateMap g T v x =
      E.translateMap (inducedCocycle o s hs g x) (F (g⁻¹ • x)) (v x) := by
  change E.inducedVectorTranslate o s hs g (T (E.inducedVectorTranslate o s hs g⁻¹ v)) x = _
  simp only [translateMap_apply, inducedVectorTranslate_apply, hF, inducedCocycle_inv,
    inv_inv, smul_inv_smul]

omit [CompleteSpace B] in
omit [StarModule 𝕜 B] in
theorem inducedEquivariantModule_stronglyContinuous [E.StronglyContinuous] :
    (E.inducedEquivariantModule o s hs).StronglyContinuous where
  continuous_orbit v := continuousSectionOrbit_of_eval (fun g => E.inducedVectorAction o s hs g)
    (fun g => (E.inducedVectorAction o s hs g).isometry)
    (fun g v x h => by change E.act (inducedCocycle o s hs g x) (v (g⁻¹ • x)) = 0; rw [h, map_zero])
    (fun v x => E.continuous_act.comp ((continuous_inducedCocycle o s hs x).prodMk
      (v.continuous.comp (continuous_id.inv.smul continuous_const)))) v

end Bost.Analytic.EquivariantHilbertModule
