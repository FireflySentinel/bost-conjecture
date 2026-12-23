module

public import Bost.KK.Orbit.CompactInductionStages
public import Bost.KK.Orbit.RestrictionBasic
public import Bost.KK.Complexify.RealInduced
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open CategoryTheory Set Filter Topology
open scoped BoundedContinuousFunction ZeroAtInfty

namespace Bost.MeyerNest

open KK Orbit Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  (U : OpenSubgroup G) {𝕜 : Type} [RCLike 𝕜] (A : Obj.{u} 𝕜 U)

local instance : IsClosed (U.toSubgroup : Set G) := U.isClosed

local notation "α" => A.alg.action
local notation "D" => Lafforgue.Dirac.Induced U.toSubgroup α
local notation "E" => C₀(Cosets U,A.alg.carrier)

omit [LocallyCompactSpace G] [T2Space G] in
theorem coordinates_index (g : G) :
    coordinates U (normalizedCosetIndex U g) = QuotientGroup.mk g := by
  rw [normalizedCosetIndex,coordinates_smul,origin,Equiv.apply_symm_apply]
  change QuotientGroup.mk (g*1) = _
  rw [mul_one]

def openInductionEval (f : D) : E where
  toFun i := f.val (representatives U i)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨L,hL,hsmall⟩ := f.vanishes ε hε
    let : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    have hfinite : L.Finite := hL.finite_of_discrete
    have hK : IsCompact ((coordinates U) ⁻¹' L) :=
      (hfinite.preimage (coordinates U).injective.injOn).isCompact
    filter_upwards [hK.compl_mem_cocompact] with i hi
    rw [dist_zero_right]
    apply hsmall
    rwa [← coordinates_index U,normalizedCosetRep_mk]

def openInductionSection (b : E) : D := by
  let v (g : G) := α (normalizedCosetCoordinate U g)⁻¹ (b (normalizedCosetIndex U g))
  have hv : Continuous v :=
    (IsometricAction.continuous_uncurry α).comp
      ((continuous_normalizedCosetCoordinate U).inv.prodMk
        (b.continuous.comp (continuous_normalizedCosetIndex U)))
  let f := BoundedContinuousFunction.ofNormedAddCommGroup v hv ‖b‖ (fun g => by
    change ‖v g‖ ≤ ‖b‖
    dsimp only [v]
    rw [IsometricAction.norm_apply]
    exact b.toBCF.norm_coe_le_norm _)
  refine ⟨f,fun g u => ?_,?_⟩
  · let i := normalizedCosetIndex U g
    let k := normalizedCosetCoordinate U g
    have eq₀ : g = representatives U i * (k:G) := (normalizedCosetRep_coordinate U g).symm
    have eq₁ : g*(u:G) = representatives U i * ((k*u : U):G) := by
      change g*(u:G) = representatives U i * ((k:G)*(u:G))
      rw [← mul_assoc,← eq₀]
    change v (g*u) = α u⁻¹ (v g)
    have h₁ := normalizedCosetIndex_mul U i (k*u)
    have h₂ := normalizedCosetCoordinate_mul U i (k*u)
    rw [← eq₁] at h₁ h₂
    change α (normalizedCosetCoordinate U (g*u))⁻¹ (b (normalizedCosetIndex U (g*u))) =
      α u⁻¹ (α k⁻¹ (b i))
    rw [h₁,h₂,mul_inv_rev,IsometricAction.mul_apply]
  · intro ε hε
    obtain ⟨L,hL,hsmall⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp (zero_at_infty b) ε hε)
    let : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    refine ⟨coordinates U '' L,hL.image continuous_of_discreteTopology,fun g hg => ?_⟩
    change ‖v g‖ < ε
    dsimp only [v]
    rw [IsometricAction.norm_apply]
    have hi : normalizedCosetIndex U g ∉ L := fun h =>
      hg ⟨_,h,coordinates_index U g⟩
    have h : dist (b (normalizedCosetIndex U g)) 0 < ε := hsmall hi
    rwa [dist_zero_right] at h

def openInductionEvalHom : D →⋆ₙₐ[𝕜] E where
  toFun := openInductionEval U A
  map_zero' := ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  map_add' _ _ := ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  map_star' _ := ZeroAtInftyContinuousMap.ext (fun _ => rfl)

omit [LocallyCompactSpace G] [T2Space G] in
theorem openInductionEval_bijective : Function.Bijective (openInductionEval U A) := by
  constructor
  · apply Function.LeftInverse.injective (g := openInductionSection U A)
    intro f
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    let i := normalizedCosetIndex U g
    let k := normalizedCosetCoordinate U g
    change α k⁻¹ (f.val (representatives U i)) = f.val g
    exact (f.apply_mul (representatives U i) k).symm.trans
      (congrArg f.val (normalizedCosetRep_coordinate U g))
  · apply Function.RightInverse.surjective (g := openInductionSection U A)
    intro b
    apply ZeroAtInftyContinuousMap.ext
    intro i
    have hi := normalizedCosetIndex_mul U i (1:U)
    have hk := normalizedCosetCoordinate_mul U i (1:U)
    rw [Subgroup.coe_one,mul_one] at hi hk
    change α (normalizedCosetCoordinate U (representatives U i))⁻¹
      (b (normalizedCosetIndex U (representatives U i))) = b i
    rw [hi,hk,inv_one,IsometricAction.one_apply]

omit [LocallyCompactSpace G] [T2Space G] in
theorem openInductionEval_equivariant (g : G) (f : D) :
    openInductionEval U A (Lafforgue.Dirac.inducedAction U.toSubgroup α g f) =
      indAction U A g (openInductionEval U A f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  rw [indAction_apply]
  let k := orbitCocycle U g i
  change f.val (g⁻¹*representatives U i) =
    α k (f.val (representatives U (g⁻¹ • i)))
  have h : g⁻¹*representatives U i = representatives U (g⁻¹ • i)*(k⁻¹:U).val := by
    calc g⁻¹*representatives U i = (g⁻¹*(representatives U i*(k:G)))*(k:G)⁻¹ := by group
      _ = _ := by rw [orbitCocycle_mul U,inv_mul_cancel_left,Subgroup.coe_inv]
  rw [h,f.apply_mul,inv_inv]

theorem complexInductionOpenIso (A : Obj.{max u v} ℂ U) :
    Nonempty (A.ind U.toSubgroup ≅ indObj U A) := by
  let : IsClosed (U.toSubgroup : Set G) := U.isClosed
  let f : EquivHom (A.ind U.toSubgroup) (indObj U A) :=
    ⟨openInductionEvalHom U A,openInductionEval_equivariant U A⟩
  exact ⟨KKCone.isoOfBijective f (openInductionEval_bijective U A)⟩

theorem realInductionOpenIso (A : Obj.{max u v} ℝ U) :
    Nonempty (A.realInd U.toSubgroup ≅ indObj U A) := by
  let : IsClosed (U.toSubgroup : Set G) := U.isClosed
  let f : EquivHom (A.realInd U.toSubgroup) (indObj U A) :=
    ⟨openInductionEvalHom U A,openInductionEval_equivariant U A⟩
  exact ⟨KKCone.isoOfBijective f (openInductionEval_bijective U A)⟩

end Bost.MeyerNest
