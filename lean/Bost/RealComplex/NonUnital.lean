module

public import Bost.RealComplex.NonUnitalInj
public import Bost.Analytic.RelativeIdealK
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop WithLp

namespace Bost.RealComplex

variable (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V] [IsScalarTower ℂ V V]
    [SMulCommClass ℂ V V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ V V]
    [SMulCommClass ℝ V V]

variable [CompleteSpace V] (j : ℤ)

attribute [local irreducible] kEquiv Bost.TopK.map

theorem nonUnitalMap_surjective : Function.Surjective (nonUnitalMap V j) := by
  intro y
  have h₀ : map (augC V) j ((kEquiv j).symm y.val) = 0 := by
    apply (kEquiv j).injective
    rw [kernel_square, AddEquiv.apply_symm_apply, map_zero]
    exact AddMonoidHom.mem_ker.mp y.property
  obtain ⟨b, v, hv, hvx⟩ := relativeK_normalized_family (j := j) (augC V) (secC V)
    (aug_section V) ((kEquiv j).symm y.val) h₀
  let u := liftNormalizedCube (scalarQuotient ℝ («I» := V)) (augC V) (inc V) incQ
    (aug_square V) (incHom_isometry V).isEmbedding (aug_lift V) v hv
  have hu : IsNormalized (scalarQuotient ℝ («I» := V)) u :=
    liftNormalizedCube_normalized _ _ _ _ _ _ _ v hv
  have hx : map (scalarQuotient ℝ («I» := V)) j (classOf (𝕜 := ℝ) (j := j) (a := b) u) = 0 := by
    rw [map_classOf, ← classAt_family]
    have h : onFamily (scalarQuotient ℝ («I» := V)) (j := j) (a := b) u = GenLoop.const :=
      GenLoop.ext _ _ fun z => hu z
    rw [h, classAt_const]
  refine ⟨⟨classOf (𝕜 := ℝ) (j := j) (a := b) u, AddMonoidHom.mem_ker.mpr hx⟩, Subtype.ext ?_⟩
  rw [nonUnitalMap_val]
  have h : onFamily (inc V) (j := j) (a := b) u = v :=
    liftNormalizedCube_apply _ _ _ _ _ _ _ v hv
  rw [map_classOf, h, hvx, AddEquiv.apply_symm_apply]

def nonUnitalEquiv : NonUnitalK ℝ («I» := V) j ≃+ NonUnitalK ℂ («I» := V) j :=
  AddEquiv.ofBijective (nonUnitalMap V j)
    ⟨nonUnitalMap_injective V j, nonUnitalMap_surjective V j⟩

theorem nonUnitalEquiv_val (x : NonUnitalK ℝ («I» := V) j) :
    (nonUnitalEquiv V j x).val = kEquiv j (map (inc V) j x.val) :=
  nonUnitalMap_val V j x

end Bost.RealComplex
