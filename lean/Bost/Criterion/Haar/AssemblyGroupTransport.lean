module

public import Bost.LocallyCompact.KasparovGroupRestriction
public import Bost.LocallyCompact.HaarCrossedProduct
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open LocallyCompact

universe u v w

variable {𝕜 : Type} [RCLike 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {H : Type w} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  (α : IsometricAction 𝕜 H A)
  (e : G ≃ₜ* H) {μ : Measure G} {ν : Measure H} (he : MeasurePreserving e μ ν)

local notation "β" => α.pullbackGroup e.toMonoidHom
local notation "X" => HaarCrossedProduct α ν
local notation "Y" => HaarCrossedProduct β μ

def groupTransportValue (a : X) : Y :=
  Lp.compMeasurePreserving e he (show Lp A 1 ν from a)

private theorem groupTransportValue_ae (a : X) :
    groupTransportValue α e he a =ᵐ[μ] fun g => a (e g) :=
  Lp.coeFn_compMeasurePreserving (show Lp A 1 ν from a) he

theorem groupTransportValue_isometry : Isometry (groupTransportValue α e he) :=
  Lp.isometry_compMeasurePreserving he

variable [BorelSpace G] [BorelSpace H]

private theorem groupTransportValue_bijective : Function.Bijective (groupTransportValue α e he) := by
  refine ⟨(groupTransportValue_isometry α e he).injective,?_⟩
  intro a
  let E := e.toHomeomorph.toMeasurableEquiv
  have hi : MeasurePreserving e.symm ν μ := MeasurePreserving.symm E he
  let b : X := Lp.compMeasurePreserving e.symm hi (show Lp A 1 μ from a)
  refine ⟨b,HaarCrossedProduct.ext ?_⟩
  have hb : (b : H → A) =ᵐ[ν] fun x => a (e.symm x) :=
    Lp.coeFn_compMeasurePreserving (show Lp A 1 μ from a) hi
  filter_upwards [groupTransportValue_ae α e he b,he.quasiMeasurePreserving.ae hb] with g hg hg'
  rw [hg,hg',e.symm_apply_apply]

variable [NormedSpace ℝ A]

include he in
private theorem groupTransport_convolution (f k : H → A) (g : G) :
    twistedConvolution α ν f k (e g) =
      twistedConvolution β μ (f ∘ e) (k ∘ e) g := by
  unfold twistedConvolution
  rw [← he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun h => convolutionKernel α f k (h, e g))]
  apply integral_congr_ae
  refine ae_of_all μ fun x => ?_
  change f (e x) * α (e x) (k ((e x)⁻¹ * e g)) =
    f (e x) * α (e x) (k (e (x⁻¹ * g)))
  rw [map_mul,map_inv]

variable [IsTopologicalGroup G] [SecondCountableTopology G] [IsTopologicalGroup H]
  [SecondCountableTopology H] [IsScalarTower ℝ A A]
  [SMulCommClass ℝ A A] [CompleteSpace A] [α.StronglyContinuous]
  [IsMulLeftInvariant μ] [SFinite μ] [IsMulLeftInvariant ν] [SFinite ν]

local instance pulledStronglyContinuous : (β).StronglyContinuous :=
  IsometricAction.StronglyContinuous.pullbackGroup inferInstance e.toMonoidHom e.continuous

def groupTransportAlgHom : X →ₙₐ[𝕜] Y where
  toFun := groupTransportValue α e he
  map_zero' := map_zero (Lp.compMeasurePreservingₗ (E := A) (p := 1) 𝕜 e he)
  map_add' a b := map_add (Lp.compMeasurePreservingₗ (E := A) (p := 1) 𝕜 e he) a b
  map_smul' r a := map_smul (Lp.compMeasurePreservingₗ (E := A) (p := 1) 𝕜 e he) r a
  map_mul' a b := by
    apply HaarCrossedProduct.ext
    have hconv := twistedConvolution_congr (β) μ
      (groupTransportValue_ae α e he a) (groupTransportValue_ae α e he b)
    filter_upwards [groupTransportValue_ae α e he (a*b),
      he.quasiMeasurePreserving.ae (HaarCrossedProduct.coe_mul a b),
      HaarCrossedProduct.coe_mul (groupTransportValue α e he a) (groupTransportValue α e he b),
      hconv] with g h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
    exact groupTransport_convolution α e he a b g

theorem groupTransportAlgHom_bijective : Function.Bijective (groupTransportAlgHom α e he) :=
  groupTransportValue_bijective α e he

theorem groupTransportAlgHom_continuous : Continuous (groupTransportAlgHom α e he) :=
  (groupTransportValue_isometry α e he).continuous

end Bost.Criterion.Haar
