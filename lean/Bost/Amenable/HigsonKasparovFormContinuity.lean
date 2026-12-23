module

public import Bost.Amenable.HigsonKasparovStinespringOperators

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (hF : ∀ a, Continuous fun g => F.map g a)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier

local instance formContinuityOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance formContinuityStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
include hF in
theorem continuous_crossedMap :
    Continuous fun z : G × A => F.map z.1 z.2 := by
  refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun z : G × A => ‖z.2 - z₀.2‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto z₀)
  have h3 : Continuous fun z : G × A => F.map z.1 z₀.2 := (hF z₀.2).comp continuous_fst
  have h4 : Tendsto (fun z : G × A => ‖F.map z.1 z₀.2 - F.map z₀.1 z₀.2‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (h3.tendsto z₀)
  have h2 := h1.add h4
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h2
  have h5 : F.map z.1 z.2 - F.map z.1 z₀.2 = F.map z.1 (z.2 - z₀.2) :=
    (map_sub (F.map z.1) _ _).symm
  have h6 : ‖F.map z.1 z.2 - F.map z.1 z₀.2‖ ≤ ‖z.2 - z₀.2‖ := by
    rw [h5]
    exact F.norm_le _ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F.map z.1 z₀.2) _).trans (add_le_add h6 le_rfl)

include hF in
omit [IsTopologicalGroup G] in
theorem continuous_crossedInner (y x : E.hilbert.V) [E.StronglyContinuous] :
    Continuous fun z : G × A => E.hilbert.inner y
      ((E.normContinuousEndomorphism (F.map z.1 z.2)).val (E.act z.1 x)) := by
  have h1 : Continuous fun z : G × A => operatorCLM E (F.map z.1 z.2) :=
    (operatorCLM E).continuous.comp (continuous_crossedMap F hF)
  have h2 : Continuous fun z : G × A => E.act z.1 x :=
    (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) x).comp continuous_fst
  have h3 : Continuous fun z : G × A => operatorCLM E (F.map z.1 z.2) (E.act z.1 x) :=
    h1.clm_apply h2
  exact (E.hilbert.innerCLM y).continuous.comp h3

omit [IsTopologicalGroup G] in
theorem matrixForm_value (y x : E.hilbert.V) (g : G) (a : A) :
    matrixForm F y g x a = E.hilbert.inner y
      ((E.normContinuousEndomorphism (F.map g a)).val (E.act g x)) := rfl

omit [IsTopologicalGroup G] in
theorem singleForm_value (q : E.hilbert.V × Algebraic (E := E) P) (g : G) (x : E.hilbert.V)
    (b : A) : singleForm F q g x b = matrixForm F q.1 g x b + ∑ l ∈ q.2.support,
      matrixForm F (q.2 l) (l.group⁻¹ * g) x
        (P.obj.alg.action l.group⁻¹ (star l.value) * P.obj.alg.action l.group⁻¹ b) := by
  unfold singleForm
  rw [LinearMap.add_apply, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rfl

include hF in
theorem continuous_singleForm [E.StronglyContinuous]
    (q : E.hilbert.V × Algebraic (E := E) P) (x : E.hilbert.V) :
    Continuous fun z : G × A => singleForm F q z.1 x z.2 := by
  simp only [singleForm_value, matrixForm_value]
  refine (continuous_crossedInner F hF q.1 x).add (continuous_finsetSum _ fun l _ => ?_)
  have h : Continuous fun z : G × A => (l.group⁻¹ * z.1,
      P.obj.alg.action l.group⁻¹ (star l.value) * P.obj.alg.action l.group⁻¹ z.2) :=
    (continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul ((P.obj.alg.action.continuous _).comp continuous_snd))
  exact (continuous_crossedInner F hF (q.2 l) x).comp h

omit [IsTopologicalGroup G] in
theorem kernelForm_value (q p : E.hilbert.V × Algebraic (E := E) P) (g : G) (a : A) :
    kernelForm F q p g a = singleForm F q g p.1 a + ∑ k ∈ p.2.support,
      singleForm F q (g * k.group) (p.2 k) (a * P.obj.alg.action g k.value) := by
  unfold kernelForm
  rw [LinearMap.add_apply, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply]

end Bost.Amenable.HigsonKasparov.ProperExtension
