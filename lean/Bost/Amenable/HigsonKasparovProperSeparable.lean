module

public import Bost.Amenable.HigsonKasparovProperContinuity
public import Bost.Amenable.HigsonKasparovProperConjugation

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P) (hF : ∀ a, Continuous fun g => F.map g a)

local notation "A" => P.obj.alg.carrier

local instance separableOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance separableStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

include d hF in
theorem separable_essential [E.StronglyContinuous] [SeparableSpace E.hilbert.V] :
    SeparableSpace (essentialModule F hD).V := by
  have : SeparableSpace A := P.obj.admissible.2.2
  let base (z : A × E.hilbert.V) : (essentialModule F hD).V :=
    leftVector F hD d ⟨1, z.1⟩ (baseIsometry F hD z.2)
  have hbase : Continuous base := by
    have h : Continuous fun z : A × E.hilbert.V =>
        (rep F hD z.1).val (baseIsometry F hD z.2) :=
      ((continuous_subtype_val.comp (continuous_rep F hD)).comp continuous_fst).clm_apply
        ((baseIsometry F hD).continuous.comp continuous_snd)
    exact Continuous.subtype_mk h _
  let f (z : G × A × E.hilbert.V) : (essentialModule F hD).V :=
    translation F hD d z.1 (base (P.obj.alg.action z.1⁻¹ z.2.1, z.2.2))
  have hfg (g : G) (a : A) (x : E.hilbert.V) :
      f (g, a, x) = leftVector F hD d ⟨g, a⟩ (baseIsometry F hD x) := by
    change translation F hD d g (leftVector F hD d ⟨1, P.obj.alg.action g⁻¹ a⟩ _) = _
    rw [translation_leftVector]
    congr 1
    unfold move
    change (⟨g * 1, P.obj.alg.action g (P.obj.alg.action g⁻¹ a)⟩ : CrossedElement P) = _
    rw [mul_one, ← P.obj.alg.action.mul_apply, mul_inv_cancel, P.obj.alg.action.one_apply]
  have hf : Continuous f := by
    have h1 : Continuous fun z : G × A × E.hilbert.V =>
        base (P.obj.alg.action z.1⁻¹ z.2.1, z.2.2) := by
      have h2 : Continuous fun z : G × A => P.obj.alg.action z.1⁻¹ z.2 := by
        refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have h3 : Tendsto (fun z : G × A => ‖z.2 - z₀.2‖ +
            ‖P.obj.alg.action z.1⁻¹ z₀.2 - P.obj.alg.action z₀.1⁻¹ z₀.2‖) (𝓝 z₀)
            (𝓝 (0 + 0)) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto z₀)).add
            (tendsto_iff_norm_sub_tendsto_zero.mp
              ((((IsometricAction.StronglyContinuous.continuous_orbit
                (α := P.obj.alg.action) z₀.2).comp continuous_inv).comp continuous_fst).tendsto
                  z₀))
        rw [add_zero] at h3
        refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
        refine (norm_sub_le_norm_sub_add_norm_sub _ (P.obj.alg.action z.1⁻¹ z₀.2) _).trans
          (add_le_add ?_ le_rfl)
        rw [← map_sub, P.obj.alg.action.norm_apply]
      exact hbase.comp ((h2.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    set w := fun z : G × A × E.hilbert.V => base (P.obj.alg.action z.1⁻¹ z.2.1, z.2.2) with hw
    have h4 : Tendsto (fun z : G × A × E.hilbert.V => ‖w z - w z₀‖ +
        ‖translation F hD d z.1 (w z₀) - translation F hD d z₀.1 (w z₀)‖) (𝓝 z₀)
        (𝓝 (0 + 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp (h1.tendsto z₀)).add
        (tendsto_iff_norm_sub_tendsto_zero.mp
          (((continuous_translation F hD d hF (w z₀)).comp continuous_fst).tendsto z₀))
    rw [add_zero] at h4
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h4
    change ‖translation F hD d z.1 (w z) - translation F hD d z₀.1 (w z₀)‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (translation F hD d z.1 (w z₀)) _).trans
      (add_le_add ?_ le_rfl)
    have h5 : translation F hD d z.1 (w z) - translation F hD d z.1 (w z₀) =
        translation F hD d z.1 (w z - w z₀) :=
      (map_sub (translationEquiv F hD d z.1) _ _).symm
    rw [h5, norm_translation]
  let S : Submodule ℂ (essentialModule F hD).V := Submodule.span ℂ (range f)
  have hS : IsSeparable (closure (S : Set (essentialModule F hD).V)) :=
    ((isSeparable_range hf).span).closure
  have hmem (x : (essentialModule F hD).V) : x ∈ S.topologicalClosure := by
    have hC : IsClosed (S.topologicalClosure : Set (essentialModule F hD).V) :=
      S.isClosed_topologicalClosure
    have hbasic (g : G) (a : A) (x : E.hilbert.V) :
        leftVector F hD d ⟨g, a⟩ (baseIsometry F hD x) ∈ S.topologicalClosure :=
      S.le_topologicalClosure (Submodule.subset_span ⟨(g, a, x), hfg g a x⟩)
    refine span_leftVector F hD d (C := fun x => x ∈ S.topologicalClosure) hC
      (zero_mem _) (fun _ _ => add_mem) (fun r _ h => Submodule.smul_mem _ r h)
      (fun k m => ?_) x
    have hc : Continuous fun m : (stinespring F hD).V => leftVector F hD d k m :=
      Continuous.subtype_mk (leftAdjointable F hD k).val.continuous _
    refine state_closed F hD (C := fun m => leftVector F hD d k m ∈ S.topologicalClosure)
      (hC.preimage hc) (fun p => ?_) m
    let L : (stinespring F hD).V →ₗ[ℂ] (essentialModule F hD).V :=
      { toFun := fun m => leftVector F hD d k m
        map_add' := fun m n => inclusionE_injective F hD
          (map_add (leftAdjointable F hD k).val m n)
        map_smul' := fun r m => inclusionE_injective F hD
          (map_smul (leftAdjointable F hD k).val r m) }
    have hp : state F hD p = baseIsometry F hD p.1 +
        ∑ h ∈ p.2.support, (leftAdjointable F hD h).val (baseIsometry F hD (p.2 h)) := by
      have h1 : p = (p.1, 0) + ∑ h ∈ p.2.support, leftMap h (p.2 h, 0) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_add, Prod.fst_sum]
          exact (add_zero _).symm.trans (congrArg _ Finset.sum_const_zero.symm)
        · rw [Prod.snd_add, Prod.snd_sum]
          have h2 (h : CrossedElement P) : (leftMap h (p.2 h, 0)).2 =
              Finsupp.single h (p.2 h) := by
            rw [leftMap_apply]
            change Finsupp.single h (p.2 h) + Finsupp.mapDomain h.mul 0 = _
            rw [Finsupp.mapDomain_zero, add_zero]
          simp only [h2]
          exact (p.2.sum_single).symm.trans (zero_add _).symm
      conv_lhs => rw [h1]
      rw [state_add]
      congr 1
      have h3 : state F hD (∑ h ∈ p.2.support, leftMap h (p.2 h, 0)) =
          ∑ h ∈ p.2.support, state F hD (leftMap h (p.2 h, 0)) :=
        map_sum (stinespringData F hD).embed _ _
      rw [h3]
      refine Finset.sum_congr rfl fun h _ => ?_
      exact (leftValue_state F hD h (p.2 h, 0)).symm
    change L (state F hD p) ∈ S.topologicalClosure
    rw [hp, map_add, map_sum]
    refine add_mem ?_ (sum_mem fun h _ => ?_)
    · have h2 : Tendsto (fun N => leftVector F hD d (k.mul ⟨1, d.unit N⟩)
          (baseIsometry F hD p.1)) atTop (𝓝 (L (baseIsometry F hD p.1))) := by
        change Tendsto _ atTop (𝓝 (leftVector F hD d k (baseIsometry F hD p.1)))
        refine tendsto_subtype_rng.mpr ?_
        have h3 : Tendsto (fun N => (leftAdjointable F hD
            ⟨k.group, k.value * P.obj.alg.action k.group (d.unit N)⟩).val
              (baseIsometry F hD p.1)) atTop
            (𝓝 ((leftAdjointable F hD k).val (baseIsometry F hD p.1))) :=
          ((continuous_leftValue_value F hD k.group _).tendsto _).comp
            (d.tendsto_translate_right k.group k.value)
        refine h3.congr fun N => ?_
        change _ = (leftAdjointable F hD (k.mul ⟨1, d.unit N⟩)).val (baseIsometry F hD p.1)
        congr 3
        unfold CrossedElement.mul
        rw [mul_one]
      exact hC.mem_of_tendsto h2 (Eventually.of_forall fun N => hbasic _ _ _)
    · have h1 : L ((leftAdjointable F hD h).val (baseIsometry F hD (p.2 h))) =
          leftVector F hD d (k.mul h) (baseIsometry F hD (p.2 h)) := by
        refine inclusionE_injective F hD ?_
        change (leftAdjointable F hD k * leftAdjointable F hD h).val _ = _
        rw [leftAdjointable_mul]
        rfl
      rw [h1]
      exact hbasic _ _ _
  have h : IsSeparable (univ : Set (essentialModule F hD).V) :=
    hS.mono fun x _ => hmem x
  exact isSeparable_univ_iff.mp h

end Bost.Amenable.HigsonKasparov.ProperExtension
