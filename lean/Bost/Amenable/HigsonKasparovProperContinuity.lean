module

public import Bost.Amenable.HigsonKasparovProperCoefficient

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
  (d : Frame P) (hF : ∀ a, Continuous fun g => F.map g a)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier

local instance continuityOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance continuityStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem norm_translation_sub_sq (g g₀ : G) (x : (essentialModule F hD).V) :
    ‖translation F hD d g x - translation F hD d g₀ x‖ ^ 2 ≤
      ‖(essentialModule F hD).inner x x -
          (essentialModule F hD).inner x (translation F hD d (g⁻¹ * g₀) x)‖ +
        ‖(essentialModule F hD).inner x x -
          (essentialModule F hD).inner x (translation F hD d (g⁻¹ * g₀) x)‖ := by
  set h := g⁻¹ * g₀ with hh
  have h1 : ‖translation F hD d g x - translation F hD d g₀ x‖ =
      ‖x - translation F hD d h x‖ := by
    rw [← norm_translation F hD d g (x - translation F hD d h x)]
    congr 1
    have h2 : translation F hD d g (x - translation F hD d h x) =
        translation F hD d g x - translation F hD d g (translation F hD d h x) :=
      map_sub (translationEquiv F hD d g) _ _
    rw [h2, translation_translation, hh, mul_inv_cancel_left]
  set y := translation F hD d h x with hy
  have hyy : (essentialModule F hD).inner y y = (essentialModule F hD).inner x x :=
    inner_translation F hD d h x x
  have hsub (u w z : (essentialModule F hD).V) : (essentialModule F hD).inner u (w - z) =
      (essentialModule F hD).inner u w - (essentialModule F hD).inner u z :=
    map_sub ((essentialModule F hD).innerLinear u) w z
  have hl (u w z : (essentialModule F hD).V) : (essentialModule F hD).inner (u - w) z =
      (essentialModule F hD).inner u z - (essentialModule F hD).inner w z := by
    rw [← (essentialModule F hD).inner_star, hsub, star_sub, (essentialModule F hD).inner_star,
      (essentialModule F hD).inner_star]
  have he : (essentialModule F hD).inner (x - y) (x - y) =
      ((essentialModule F hD).inner x x - (essentialModule F hD).inner x y) +
        star ((essentialModule F hD).inner x x - (essentialModule F hD).inner x y) := by
    rw [hl, hsub, hsub, hyy, star_sub, (essentialModule F hD).inner_star,
      (essentialModule F hD).inner_star]
    abel
  rw [h1, ← (essentialModule F hD).inner_norm, he]
  exact (norm_add_le _ _).trans_eq (by rw [norm_star])

include hF in
theorem continuous_translation [E.StronglyContinuous] (x : (essentialModule F hD).V) :
    Continuous fun g : G => translation F hD d g x := by
  have hclosed : IsClosed {x : (essentialModule F hD).V |
      Continuous fun g : G => translation F hD d g x} := by
    refine isClosed_of_closure_subset fun y hy => ?_
    refine continuous_iff_continuousAt.mpr fun g₀ => Metric.continuousAt_iff'.mpr fun ε hε => ?_
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 3) (by positivity)
    have hz' : Continuous fun g => translation F hD d g z := hz
    filter_upwards [Metric.continuousAt_iff'.mp (hz'.continuousAt (x := g₀)) (ε / 3)
      (by positivity)] with g hg
    have hiso (k : G) : dist (translation F hD d k y) (translation F hD d k z) = dist y z :=
      (translationEquiv F hD d k).dist_map y z
    have h := dist_triangle4 (translation F hD d g y) (translation F hD d g z)
      (translation F hD d g₀ z) (translation F hD d g₀ y)
    rw [hiso, dist_comm (translation F hD d g₀ z), hiso] at h
    linarith
  refine span_leftVector F hD d (C := fun x => Continuous fun g : G => translation F hD d g x)
    hclosed ?_ ?_ ?_ (fun k m => ?_) x
  · have h : (fun g : G => translation F hD d g 0) = fun _ => 0 :=
      funext fun g => map_zero (translationEquiv F hD d g)
    rw [h]
    exact continuous_const
  · intro x y hx hy
    simp only [translation_add]
    exact hx.add hy
  · intro r x hx
    simp only [translation_smul]
    exact hx.const_smul r
  have hgen (a : A) (p : E.hilbert.V × Algebraic (E := E) P) :
      Continuous fun g => translation F hD d g (leftVector F hD d ⟨1, a⟩ (state F hD p)) := by
    set x := leftVector F hD d ⟨1, a⟩ (state F hD p) with hx
    refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun g : G => ‖(essentialModule F hD).inner x x -
        (essentialModule F hD).inner x (translation F hD d (g⁻¹ * g₀) x)‖) (𝓝 g₀) (𝓝 0) := by
      have h2 := (continuous_translation_coefficient F hD d hF a p).tendsto (1 : G)
      rw [translation_one] at h2
      have h3 : Tendsto (fun g : G => g⁻¹ * g₀) (𝓝 g₀) (𝓝 1) := by
        have hc : Continuous fun g : G => g⁻¹ * g₀ := continuous_inv.mul continuous_const
        have he : g₀⁻¹ * g₀ = 1 := inv_mul_cancel g₀
        exact he ▸ hc.tendsto g₀
      have h4 := (tendsto_const_nhds (x := (essentialModule F hD).inner x x)).sub (h2.comp h3)
      rw [sub_self] at h4
      simpa only [norm_zero, Function.comp_def, hx] using h4.norm
    have h5 := (h1.add h1).sqrt
    rw [add_zero, Real.sqrt_zero] at h5
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h5
    exact Real.le_sqrt_of_sq_le (norm_translation_sub_sq F hD d g g₀ x)
  have hm : ∀ (a : A) (m : (stinespring F hD).V),
      Continuous fun g => translation F hD d g (leftVector F hD d ⟨1, a⟩ m) := by
    intro a m
    have hc : Continuous fun m : (stinespring F hD).V => leftVector F hD d ⟨1, a⟩ m :=
      Continuous.subtype_mk (rep F hD a).val.continuous _
    exact state_closed F hD (C := fun m => Continuous fun g =>
      translation F hD d g (leftVector F hD d ⟨1, a⟩ m)) (hclosed.preimage hc) (hgen a) m
  have hk : Tendsto (fun N => leftVector F hD d ⟨1, d.unit N⟩
      ((leftAdjointable F hD k).val m)) atTop (𝓝 (leftVector F hD d k m)) := by
    refine tendsto_subtype_rng.mpr ?_
    have h1 : Tendsto (fun N => (leftAdjointable F hD ⟨k.group, d.unit N * k.value⟩).val m) atTop
        (𝓝 ((leftAdjointable F hD k).val m)) :=
      ((continuous_leftValue_value F hD k.group m).tendsto _).comp (d.tendsto_left k.value)
    refine h1.congr fun N => ?_
    change _ = (rep F hD (d.unit N) * leftAdjointable F hD k).val m
    rw [rep_eq, leftAdjointable_mul]
    congr 3
    unfold CrossedElement.mul
    rw [P.obj.alg.action.one_apply, one_mul]
  exact hclosed.mem_of_tendsto hk (Eventually.of_forall fun N => hm _ _)

end Bost.Amenable.HigsonKasparov.ProperExtension
