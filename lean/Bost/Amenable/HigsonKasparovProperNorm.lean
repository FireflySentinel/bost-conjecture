module

public import Bost.Amenable.HigsonKasparovProperSeparable
public import Bost.Amenable.HigsonKasparovActionContinuity
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Bost.Analytic.HilbertModuleCompactSeparable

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
local notation "M" => essentialEquivariant F hD d

local instance normOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance normStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [SecondCountableTopology G] in
omit [IsTopologicalGroup G] in
theorem translate_properAdjointable (g : G) :
    (essentialEquivariant F hD d).translate g (properAdjointable F hD d 1) =
      properAdjointable F hD d g := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change translation F hD d g
    (properOperator F hD d 1 (translation F hD d g⁻¹ x)) = properOperator F hD d g x
  exact translation_proper F hD d g x

omit [SecondCountableTopology G] in
omit [IsTopologicalGroup G] in
theorem translate_repE (g : G) (a : A) :
    (essentialEquivariant F hD d).translate g (repE F hD a) =
      repE F hD (P.obj.alg.action g a) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change translation F hD d g (repValue F hD a (translation F hD d g⁻¹ x)) =
    repValue F hD (P.obj.alg.action g a) x
  refine (translation_rep_value F hD d g a _).trans ?_
  exact congrArg (repValue F hD (P.obj.alg.action g a))
    ((translationEquiv F hD d g).apply_symm_apply x)

omit [SecondCountableTopology G] in
omit [IsTopologicalGroup G] in
theorem norm_properAdjointable_le (g : G) : ‖properAdjointable F hD d g‖ ≤ 1 := by
  change ‖properOperator F hD d g‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine le_of_tendsto' (tendsto_properOperator F hD d g x).norm fun N => ?_
  refine ((compression F hD d g N).val.le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_right (norm_compression_le F hD d g N) (norm_nonneg _)).trans_eq
    (one_mul _)

omit [SecondCountableTopology G] in
include hF in
theorem continuous_translation_inv [E.StronglyContinuous] (x : (essentialModule F hD).V) :
    Continuous fun g : G => translation F hD d g⁻¹ x :=
  (continuous_translation F hD d hF x).comp continuous_inv

omit [SecondCountableTopology G] in
include hF in
theorem continuous_translation_path [E.StronglyContinuous]
    {y : G → (essentialModule F hD).V} (hy : Continuous y) :
    Continuous fun g : G => translation F hD d g (y g) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun g : G => ‖y g - y g₀‖ +
      ‖translation F hD d g (y g₀) - translation F hD d g₀ (y g₀)‖) (𝓝 g₀) (𝓝 (0 + 0)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (hy.tendsto g₀)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp
        ((continuous_translation F hD d hF (y g₀)).tendsto g₀))
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (translation F hD d g (y g₀)) _).trans
    (add_le_add ?_ le_rfl)
  have h2 : translation F hD d g (y g) - translation F hD d g (y g₀) =
      translation F hD d g (y g - y g₀) :=
    (map_sub (translationEquiv F hD d g) _ _).symm
  rw [h2, norm_translation]

omit [SecondCountableTopology G] in
include hF in
theorem continuous_proper_apply [E.StronglyContinuous] (x : (essentialModule F hD).V) :
    Continuous fun g : G => properOperator F hD d g x := by
  have h : Continuous fun g : G => translation F hD d g
      (properOperator F hD d 1 (translation F hD d g⁻¹ x)) :=
    continuous_translation_path F hD d hF
      ((properOperator F hD d 1).continuous.comp (continuous_translation_inv F hD d hF x))
  exact h.congr fun g => translation_proper F hD d g x

variable [LocallyCompactSpace G] (τ : ExtensionLift P E)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart E)

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
omit [IsTopologicalGroup G] in
theorem translate_sub_translate (g : G)
    (T S : (essentialEquivariant F hD d).hilbert.adjointable) :
    ‖(essentialEquivariant F hD d).translate g T -
        (essentialEquivariant F hD d).translate g S‖ = ‖T - S‖ := by
  have h : (essentialEquivariant F hD d).translate g T -
        (essentialEquivariant F hD d).translate g S =
      (essentialEquivariant F hD d).translate g (T - S) := by
    refine Subtype.ext ?_
    exact (map_sub ((essentialEquivariant F hD d).translateMap g) T.val S.val).symm
  rw [h]
  exact (essentialEquivariant F hD d).norm_translateMap_apply g (T - S).val

def repM (b : A) : (essentialEquivariant F hD d).hilbert.adjointable := repE F hD b

def properM (g : G) : (essentialEquivariant F hD d).hilbert.adjointable :=
  properAdjointable F hD d g

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
omit [IsTopologicalGroup G] in
theorem translate_repM_proper (g : G) (b : A) :
    (essentialEquivariant F hD d).translate g (repM F hD d b * properM F hD d 1) =
      repM F hD d (P.obj.alg.action g b) * properM F hD d g := by
  refine ((essentialEquivariant F hD d).adjointableTranslate_mul g _ _).trans ?_
  exact congrArg₂ (· * ·) (translate_repE F hD d g b) (translate_properAdjointable F hD d g)

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
omit [IsTopologicalGroup G] in
theorem norm_repM_proper_sub (b c : A) :
    ‖repM F hD d b * properM F hD d 1 - repM F hD d c * properM F hD d 1‖ ≤ ‖b - c‖ := by
  have h1 : repM F hD d (b - c) = repM F hD d b - repM F hD d c := map_sub (repE F hD) b c
  rw [← sub_mul, ← h1]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le (repE F hD) _)
    (norm_properAdjointable_le F hD d 1) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
include hF in
theorem continuous_defect_apply [E.StronglyContinuous] (b : A)
    (k : (essentialEquivariant F hD d).hilbert.adjointable) (y : (essentialModule F hD).V) :
    Continuous fun g : G => (repM F hD d (P.obj.alg.action g b) *
      (properM F hD d g - properM F hD d 1) - k).val y := by
  have hrep : Continuous (repE F hD) :=
    AddMonoidHomClass.continuous_of_bound (repE F hD) 1 fun y => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le (repE F hD) y
  have h2 : Continuous fun g : G => (repE F hD (P.obj.alg.action g b)).val :=
    continuous_subtype_val.comp (hrep.comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) b))
  have h1 : Continuous fun g : G => (repE F hD (P.obj.alg.action g b)).val
      (properOperator F hD d g y - properOperator F hD d 1 y) :=
    h2.clm_apply ((continuous_proper_apply F hD d hF y).sub continuous_const)
  exact h1.sub (continuous_const (y := k.val y))

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
include hF in
theorem lowerSemicontinuous_defect [E.StronglyContinuous] (b : A)
    (k : (essentialEquivariant F hD d).hilbert.adjointable) :
    LowerSemicontinuous fun g : G => ‖repM F hD d (P.obj.alg.action g b) *
      (properM F hD d g - properM F hD d 1) - k‖ := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun r => ?_
  set f := fun g : G => repM F hD d (P.obj.alg.action g b) *
    (properM F hD d g - properM F hD d 1) - k with hfdef
  change IsClosed ((fun g => ‖f g‖) ⁻¹' Iic r)
  rcases lt_or_ge r 0 with hr | hr
  · have he : (fun g => ‖f g‖) ⁻¹' Iic r = ∅ :=
      eq_empty_of_forall_notMem fun g hg => (lt_of_le_of_lt hg hr).not_ge (norm_nonneg _)
    rw [he]
    exact isClosed_empty
  have he : (fun g => ‖f g‖) ⁻¹' Iic r = ⋂ y, {g | ‖(f g).val y‖ ≤ r * ‖y‖} := by
    ext g
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h y => ((f g).val.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
      fun h => ContinuousLinearMap.opNorm_le_bound (f g).val hr h⟩
  rw [he]
  exact isClosed_iInter fun y =>
    isClosed_le (continuous_defect_apply F hD d hF b k y).norm continuous_const

include hF τ hL in
theorem tendsto_translate_repM [E.StronglyContinuous] [SeparableSpace E.hilbert.V] (b : A) :
    Tendsto (fun g : G => (essentialEquivariant F hD d).translate g
      (repM F hD d b * properM F hD d 1)) (𝓝 1) (𝓝 (repM F hD d b * properM F hD d 1)) := by
  have : SeparableSpace (essentialEquivariant F hD d).hilbert.V :=
    separable_essential F hD d hF
  have hK : IsSeparable ((essentialEquivariant F hD d).hilbert.compactIdeal :
      Set (essentialEquivariant F hD d).hilbert.adjointable) :=
    (essentialEquivariant F hD d).hilbert.compactIdeal_isSeparable
  have hdefect (g : G) : (essentialEquivariant F hD d).translate g
          (repM F hD d b * properM F hD d 1) -
        repM F hD d (P.obj.alg.action g b) * properM F hD d 1 =
      repM F hD d (P.obj.alg.action g b) * (properM F hD d g - properM F hD d 1) := by
    rw [translate_repM_proper, mul_sub]
  refine continuous_action_of_measurable_defect
    (fun g T => (essentialEquivariant F hD d).translate g T)
    (fun g h T => (essentialEquivariant F hD d).adjointableTranslate_assoc g h T)
    (fun T => (essentialEquivariant F hD d).adjointableTranslate_one T)
    (translate_sub_translate F hD d) (fun g c => P.obj.alg.action g c)
    (fun c => IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) c)
    P.obj.alg.action.one_apply (fun c => repM F hD d c * properM F hD d 1)
    (norm_repM_proper_sub F hD d) _ hK b (fun g => ?_) (fun k => ?_)
  · rw [hdefect]
    exact ((essentialEquivariant F hD d).hilbert.mem_compactIdeal _).mpr
      (translate_proper_compact F hD d τ hL g (P.obj.alg.action g b))
  simp only [hdefect]
  exact lowerSemicontinuous_defect F hD d hF b k

include hF τ hL in
theorem continuous_translate_defect [E.StronglyContinuous] [SeparableSpace E.hilbert.V] (a : A) :
    Continuous fun g : G => repM F hD d a *
      (properM F hD d g - properM F hD d 1) := by
  have h := continuous_twisted_action
    (fun g T => (essentialEquivariant F hD d).translate g T)
    (fun g h T => (essentialEquivariant F hD d).adjointableTranslate_assoc g h T)
    (translate_sub_translate F hD d) (fun g c => P.obj.alg.action g c)
    (fun c => IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) c)
    (fun c => repM F hD d c * properM F hD d 1) (norm_repM_proper_sub F hD d)
    (tendsto_translate_repM F hD d hF τ hL) a
  refine (h.sub (continuous_const (y := repM F hD d a * properM F hD d 1))).congr fun g => ?_
  have h1 : (essentialEquivariant F hD d).translate g
        (repM F hD d (P.obj.alg.action g⁻¹ a) * properM F hD d 1) =
      repM F hD d a * properM F hD d g := by
    rw [translate_repM_proper, ← P.obj.alg.action.mul_apply, mul_inv_cancel,
      P.obj.alg.action.one_apply]
  change (essentialEquivariant F hD d).translate g
      (repM F hD d (P.obj.alg.action g⁻¹ a) * properM F hD d 1) -
    repM F hD d a * properM F hD d 1 = _
  rw [h1, mul_sub]

end Bost.Amenable.HigsonKasparov.ProperExtension
