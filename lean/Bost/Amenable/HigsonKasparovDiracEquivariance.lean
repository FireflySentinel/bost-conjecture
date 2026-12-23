module

public import Bost.Amenable.HigsonKasparovDiracDefects
public import Bost.Amenable.HigsonKasparovActionContinuity
public import Bost.Amenable.HigsonKasparovProperAction

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (H1 : HilbertModule.{0, u, u} ℂ D.alg.carrier)
  (e : H1.V ≃ₗᵢ[ℂ] essential F hD)
  (d : Frame P)
  (her : ∀ (b : D.alg.carrier) (x : H1.V),
    modelInclusion F hD H1 e (H1.right b x) =
      (stinespring F hD).right b (modelInclusion F hD H1 e x))
  (τ : ExtensionLift P H.module)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart H.module)
  (act1 : G → H1.V ≃ₗᵢ[ℂ] H1.V)
  (hact : ∀ (g : G) (a : P.obj.alg.carrier) (y : H1.V) (m : (stinespring F hD).V),
    modelInclusion F hD H1 e y = (rep F hD a).val m →
      modelInclusion F hD H1 e (act1 g y) =
        (leftAdjointable F hD (move g ⟨1, a⟩)).val m)

local notation "A" => P.obj.alg.carrier

local instance equivarianceOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance equivarianceStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def conjugateMap (g : G) : (H.module.hilbert.V →L[ℂ] H1.V) →L[ℂ]
    (H.module.hilbert.V →L[ℂ] H1.V) :=
  (ContinuousLinearMap.compL ℂ H.module.hilbert.V H1.V H1.V
      (act1 g).toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ H.module.hilbert.V H.module.hilbert.V H1.V).flip
      (H.module.act g⁻¹).toLinearIsometry.toContinuousLinearMap)

omit [IsTopologicalGroup G] in
theorem conjugateMap_apply (g : G) (T : H.module.hilbert.V →L[ℂ] H1.V)
    (x : H.module.hilbert.V) :
    conjugateMap (H := H) H1 act1 g T x = act1 g (T (H.module.act g⁻¹ x)) := rfl

def columnOperator (Z : (stinespring F hD).adjointable)
    (hZ : ∀ m, Z.val m ∈ essential F hD) : H.module.hilbert.V →L[ℂ] H1.V :=
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Z.val.comp (baseIsometry F hD)).codRestrict (essential F hD) fun _ => hZ _)

omit [IsTopologicalGroup G] in
theorem columnOperator_value (Z : (stinespring F hD).adjointable)
    (hZ : ∀ m, Z.val m ∈ essential F hD) (x : H.module.hilbert.V) :
    modelInclusion F hD H1 e (columnOperator (H := H) F hD H1 e Z hZ x) =
      Z.val (baseIsometry F hD x) :=
  (modelInclusion_symm F hD H1 e _).trans rfl

include d her hL hact in
theorem source_equivariance_product (g : G) (c₁ c₂ : A) :
    conjugateMap (H := H) H1 act1 g (sourceMap F hD H1 e (c₁ * c₂)) -
        sourceMap F hD H1 e (P.obj.alg.action g (c₁ * c₂)) ∈
      H.module.hilbert.mixedCompactOperators H1 := by
  set a := P.obj.alg.action g c₁ with ha
  set b := P.obj.alg.action g c₂ with hb
  set l := leftAdjointable F hD ⟨g, b⟩ with hl
  set k : H.module.hilbert.adjointable :=
    H.module.normContinuousEndomorphism (F.map g b) -
      H.module.normContinuousEndomorphism (F.map 1 b) with hk
  have hkc : k.val ∈ H.module.hilbert.compactOperators := by
    have h1 (h : G) : (H.module.normContinuousEndomorphism (F.map h b - τ.lift b)).val ∈
        H.module.hilbert.compactOperators := hL h b
    have h2 (h : G) : H.module.normContinuousEndomorphism (F.map h b - τ.lift b) =
        H.module.normContinuousEndomorphism (F.map h b) - liftOperator τ b :=
      map_sub H.module.normContinuousEndomorphismsInclusion _ _
    have h3 : k = H.module.normContinuousEndomorphism (F.map g b - τ.lift b) -
        H.module.normContinuousEndomorphism (F.map 1 b - τ.lift b) := by
      rw [h2, h2, hk]
      abel
    rw [h3]
    exact sub_mem (h1 g) (h1 1)
  let J := (stinespring F hD).compactClosedStarIdeal
  let Cl := baseProjector F hD * l - l * baseProjector F hD
  let Ce := baseProjector F hD * rep F hD b - rep F hD b * baseProjector F hD
  have hCl : Cl ∈ J.ideal := commutator_left_compact F hD τ hL ⟨g, b⟩
  have hCe : Ce ∈ J.ideal := projectorCommutator_compact F hD τ hL b
  have hsand : sandwich F hD k ∈ J.ideal :=
    ((stinespring F hD).mem_compactIdeal _).mpr (sandwich_compact F hD hkc)
  let Z₁ := rep F hD a * (sandwich F hD k + Ce)
  let Z₂ := rep F hD a * Cl
  have hZ₁ (m : (stinespring F hD).V) : Z₁.val m ∈ essential F hD := rep_mem F hD a _
  have hZ₂ (m : (stinespring F hD).V) : Z₂.val m ∈ essential F hD := rep_mem F hD a _
  have h₁ : columnOperator (H := H) F hD H1 e Z₁ hZ₁ ∈
      H.module.hilbert.mixedCompactOperators H1 :=
    mem_mixed_of_approximable F hD H1 e d her Z₁
      (approximable_rep_mul F hD d a (J.ideal.add_mem hsand hCe)) _
      (columnOperator_value F hD H1 e Z₁ hZ₁)
  have h₂ : columnOperator (H := H) F hD H1 e Z₂ hZ₂ ∈
      H.module.hilbert.mixedCompactOperators H1 :=
    mem_mixed_of_approximable F hD H1 e d her Z₂ (approximable_rep_mul F hD d a hCl) _
      (columnOperator_value F hD H1 e Z₂ hZ₂)
  have h₃ := Join.mixed_comp_adjointable H.module.hilbert H1 _ h₂
    (actionOperator (E := H.module) hD g⁻¹)
  refine (congrArg (· ∈ H.module.hilbert.mixedCompactOperators H1)
    (ContinuousLinearMap.ext fun x => modelInclusion_injective F hD H1 e ?_)).mp (sub_mem h₁ h₃)
  set z := H.module.act g⁻¹ x with hz
  have hmove : move g (⟨1, c₁ * c₂⟩ : CrossedElement P) =
      (⟨1, a⟩ : CrossedElement P).mul ⟨g, b⟩ := by
    unfold move CrossedElement.mul
    simp only [mul_one, one_mul, P.obj.alg.action.one_apply, map_mul, ← ha, ← hb]
  have hS : modelInclusion F hD H1 e (act1 g (sourceMap F hD H1 e (c₁ * c₂) z)) =
      (rep F hD a).val (l.val (baseIsometry F hD z)) := by
    have h := hact g (c₁ * c₂) (sourceMap F hD H1 e (c₁ * c₂) z) (baseIsometry F hD z)
      (modelInclusion_sourceMap F hD H1 e (c₁ * c₂) z)
    rw [hmove, ← leftAdjointable_mul] at h
    exact h
  have hT : modelInclusion F hD H1 e (sourceMap F hD H1 e (P.obj.alg.action g (c₁ * c₂)) x) =
      (rep F hD a).val ((rep F hD b).val (baseIsometry F hD x)) := by
    refine (modelInclusion_sourceMap F hD H1 e _ x).trans ?_
    rw [map_mul, ← ha, ← hb, map_mul]
    rfl
  have hq (w : H.module.hilbert.V) : (baseProjector F hD).val (baseIsometry F hD w) =
      baseIsometry F hD w := by
    rw [baseProjector_apply, baseProjection_base]
  have hQl : (baseProjector F hD).val (l.val (baseIsometry F hD z)) =
      baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map g b)).val x) := by
    rw [baseProjector_apply]
    refine congrArg (baseIsometry F hD) ?_
    refine (baseProjection_left F hD ⟨g, b⟩ z).trans ?_
    change (H.module.normContinuousEndomorphism (F.map g b)).val (H.module.act g z) = _
    rw [hz, ← H.module.act_mul, mul_inv_cancel, H.module.act_one]
  have hQr : (baseProjector F hD).val ((rep F hD b).val (baseIsometry F hD x)) =
      baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map 1 b)).val x) := by
    rw [baseProjector_apply]
    refine congrArg (baseIsometry F hD) ?_
    exact (baseProjection_left F hD ⟨1, b⟩ x).trans
      (congrArg (fun T : H.module.hilbert.adjointable => T.val x) (crossedValue_unit F hD b))
  have hsw : (sandwich F hD k).val (baseIsometry F hD x) =
      baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map g b)).val x) -
        baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map 1 b)).val x) := by
    change baseIsometry F hD (k.val (baseProjection F hD (baseIsometry F hD x))) = _
    rw [baseProjection_base, ← map_sub]
    rfl
  have hCex : Ce.val (baseIsometry F hD x) =
      baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map 1 b)).val x) -
        (rep F hD b).val (baseIsometry F hD x) := by
    change (baseProjector F hD).val ((rep F hD b).val (baseIsometry F hD x)) -
      (rep F hD b).val ((baseProjector F hD).val (baseIsometry F hD x)) = _
    rw [hQr, hq]
  have hClz : Cl.val (baseIsometry F hD z) =
      baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map g b)).val x) -
        l.val (baseIsometry F hD z) := by
    change (baseProjector F hD).val (l.val (baseIsometry F hD z)) -
      l.val ((baseProjector F hD).val (baseIsometry F hD z)) = _
    rw [hQl, hq]
  have hleft : modelInclusion F hD H1 e
        (columnOperator (H := H) F hD H1 e Z₁ hZ₁ x -
          columnOperator (H := H) F hD H1 e Z₂ hZ₂ z) =
      (rep F hD a).val (((sandwich F hD k).val (baseIsometry F hD x) +
        Ce.val (baseIsometry F hD x)) - Cl.val (baseIsometry F hD z)) := by
    rw [map_sub, columnOperator_value, columnOperator_value, map_sub]
    rfl
  have hright : modelInclusion F hD H1 e (act1 g (sourceMap F hD H1 e (c₁ * c₂) z) -
        sourceMap F hD H1 e (P.obj.alg.action g (c₁ * c₂)) x) =
      (rep F hD a).val (l.val (baseIsometry F hD z) -
        (rep F hD b).val (baseIsometry F hD x)) := by
    rw [map_sub, hS, hT, map_sub]
  refine hleft.trans (Eq.trans (congrArg (rep F hD a).val ?_) hright.symm)
  rw [hsw, hCex, hClz]
  abel

include d her hL hact in
theorem source_equivariance (g : G) (a : A) :
    conjugateMap (H := H) H1 act1 g (sourceMap F hD H1 e a) -
        sourceMap F hD H1 e (P.obj.alg.action g a) ∈
      H.module.hilbert.mixedCompactOperators H1 := by
  have hc : Continuous fun a : A => conjugateMap (H := H) H1 act1 g (sourceMap F hD H1 e a) -
      sourceMap F hD H1 e (P.obj.alg.action g a) :=
    ((conjugateMap (H := H) H1 act1 g).continuous.comp (sourceMap F hD H1 e).continuous).sub
      ((sourceMap F hD H1 e).continuous.comp
        (AddMonoidHomClass.continuous_of_bound (P.obj.alg.action g) 1 fun b => by
          rw [P.obj.alg.action.norm_apply, one_mul]))
  refine (show IsClosed (H.module.hilbert.mixedCompactOperators H1 :
      Set (H.module.hilbert.V →L[ℂ] H1.V)) from
    Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      ((hc.tendsto a).comp (d.tendsto a)) (Eventually.of_forall fun N => ?_)
  exact source_equivariance_product F hD H1 e d her τ hL act1 hact g (d.unit N) a

include d her hL hact in
theorem continuous_conjugate_source [LocallyCompactSpace G] [SecondCountableTopology G]
    [SeparableSpace H1.V]
    (hmul : ∀ (g h : G) (y : H1.V), act1 (g * h) y = act1 g (act1 h y))
    (hone : ∀ y : H1.V, act1 1 y = y) (hcont : ∀ y : H1.V, Continuous fun g => act1 g y)
    (a : A) : Continuous fun g : G => conjugateMap (H := H) H1 act1 g
      (sourceMap F hD H1 e a) := by
  have : P.obj.alg.action.StronglyContinuous := P.obj.continuous
  have : H.module.StronglyContinuous := H.continuous
  let ρ (g : G) (T : H.module.hilbert.V →L[ℂ] H1.V) := conjugateMap (H := H) H1 act1 g T
  have hρmul (g h : G) (T : H.module.hilbert.V →L[ℂ] H1.V) : ρ (g * h) T = ρ g (ρ h T) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change act1 (g * h) (T (H.module.act (g * h)⁻¹ x)) =
      act1 g (act1 h (T (H.module.act h⁻¹ (H.module.act g⁻¹ x))))
    rw [hmul, mul_inv_rev, H.module.act_mul]
  have hρone (T : H.module.hilbert.V →L[ℂ] H1.V) : ρ 1 T = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    change act1 1 (T (H.module.act 1⁻¹ x)) = T x
    rw [hone, inv_one, H.module.act_one]
  have hρle (g : G) (T : H.module.hilbert.V →L[ℂ] H1.V) : ‖ρ g T‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
    change ‖act1 g (T (H.module.act g⁻¹ x))‖ ≤ ‖T‖ * ‖x‖
    rw [(act1 g).norm_map]
    exact (T.le_opNorm _).trans_eq (congrArg (‖T‖ * ·) ((H.module.act g⁻¹).norm_map x))
  have hρiso (g : G) (T S : H.module.hilbert.V →L[ℂ] H1.V) : ‖ρ g T - ρ g S‖ = ‖T - S‖ := by
    have h1 (R : H.module.hilbert.V →L[ℂ] H1.V) : ‖ρ g R‖ = ‖R‖ := by
      refine le_antisymm (hρle g R) ?_
      have h := hρle g⁻¹ (ρ g R)
      rwa [← hρmul, inv_mul_cancel, hρone] at h
    have h2 : ρ g T - ρ g S = ρ g (T - S) := (map_sub (conjugateMap (H := H) H1 act1 g) T S).symm
    rw [h2, h1]
  have hα (b : A) : Continuous fun g : G => P.obj.alg.action g b :=
    Bost.IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) b
  have hx (b c : A) : ‖sourceMap F hD H1 e b - sourceMap F hD H1 e c‖ ≤ ‖b - c‖ := by
    rw [← map_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    rw [← norm_modelInclusion F hD H1 e]
    have h : modelInclusion F hD H1 e (sourceMap F hD H1 e (b - c) w) =
        (rep F hD (b - c)).val (baseIsometry F hD w) :=
      modelInclusion_sourceMap F hD H1 e (b - c) w
    rw [h]
    exact ((rep F hD (b - c)).val.le_opNorm _).trans
      (mul_le_mul (norm_rep_le F hD _) (norm_state_inclusion F hD w).le (norm_nonneg _)
        (norm_nonneg _))
  have h0 (b : A) : Tendsto (fun g => ρ g (sourceMap F hD H1 e b)) (𝓝 1)
      (𝓝 (sourceMap F hD H1 e b)) := by
    refine continuous_action_of_measurable_defect ρ hρmul hρone hρiso
      (fun g b => P.obj.alg.action g b) hα (fun b => P.obj.alg.action.one_apply b)
      (fun b => sourceMap F hD H1 e b) hx
      (H.module.hilbert.mixedCompactOperators H1 : Set (H.module.hilbert.V →L[ℂ] H1.V))
      (Join.isSeparable_mixedCompact H.module.hilbert H1) b
      (fun g => source_equivariance F hD H1 e d her τ hL act1 hact g b) (fun k => ?_)
    refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun r => ?_
    set f := fun g : G => ρ g (sourceMap F hD H1 e b) -
      sourceMap F hD H1 e (P.obj.alg.action g b) - k with hf
    have hfx (x : H.module.hilbert.V) : Continuous fun g : G => f g x := by
      have h1 : Continuous fun g : G =>
          act1 g (sourceMap F hD H1 e b (H.module.act g⁻¹ x)) := by
        have h2 : Continuous fun g : G =>
            sourceMap F hD H1 e b (H.module.act g⁻¹ x) :=
          (sourceMap F hD H1 e b).continuous.comp
            ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit
              (E := H.module) x).comp continuous_inv)
        refine continuous_iff_continuousAt.mpr fun g₀ => ?_
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        set y := fun g : G => sourceMap F hD H1 e b (H.module.act g⁻¹ x) with hy
        have h3 : Tendsto (fun g => ‖y g - y g₀‖ + ‖act1 g (y g₀) - act1 g₀ (y g₀)‖)
            (𝓝 g₀) (𝓝 0) := by
          have h4 := (tendsto_iff_norm_sub_tendsto_zero.mp (h2.tendsto g₀)).add
            (tendsto_iff_norm_sub_tendsto_zero.mp ((hcont (y g₀)).tendsto g₀))
          rwa [add_zero] at h4
        refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h3
        refine (norm_sub_le_norm_sub_add_norm_sub _ (act1 g (y g₀)) _).trans
          (add_le_add (le_of_eq ?_) le_rfl)
        rw [← map_sub, (act1 g).norm_map]
      have h5 : Continuous fun g : G => sourceMap F hD H1 e (P.obj.alg.action g b) x :=
        ((sourceMap F hD H1 e).continuous.comp (hα b)).clm_apply continuous_const
      exact (h1.sub h5).sub continuous_const
    have h6 : (fun g => ‖f g‖) ⁻¹' Iic r = if 0 ≤ r then
        ⋂ x : H.module.hilbert.V, {g | ‖f g x‖ ≤ r * ‖x‖} else ∅ := by
      split_ifs with hr
      · ext g
        simp only [mem_preimage, mem_Iic, mem_iInter]
        exact ⟨fun h x => ((f g).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right h (norm_nonneg x)),
          fun h => ContinuousLinearMap.opNorm_le_bound _ hr h⟩
      · ext g
        exact ⟨fun h => absurd ((norm_nonneg (f g)).trans h) hr, fun h => h.elim⟩
    rw [h6]
    split_ifs
    · exact isClosed_iInter fun x => isClosed_le (hfx x).norm continuous_const
    · exact isClosed_empty
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have h2 : Continuous fun g : G => g₀⁻¹ * g := continuous_const.mul continuous_id
    have h3 := h2.tendsto g₀
    rwa [inv_mul_cancel] at h3
  refine (tendsto_iff_norm_sub_tendsto_zero.mp ((h0 a).comp h1)).congr fun g => ?_
  change ‖ρ (g₀⁻¹ * g) (sourceMap F hD H1 e a) - sourceMap F hD H1 e a‖ =
    ‖ρ g (sourceMap F hD H1 e a) - ρ g₀ (sourceMap F hD H1 e a)‖
  rw [← hρiso g₀, ← hρmul, mul_inv_cancel_left]

end Bost.Amenable.HigsonKasparov.ProperExtension
