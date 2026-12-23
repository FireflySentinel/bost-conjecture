module

public import Bost.KK.External.CoefficientQuotient
public import Bost.LocallyCompact.KasparovUnitization
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.CoefficientQuotient

universe u v w

variable {B : Type u} {C : Type v} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C] (ψ : B →⋆ₙₐ[ℂ] C) (hs : Function.Surjective ψ)
  {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (E : EquivariantHilbertModule.{w} β) (he : ∀ g b, ψ (β g b) = γ g (ψ b))


local notation "M" => E.hilbert
local notation "P" => preHilbert (M) ψ hs
local notation "W" => hilb (M) ψ hs
local notation "ev" => evaluation (M) ψ hs

include he

omit [TopologicalSpace G] in
theorem act_pair_norm (g : G) (x : (M).V) : ‖(P).pair (E.act g x) (E.act g x)‖ = ‖(P).pair x x‖ := by
  change ‖ψ ((M).inner (E.act g x) (E.act g x))‖ = ‖ψ ((M).inner x x)‖
  rw [E.act_inner,he,γ.norm_apply]

def actMap (g : G) : (W).V →L[ℂ] (W).V :=
  (P).extend (P) (E.act g).toLinearMap 1 zero_le_one fun x => by
    rw [one_pow,one_mul]
    exact (act_pair_norm ψ hs E he g x).le

omit [TopologicalSpace G] in
@[simp] theorem actMap_eval (g : G) (x : (M).V) : actMap ψ hs E he g (ev x) = ev (E.act g x) :=
  (P).extend_embed (P) _ _ _ _ x

omit [TopologicalSpace G] in
theorem actMap_mul (g h : G) : actMap ψ hs E he (g*h) = (actMap ψ hs E he g).comp (actMap ψ hs E he h) :=
  operator_ext M ψ hs fun x => by rw [comp_apply,actMap_eval,actMap_eval,actMap_eval,E.act_mul]

omit [TopologicalSpace G] in
theorem actMap_one : actMap ψ hs E he 1 = ContinuousLinearMap.id ℂ _ :=
  operator_ext M ψ hs fun x => by rw [actMap_eval,E.act_one,ContinuousLinearMap.id_apply]

omit [TopologicalSpace G] in
theorem norm_actMap (g : G) (x : (W).V) : ‖actMap ψ hs E he g x‖ = ‖x‖ := by
  refine (dense_evaluation M ψ hs).induction_on x (isClosed_eq (actMap ψ hs E he g).continuous.norm continuous_norm) fun y => ?_
  rw [actMap_eval]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [← (W).inner_norm,← (W).inner_norm,evaluation_inner,evaluation_inner,E.act_inner,he,γ.norm_apply]

def act (g : G) : (W).V ≃ₗᵢ[ℂ] (W).V where
  toLinearEquiv := LinearEquiv.ofLinearMap (actMap ψ hs E he g).toLinearMap (actMap ψ hs E he g⁻¹).toLinearMap
    (LinearMap.ext fun x => by change (actMap ψ hs E he g).comp (actMap ψ hs E he g⁻¹) x = x; rw [← actMap_mul,mul_inv_cancel,actMap_one]; rfl)
    (LinearMap.ext fun x => by change (actMap ψ hs E he g⁻¹).comp (actMap ψ hs E he g) x = x; rw [← actMap_mul,inv_mul_cancel,actMap_one]; rfl)
  norm_map' := norm_actMap ψ hs E he g

omit [TopologicalSpace G] in
theorem act_eval (g : G) (x : (M).V) : act ψ hs E he g (ev x) = ev (E.act g x) := actMap_eval ψ hs E he g x

abbrev equivariant : EquivariantHilbertModule.{w} γ where
  hilbert := W
  act := act ψ hs E he
  act_one x := by change actMap ψ hs E he 1 x = x; rw [actMap_one]; rfl
  act_mul g h x := by change actMap ψ hs E he (g*h) x = actMap ψ hs E he g (actMap ψ hs E he h x); rw [actMap_mul]; rfl
  act_right g x b := by
    refine (dense_evaluation M ψ hs).induction_on x
      (isClosed_eq ((act ψ hs E he g).continuous.comp ((W).right b).continuous)
        (((W).right (γ g b)).continuous.comp (act ψ hs E he g).continuous)) fun y => ?_
    obtain ⟨a,rfl⟩ := hs b
    rw [← evaluation_right,act_eval,act_eval,E.act_right,evaluation_right,he]
  act_inner g x y := by
    refine (dense_evaluation M ψ hs).induction_on₂ (isClosed_eq
      ((W).continuous_pairing.comp (((act ψ hs E he g).continuous.comp continuous_fst).prodMk
        ((act ψ hs E he g).continuous.comp continuous_snd)))
      ((γ.isometry g).continuous.comp (W).continuous_pairing)) (fun u v => ?_) x y
    rw [act_eval,act_eval,evaluation_inner,evaluation_inner,E.act_inner,he]

omit [TopologicalSpace G] in
theorem quotient_translate (g : G) (T : (M).adjointable) :
    (equivariant ψ hs E he).translate g (operatorHom M ψ hs T) = operatorHom M ψ hs (E.translate g T) := by
  apply Subtype.ext
  apply operator_ext M ψ hs
  intro x
  change act ψ hs E he g ((operator M ψ hs T).val (act ψ hs E he g⁻¹ (ev x))) = (operator M ψ hs (E.translate g T)).val (ev x)
  rw [act_eval,operator_apply,act_eval,operator_apply,E.translate_val,E.translateMap_apply]

theorem continuous_act (hE : E.StronglyContinuous) (x : (W).V) : Continuous fun g => act ψ hs E he g x := by
  apply continuous_of_dense_isometric (fun g => act ψ hs E he g) (fun g => (act ψ hs E he g).isometry)
    (dense_evaluation M ψ hs) _ x
  rintro _ ⟨y,rfl⟩
  exact ((ev).continuous.comp (hE.continuous_orbit y)).congr (fun g => (act_eval ψ hs E he g y).symm)

omit he in
theorem countablyGenerated (J : HilbertModule.{0,u,w} ℂ B) [SeparableSpace B] (hJ : J.CountablyGenerated) : (hilb J ψ hs).CountablyGenerated := by
  have := J.separableSpace_of_countablyGenerated hJ
  have := (dense_evaluation J ψ hs).separableSpace (evaluation J ψ hs).continuous
  exact (hilb J ψ hs).countablyGenerated_of_separableSpace

variable [SeparableSpace B] (c : ContinuousKasparovCycle.{_,0,_,_,w} α β)

local notation "Mc" => c.E.hilbert
local notation "Jc" => equivariant ψ hs c.E he
local notation "Fc" => operatorHom Mc ψ hs

omit [SeparableSpace B] in
theorem quotientCycle_defect (g : G) (a : A) :
    Fc ((c.E.translate g c.operator - c.operator) * c.toKasparovCycle.adjointableRepresentation a) =
      ((Jc).translate g (Fc c.operator) - Fc c.operator) * Fc (c.toKasparovCycle.adjointableRepresentation a) := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T := c.E.translate g c.operator
  calc
    Fc ((T-c.operator)*R) = Fc (T-c.operator)*Fc R := map_mul Fc _ _
    _ = (Fc T-Fc c.operator)*Fc R := congrArg (·*Fc R) (map_sub Fc T c.operator)
    _ = _ := congrArg (fun V => (V-Fc c.operator)*Fc R) (quotient_translate ψ hs c.E he g c.operator).symm

omit [SeparableSpace B] in
theorem quotientCycle_continuousDefect (a : A) :
    Continuous fun g : G =>
      (((Jc).translate g (Fc c.operator) - Fc c.operator) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val := by
  let delta (g : G) := (c.E.translate g c.operator - c.operator) * c.toKasparovCycle.adjointableRepresentation a
  have hDelta : Continuous delta := continuous_induced_rng.2 (c.continuous_equivariance_defect a)
  have h := (operatorCLM Mc ψ hs).continuous.comp hDelta
  exact h.congr (fun g => congrArg Subtype.val (quotientCycle_defect ψ hs he c g a))

omit [SeparableSpace B] [PartialOrder C] [StarOrderedRing C] in
include hs in
theorem quotientAction_stronglyContinuous (h : β.StronglyContinuous) : γ.StronglyContinuous := by
  refine ⟨fun b => ?_⟩
  obtain ⟨a,rfl⟩ := hs b
  exact ((nonUnitalStarHom_continuous ψ).comp (h.continuous_orbit a)).congr
    (fun g => he g a)

omit [SeparableSpace B] in
theorem quotientCycle_compactCommutator (a : A) :
    (Fc c.operator * Fc (c.toKasparovCycle.adjointableRepresentation a) - Fc (c.toKasparovCycle.adjointableRepresentation a) * Fc c.operator).val ∈ (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := c.operator*R-R*c.operator
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    operator_compact Mc ψ hs T (c.compact_commutator a)
  have he : Fc T = Fc c.operator * Fc (c.toKasparovCycle.adjointableRepresentation a) - Fc (c.toKasparovCycle.adjointableRepresentation a) * Fc c.operator :=
    (map_sub Fc _ _).trans (congrArg₂ (·-·) (map_mul Fc _ _) (map_mul Fc _ _))
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) he) ▸ h

omit [SeparableSpace B] in
theorem quotientCycle_compactSquare (a : A) :
    ((Fc c.operator * Fc c.operator - 1) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val ∈ (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := (c.operator*c.operator-1)*R
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    operator_compact Mc ψ hs T (c.compact_square a)
  have he : Fc T = (Fc c.operator * Fc c.operator - 1) * Fc (c.toKasparovCycle.adjointableRepresentation a) :=
    (map_mul Fc _ _).trans
      (congrArg (fun V => V*Fc R) ((map_sub Fc _ _).trans
        (congrArg₂ (·-·) (map_mul Fc _ _) (map_one Fc))))
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) he) ▸ h

omit [SeparableSpace B] in
theorem quotientCycle_compactAdjoint (a : A) :
    ((Fc c.operator - star (Fc c.operator)) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val ∈ (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := (c.operator-star c.operator)*R
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    operator_compact Mc ψ hs T (c.compact_adjoint a)
  have he : Fc T = (Fc c.operator - star (Fc c.operator)) * Fc (c.toKasparovCycle.adjointableRepresentation a) :=
    (map_mul Fc _ _).trans
      (congrArg (fun V => V*Fc R) ((map_sub Fc _ _).trans
        (congrArg (Fc c.operator - ·) (map_star Fc c.operator))))
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) he) ▸ h

omit [SeparableSpace B] in
theorem quotientCycle_compactEquivariance (g : G) (a : A) :
    (((Jc).translate g (Fc c.operator) - Fc c.operator) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val ∈
      (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := (c.E.translate g c.operator-c.operator)*R
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    operator_compact Mc ψ hs T (c.compact_equivariance g a)
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) (quotientCycle_defect ψ hs he c g a)) ▸ h

def quotientCycle : ContinuousKasparovCycle.{_,0,_,_,w} α γ where
  E := Jc
  countablyGenerated := countablyGenerated ψ hs Mc c.countablyGenerated
  grading := Fc c.grading
  grading_star := by change star (Fc c.grading) = Fc c.grading; rw [← map_star,c.grading_star]
  grading_square := by change Fc c.grading * Fc c.grading = 1; rw [← map_mul,c.grading_square,map_one]
  grading_equivariant g := by rw [quotient_translate ψ hs c.E he,c.grading_equivariant]
  representation := ((Jc).hilbert.adjointable.val.toNonUnitalAlgHom.comp (Fc).toAlgHom.toNonUnitalAlgHom).comp c.toKasparovCycle.adjointableRepresentation.toNonUnitalAlgHom
  representation_star a := by
    change (Jc).hilbert.IsAdjoint (Fc (c.toKasparovCycle.adjointableRepresentation a)).val (Fc (c.toKasparovCycle.adjointableRepresentation (star a))).val
    let R := c.toKasparovCycle.adjointableRepresentation
    have h : Fc (R (star a)) = star (Fc (R a)) :=
      (congrArg Fc (map_star R a)).trans (map_star Fc (R a))
    exact (congrArg (fun t => (Jc).hilbert.IsAdjoint (Fc (R a)).val t.val) h).mpr
      ((Jc).hilbert.isAdjoint_star (Fc (R a)))
  representation_bound a := (operator_norm Mc ψ hs (c.toKasparovCycle.adjointableRepresentation a)).trans (c.representation_bound a)
  representation_even a := by
    let R := c.toKasparovCycle.adjointableRepresentation a
    have h : c.grading*R = R*c.grading := Subtype.ext (c.representation_even a)
    have he := congrArg (fun T : (Mc).adjointable => Fc T) h
    change (Fc c.grading * Fc R).val = (Fc R * Fc c.grading).val
    exact congrArg Subtype.val (by simpa only [map_mul] using he)
  representation_equivariant g a := by
    let R := c.toKasparovCycle.adjointableRepresentation
    have h : c.E.translate g (R a) = R (α g a) := Subtype.ext (c.representation_equivariant g a)
    have hTransport := (quotient_translate ψ hs c.E he g (R a)).trans (congrArg Fc h)
    exact congrArg Subtype.val hTransport
  operator := Fc c.operator
  operator_odd := by
    have h := congrArg (fun T : (Mc).adjointable => Fc T) c.operator_odd
    change Fc c.grading * Fc c.operator = -(Fc c.operator * Fc c.grading)
    simpa only [map_mul,map_neg] using h
  compact_commutator := quotientCycle_compactCommutator ψ hs he c
  compact_square := quotientCycle_compactSquare ψ hs he c
  compact_adjoint := quotientCycle_compactAdjoint ψ hs he c
  compact_equivariance := quotientCycle_compactEquivariance ψ hs he c
  continuous_domain := c.continuous_domain
  continuous_codomain := quotientAction_stronglyContinuous ψ hs he c.continuous_codomain
  continuous_module := ⟨fun x => continuous_act ψ hs c.E he c.continuous_module x⟩
  continuous_equivariance_defect := quotientCycle_continuousDefect ψ hs he c

end Bost.KK.External.CoefficientQuotient
