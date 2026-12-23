module

public import Bost.KK.Descent.Factorization.PushCornerMixed
public import Bost.KK.Descent.Factorization.CycleGraphActual

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal KK.Group Associativity

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Y' : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : X.Cycle Y') (g : EquivHom Y Y')
  (w : KasparovCycle.PushWitness c.toKasparovCycle g.toHom d.toKasparovCycle) (s : EvenStandard c)

local notation "M" => d.E.hilbert
local notation "N" => (selfHilbertModule (𝕜:=𝕜) (B:=Y'.alg.carrier))
local notation "S" => sumModule (M) (N)
local notation "H" => pushAddedEvenGraphData c d g w

set_option backward.isDefEq.respectTransparency false

local instance pushMoritaBasicSourceCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance pushMoritaBasicTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩
local instance pushMoritaBasicTargetStrong : (addEvenStandard d).E.StronglyContinuous := (addEvenStandard d).continuous_module
local instance pushMoritaBasicTargetSeparable : SeparableSpace (addEvenStandard d).E.hilbert.V := moduleSeparable (addEvenStandard d)

abbrev pushMoritaTarget := compactObj (addEvenStandard d).E
abbrev pushMoritaCarrier := (pushMoritaTarget d).alg.carrier
local notation "K" => pushMoritaCarrier d

def pushMoritaAlpha : EquivHom Y (pushMoritaTarget d) :=
  s.cornerData.corner.comp ((H).compactMap s (addedEvenStandard d))

def pushMoritaBeta : EquivHom Y (pushMoritaTarget d) :=
  g.comp (addedEvenStandard d).cornerData.corner

def pushMoritaAlphaCLM : Y.alg.carrier →L[𝕜] K :=
  ((pushMoritaAlpha c d g w s).toHom : Y.alg.carrier →ₗ[𝕜] K).mkContinuous 1
    (fun a => by rw [one_mul]; exact (pushMoritaAlpha c d g w s).norm_le a)

def pushMoritaBetaCLM : Y.alg.carrier →L[𝕜] K :=
  ((pushMoritaBeta d g).toHom : Y.alg.carrier →ₗ[𝕜] K).mkContinuous 1
    (fun a => by rw [one_mul]; exact (pushMoritaBeta d g).norm_le a)

def pushMoritaUpper (a : Y.alg.carrier) : K :=
  ⟨mixedCornerAdjointable (M) (N) (cornerGamma c d g w s a) (cornerGammaAdj c d g w s a)
      (cornerGamma_isAdjoint c d g w s a),
    upperCorner_compact (M) (N) (cornerGamma_compact c d g w s a)⟩

theorem pushMoritaUpper_add (a b : Y.alg.carrier) :
    pushMoritaUpper c d g w s (a+b) = pushMoritaUpper c d g w s a + pushMoritaUpper c d g w s b := by
  apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change w.T (s.create (a+b)) z.2 = w.T (s.create a) z.2 + w.T (s.create b) z.2
    rw [map_add,map_add,add_apply]
  · change (0 : (N).V) = 0+0
    rw [zero_add]

theorem pushMoritaUpper_smul (r : 𝕜) (a : Y.alg.carrier) :
    pushMoritaUpper c d g w s (r • a) = r • pushMoritaUpper c d g w s a := by
  apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change w.T (s.create (r • a)) z.2 = r • w.T (s.create a) z.2
    rw [map_smul,map_smul,smul_apply]
  · change (0 : (N).V) = r • 0
    rw [smul_zero]

theorem pushMoritaUpper_continuous : Continuous (pushMoritaUpper c d g w s) := by
  let L := (prodToSum (M) (N)).comp (ContinuousLinearMap.inl 𝕜 (M).V (N).V)
  let R := (ContinuousLinearMap.snd 𝕜 (M).V (N).V).comp (sumToProd (M) (N))
  let J := ((ContinuousLinearMap.compL 𝕜 (S).V (M).V (S).V) L).comp
    ((ContinuousLinearMap.compL 𝕜 (S).V (N).V (M).V).flip R)
  have h : Continuous (fun a : Y.alg.carrier => J (w.T (s.create a))) :=
    J.continuous.comp (w.T.continuous.comp s.create.continuous)
  have h' : Continuous (fun a : Y.alg.carrier => (pushMoritaUpper c d g w s a).val.val) :=
    h.congr (fun a => ContinuousLinearMap.ext fun z => rfl)
  exact (h'.subtype_mk _).subtype_mk _

def pushMoritaUpperCLM : Y.alg.carrier →L[𝕜] K where
  toFun := pushMoritaUpper c d g w s
  map_add' := pushMoritaUpper_add c d g w s
  map_smul' := pushMoritaUpper_smul c d g w s
  cont := pushMoritaUpper_continuous c d g w s

def starConjCLM {U V : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [StarAddMonoid U] [StarModule 𝕜 U] [ContinuousStar U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [StarAddMonoid V] [StarModule 𝕜 V] [ContinuousStar V]
    (L : U →L[𝕜] V) : U →L[𝕜] V where
  toFun a := star (L (star a))
  map_add' a b := by rw [star_add,map_add,star_add]
  map_smul' r a := by
    rw [star_smul,map_smul,star_smul,star_star]
    rfl
  cont := continuous_star.comp (L.continuous.comp continuous_star)

def pushMoritaLowerCLM : Y.alg.carrier →L[𝕜] K := starConjCLM (pushMoritaUpperCLM c d g w s)

end Bost.KK.Factorization
