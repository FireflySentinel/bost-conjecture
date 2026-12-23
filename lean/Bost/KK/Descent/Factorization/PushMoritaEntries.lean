module

public import Bost.KK.Descent.Factorization.PushMoritaEntriesBasic
public import Bost.KK.Descent.Factorization.MatrixCornerBlock
public import Bost.KK.Descent.Factorization.MatrixCornerHomotopy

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

local instance pushMoritaSourceCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance pushMoritaTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩
local instance pushMoritaTargetStrong : (addEvenStandard d).E.StronglyContinuous := (addEvenStandard d).continuous_module
local instance pushMoritaTargetSeparable : SeparableSpace (addEvenStandard d).E.hilbert.V := moduleSeparable (addEvenStandard d)

local notation "K" => pushMoritaCarrier d

def pushMoritaEntry (i j : Fin 2) : Y.alg.carrier →L[𝕜] K :=
  if i=0 then if j=0 then pushMoritaAlphaCLM c d g w s else pushMoritaUpperCLM c d g w s
  else if j=0 then pushMoritaLowerCLM c d g w s else pushMoritaBetaCLM d g

theorem pushMoritaEntry_star (i j : Fin 2) (a : Y.alg.carrier) :
    star (pushMoritaEntry c d g w s i j a) = pushMoritaEntry c d g w s j i (star a) := by
  fin_cases i <;> fin_cases j
  · change star ((pushMoritaAlpha c d g w s).toHom a) = (pushMoritaAlpha c d g w s).toHom (star a)
    exact (map_star (pushMoritaAlpha c d g w s).toHom a).symm
  · change star (pushMoritaUpper c d g w s a) = star (pushMoritaUpper c d g w s (star (star a)))
    rw [star_star]
  · change star (star (pushMoritaUpper c d g w s (star a))) = pushMoritaUpper c d g w s (star a)
    rw [star_star]
  · change star ((pushMoritaBeta d g).toHom a) = (pushMoritaBeta d g).toHom (star a)
    exact (map_star (pushMoritaBeta d g).toHom a).symm

theorem pushMoritaUpper_star_val (a : Y.alg.carrier) :
    (star (pushMoritaUpper c d g w s a)).val.val = lowerCorner (M) (N) (cornerGammaAdj c d g w s a) := by
  apply ((S).isAdjoint_star _).unique
  intro x y
  change (M).inner (cornerGamma c d g w s a x.2) y.1+(N).inner 0 y.2 =
    (M).inner x.1 0+(N).inner x.2 (cornerGammaAdj c d g w s a y.1)
  rw [(M).inner_zero_right,(N).inner_zero_left,zero_add,add_zero,cornerGamma_isAdjoint]

theorem pushMoritaEntry_raw (i j : Fin 2) (a : Y.alg.carrier) :
    (pushMoritaEntry c d g w s i j a).val.val =
    blockOp (M) (N) (fun b => (pushCornerAlpha c d g w s b).val)
      (fun b => (pushCornerBeta g b).val) (cornerGamma c d g w s)
      (fun b => cornerGammaAdj c d g w s (star b)) i j a := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change (star (pushMoritaUpper c d g w s (star a))).val.val = lowerCorner (M) (N) (cornerGammaAdj c d g w s (star a))
    exact pushMoritaUpper_star_val c d g w s (star a)
  · apply ContinuousLinearMap.ext
    intro x
    apply SumSpace.ext
    · change (0 : (M).V) = 0
      rfl
    · change (g.toHom a)*(show Y'.alg.carrier from x.2) = _
      rfl

theorem pushMoritaEntry_mul (i j k l : Fin 2) (a b : Y.alg.carrier) :
    pushMoritaEntry c d g w s i j a * pushMoritaEntry c d g w s k l b =
      if j=k then pushMoritaEntry c d g w s i l (a*b) else 0 := by
  have h := blockOp_mul (M) (N) (fun b => (pushCornerAlpha c d g w s b).val)
    (fun b => (pushCornerBeta g b).val) (cornerGamma c d g w s) (fun b => cornerGammaAdj c d g w s (star b))
    (fun a b x => congrArg (fun z : (M).adjointable => z.val x) (pushCornerAlpha_mul c d g w s a b))
    (fun a b x => congrArg (fun z : (N).adjointable => z.val x) (pushCornerBeta_mul g a b))
    (fun a b x => congrArg (fun z : (N).V →L[𝕜] (M).V => z x) (pushCornerAlpha_gamma c d g w s a b))
    (fun a b x => congrArg (fun z : (N).V →L[𝕜] (M).V => z x) (cornerGamma_beta c d g w s a b))
    (fun a b x => congrArg (fun z : (M).V →L[𝕜] (N).V => z x) (cornerGammaAdj_alpha c d g w s a b))
    (fun a b x => congrArg (fun z : (M).V →L[𝕜] (N).V => z x) (beta_cornerGammaAdj c d g w s a b))
    (fun a b x => congrArg (fun z : (M).V →L[𝕜] (M).V => z x) (cornerGamma_gammaAdj c d g w s a b))
    (fun a b x => congrArg (fun z : (N).V →L[𝕜] (N).V => z x) (cornerGammaAdj_gamma c d g w s a b))
    i j k l a b
  apply Subtype.ext; apply Subtype.ext
  by_cases hj : j=k
  · rw [ite_eq_left hj]
    change (pushMoritaEntry c d g w s i j a).val.val * (pushMoritaEntry c d g w s k l b).val.val =
      (pushMoritaEntry c d g w s i l (a*b)).val.val
    rw [pushMoritaEntry_raw,pushMoritaEntry_raw,pushMoritaEntry_raw]
    exact h.trans (ite_eq_left hj)
  · rw [ite_eq_right hj]
    change (pushMoritaEntry c d g w s i j a).val.val * (pushMoritaEntry c d g w s k l b).val.val = 0
    rw [pushMoritaEntry_raw,pushMoritaEntry_raw]
    exact h.trans (ite_eq_right hj)

def pushMoritaSystem : MatrixCornerSystem (𝕜:=𝕜) (B:=Y.alg.carrier) (R:=K) where
  entry := pushMoritaEntry c d g w s
  entry_star := pushMoritaEntry_star c d g w s
  entry_mul := pushMoritaEntry_mul c d g w s

end Bost.KK.Factorization
