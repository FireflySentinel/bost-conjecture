module

public import Bost.Amenable.HigsonKasparovDilatedDefect
public import Bost.Amenable.Asymptotic.Cycle
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.Amenable.Asymptotic.ContinuousSection
public import Bost.Amenable.Asymptotic.ExtendZero
public import Bost.Amenable.Asymptotic.Extension
public import Bost.KK.External.TensorObject

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic
open Bost.KK.Factorization Bost.Criterion.Universal
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)

local instance factDualDiracProjection1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance cycleCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance cyclePreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

variable (G) in
abbrev dualUnit : Obj.{u} ℂ G := Obj.unit

def dualDiracTarget : HilbertObj (P) where
  module := Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)
  continuous := ⟨fun x =>
    (hilbertAlgebraAction_stronglyContinuous A hlinear hcocycle).continuous_orbit x⟩
  separable := hilbertAlgebra_separable H

local notation "E" => dualDiracTarget A hlinear hcocycle
local notation "τ" => Bost.Analytic.EquivariantHilbertModule.translate
  (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A))

def compactLeft : HilbertAlgebra H →⋆ₙₐ[ℂ] (E).compacts.alg.carrier where
  toFun a := ⟨hilbertLeft A hlinear hcocycle a,Kernel.fullLeft_compact (X:=P) a⟩
  map_smul' c a := Subtype.ext (map_smul (hilbertLeft A hlinear hcocycle) c a)
  map_zero' := Subtype.ext (map_zero (hilbertLeft A hlinear hcocycle))
  map_add' a b := Subtype.ext (map_add (hilbertLeft A hlinear hcocycle) a b)
  map_mul' a b := Subtype.ext (map_mul (hilbertLeft A hlinear hcocycle) a b)
  map_star' a := Subtype.ext (map_star (hilbertLeft A hlinear hcocycle) a)

omit [CompleteSpace H] in
theorem compactLeft_equivariant (g : G) (a : HilbertAlgebra H) :
    compactLeft A hlinear hcocycle (hilbertAlgebraAction A g a) =
      (E).compacts.alg.action g (compactLeft A hlinear hcocycle a) :=
  Subtype.ext (hilbertLeft_translate A hlinear hcocycle g a).symm

def unitRepresentation : (dualUnit.{u,v} G).alg.carrier →⋆ₙₐ[ℂ] (M).adjointable where
  toFun a := a.down • 1
  map_smul' c a := by
    change (c*a.down) • (1 : (M).adjointable) = c • (a.down • 1)
    rw [mul_smul]
  map_zero' := zero_smul ℂ _
  map_add' a b := add_smul a.down b.down _
  map_mul' a b := by
    change (a.down*b.down) • (1 : (M).adjointable) = (a.down • 1)*(b.down • 1)
    rw [smul_mul_smul_comm,one_mul]
  map_star' a := by
    change (star a.down) • (1 : (M).adjointable) = star (a.down • 1)
    rw [star_smul,star_one]

def bottProjection : (M).adjointable := (1/2:ℂ) • (1+globalBottAdjointable H)

def dilatedProjection (s : Ici (1:ℝ)) : (M).adjointable :=
  (1/2:ℂ) • (1+dilatedBott A hlinear hcocycle s)

omit [CompleteSpace H] in
theorem dilatedProjection_sub (s : Ici (1:ℝ)) :
    dilatedProjection A hlinear hcocycle s-bottProjection (H:=H) =
      (1/2:ℂ) • hilbertLeft A hlinear hcocycle
        (dualDiracMorphism H unitTime (bottDilationDefect s)) := by
  rw [dilatedProjection,bottProjection,← smul_sub,dilatedBott]
  congr 1
  abel

omit [CompleteSpace H] [SeparableSpace H] in
theorem bottProjection_selfAdjoint : IsSelfAdjoint (bottProjection (H:=H)) := by
  change star (bottProjection (H:=H)) = _
  rw [bottProjection,star_smul,star_add,star_one,globalBottAdjointable_star]
  congr 1
  rw [star_div₀,star_one,star_ofNat]

omit [CompleteSpace H] in
theorem dilatedProjection_selfAdjoint (s : Ici (1:ℝ)) :
    IsSelfAdjoint (dilatedProjection A hlinear hcocycle s) := by
  change star (dilatedProjection A hlinear hcocycle s) = _
  rw [dilatedProjection,star_smul,star_add,star_one,
    (dilatedBott_selfAdjoint A hlinear hcocycle s).star_eq]
  congr 1
  rw [star_div₀,star_one,star_ofNat]

omit [CompleteSpace H] in
theorem norm_dilatedProjection_le (s : Ici (1:ℝ)) :
    ‖dilatedProjection A hlinear hcocycle s‖ ≤ 2 := by
  rw [dilatedProjection,norm_smul]
  have h₁ : ‖(1 : (M).adjointable)‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℂ (HilbertAlgebra H)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  have h₂ : ‖(1/2:ℂ)‖ = 1/2 := by rw [norm_div,norm_one,RCLike.norm_ofNat]
  rw [h₂]
  have h₃ := (norm_add_le (1 : (M).adjointable) (dilatedBott A hlinear hcocycle s)).trans
    (add_le_add h₁ (norm_dilatedBott_le A hlinear hcocycle s))
  linarith

omit [CompleteSpace H] in
theorem continuous_dilatedProjection
    (s : Ici (1:ℝ) → Ici (1:ℝ)) (hs : Continuous fun t => bottDilationDefect (s t)) :
    Continuous fun t => dilatedProjection A hlinear hcocycle (s t) := by
  have h : Continuous fun t => hilbertLeft A hlinear hcocycle
      (dualDiracMorphism H unitTime (bottDilationDefect (s t))) :=
    (AddMonoidHomClass.continuous_of_bound ((hilbertLeft A hlinear hcocycle).comp
      (dualDiracMorphism H unitTime)) 1 fun f =>
        (NonUnitalStarAlgHom.norm_apply_le _ f).trans_eq (one_mul _).symm).comp hs
  exact (continuous_const.add (continuous_const.add h)).const_smul (1/2:ℂ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace H] [SeparableSpace H] in
theorem translate_half_one_add (g : G) (T : (M).adjointable) :
    τ g ((1/2:ℂ) • (1+T)) = (1/2:ℂ) • (1+τ g T) := by
  have h₁ : (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)).translateMap g 1 = 1 :=
    ContinuousLinearMap.ext fun x =>
      (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)).act_inv g x
  refine Subtype.ext ?_
  change (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)).translateMap g
    ((1/2:ℂ) • (1+T.val)) = (1/2:ℂ) • (1+
      (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)).translateMap g T.val)
  rw [map_smul,map_add,h₁]

omit [CompleteSpace H] in
theorem translate_bottProjection (g : G) :
    τ g (bottProjection (H:=H))-bottProjection (H:=H) =
      (1/2:ℂ) • hilbertLeft A hlinear hcocycle (bottEquivarianceElement A g) := by
  have h₁ : τ g (globalBottAdjointable H)-globalBottAdjointable H =
      hilbertLeft A hlinear hcocycle (bottEquivarianceElement A g) :=
    Subtype.ext (globalBottAdjointable_equivariance A g)
  rw [bottProjection,translate_half_one_add,← smul_sub,← h₁]
  congr 1
  abel

omit [CompleteSpace H] in
theorem translate_dilatedProjection (g : G) (s : Ici (1:ℝ)) :
    τ g (dilatedProjection A hlinear hcocycle s)-dilatedProjection A hlinear hcocycle s =
      (1/2:ℂ) • hilbertLeft A hlinear hcocycle (dilatedDefect A g s) := by
  rw [dilatedProjection,translate_half_one_add,← smul_sub,← dilatedBott_translate]
  congr 1
  abel

omit [CompleteSpace H] in
theorem norm_translate_dilatedProjection_sub_le (g : G) (s : Ici (1:ℝ)) :
    ‖τ g (dilatedProjection A hlinear hcocycle s)-dilatedProjection A hlinear hcocycle s‖ ≤
      ‖A.cocycle g‖/(s:ℝ) := by
  rw [translate_dilatedProjection,norm_smul]
  have h := (NonUnitalStarAlgHom.norm_apply_le (hilbertLeft A hlinear hcocycle)
    (dilatedDefect A g s)).trans (norm_dilatedDefect_le A g s)
  have h₂ : ‖(1/2:ℂ)‖ = 1/2 := by rw [norm_div,norm_one,RCLike.norm_ofNat]
  rw [h₂]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
  ring

omit [IsTopologicalGroup G] in
theorem unit_action_apply (g : G) (a : (dualUnit.{u,v} G).alg.carrier) : (dualUnit.{u,v} G).alg.action g a = a := rfl

end Bost.Amenable.HigsonKasparov
