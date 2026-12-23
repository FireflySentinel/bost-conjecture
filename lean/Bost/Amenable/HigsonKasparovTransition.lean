module

public import Bost.Amenable.HigsonKasparovBottMap
public import Bost.Amenable.HigsonKasparovTensor

@[expose] public noncomputable section

open Filter Topology
open scoped ZeroAtInfty TensorProduct CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

abbrev SplitStageSpace (m n : ℕ) := StageSpace n × (RealVec m × RealVec m)

instance (m n : ℕ) : CompleteSpace (Fock m ⊗[ℂ] Fock n) := FiniteDimensional.complete ℂ _

abbrev SplitSpinOps (m n : ℕ) := TensorEnd (Fock m) (Fock n)

instance splitSpinCStar (m n : ℕ) : CStarAlgebra (SplitSpinOps m n) := inferInstance

abbrev SplitStage (m n : ℕ) := C₀(SplitStageSpace m n,SplitSpinOps m n)

variable {m n : ℕ}

def splitPositive (x : SplitStageSpace m n) : StageSpace m := (bottRadius x.1,x.2)

def splitNegative (x : SplitStageSpace m n) : StageSpace m := (-bottRadius x.1,x.2)

theorem continuous_splitPositive (m n : ℕ) : Continuous (splitPositive (m:=m) (n:=n)) :=
  ((continuous_bottRadius n).comp continuous_fst).prodMk continuous_snd

theorem continuous_splitNegative (m n : ℕ) : Continuous (splitNegative (m:=m) (n:=n)) :=
  ((continuous_bottRadius n).comp continuous_fst).neg.prodMk continuous_snd

theorem norm_le_splitPositive (x : SplitStageSpace m n) : ‖x‖ ≤ ‖splitPositive x‖ :=
  max_le_max (by simpa only [splitPositive,Real.norm_eq_abs,abs_of_nonneg (bottRadius_nonneg _)] using
    norm_le_bottRadius x.1) le_rfl

theorem norm_le_splitNegative (x : SplitStageSpace m n) : ‖x‖ ≤ ‖splitNegative x‖ :=
  max_le_max (by simpa only [splitNegative,Real.norm_eq_abs,abs_neg,abs_of_nonneg (bottRadius_nonneg _)] using
    norm_le_bottRadius x.1) le_rfl

theorem tendsto_splitPositive (m n : ℕ) :
    Tendsto (splitPositive (m:=m) (n:=n)) (cocompact (SplitStageSpace m n)) (cocompact (StageSpace m)) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop 0
  simp only [dist_zero_right]
  exact tendsto_atTop_mono norm_le_splitPositive tendsto_norm_cocompact_atTop

theorem tendsto_splitNegative (m n : ℕ) :
    Tendsto (splitNegative (m:=m) (n:=n)) (cocompact (SplitStageSpace m n)) (cocompact (StageSpace m)) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop 0
  simp only [dist_zero_right]
  exact tendsto_atTop_mono norm_le_splitNegative tendsto_norm_cocompact_atTop

def splitBottOp (x : SplitStageSpace m n) : SplitSpinOps m n :=
  secondTensor (Fock m) (Fock n) (bottOp x.1)

theorem isSelfAdjoint_splitBottOp (x : SplitStageSpace m n) : IsSelfAdjoint (splitBottOp x) :=
  (isSelfAdjoint_bottOp x.1).map (secondTensor (Fock m) (Fock n))

theorem splitBottOp_sq (x : SplitStageSpace m n) :
    splitBottOp x * splitBottOp x = (bottRadius x.1)^2 • (1 : SplitSpinOps m n) :=
  starHom_spectralSquare (secondTensor (Fock m) (Fock n)) (bottRadius x.1) (bottOp x.1)
    (bottOp_sq x.1)

theorem splitBottOp_commute (x : SplitStageSpace m n) (T : SpinOps m) :
    Commute (splitBottOp x) (firstTensor (Fock m) (Fock n) T) :=
  tensorHoms_commute (Fock m) (Fock n) T (bottOp x.1)

theorem continuous_splitBottOp (m n : ℕ) : Continuous (splitBottOp (m:=m) (n:=n)) :=
  (map_continuous (secondTensor (Fock m) (Fock n))).comp ((continuous_bottOp n).comp continuous_fst)

def splitSpectralEval (x : SplitStageSpace m n) : (SpinOps m × SpinOps m) →⋆ₐ[ℂ] SplitSpinOps m n :=
  spectralPair (A:=SpinOps m) (B:=SplitSpinOps m n) (firstTensor (Fock m) (Fock n))
    (bottRadius x.1) (splitBottOp x)
    (isSelfAdjoint_splitBottOp x) (splitBottOp_sq x) (splitBottOp_commute x)

theorem splitSpectralEval_apply (x : SplitStageSpace m n) (S T : SpinOps m) :
    splitSpectralEval x (S,T) =
      if bottRadius x.1 = 0 then firstTensor (Fock m) (Fock n) T
      else positiveSpectralPart (bottRadius x.1) (splitBottOp x) * firstTensor (Fock m) (Fock n) S +
        (1-positiveSpectralPart (bottRadius x.1) (splitBottOp x)) * firstTensor (Fock m) (Fock n) T :=
  spectralPair_apply (firstTensor (Fock m) (Fock n)) (bottRadius x.1) (splitBottOp x)
    (isSelfAdjoint_splitBottOp x) (splitBottOp_sq x) (splitBottOp_commute x) S T

def splitPositiveMap (m n : ℕ) : CocompactMap (SplitStageSpace m n) (StageSpace m) :=
  ⟨⟨splitPositive,continuous_splitPositive m n⟩,tendsto_splitPositive m n⟩

def splitNegativeMap (m n : ℕ) : CocompactMap (SplitStageSpace m n) (StageSpace m) :=
  ⟨⟨splitNegative,continuous_splitNegative m n⟩,tendsto_splitNegative m n⟩

theorem splitMaps_join (x : SplitStageSpace m n) (hx : bottRadius x.1 = 0) :
    splitPositiveMap m n x = splitNegativeMap m n x := by
  change (bottRadius x.1,x.2) = (-bottRadius x.1,x.2)
  rw [hx,neg_zero]

def transitionFunction (f : Stage m) : SplitStage m n :=
  spectralSection (firstTensor (Fock m) (Fock n)) (fun x : SplitStageSpace m n => bottRadius x.1)
    splitBottOp isSelfAdjoint_splitBottOp splitBottOp_sq splitBottOp_commute
    ((continuous_bottRadius n).comp continuous_fst) (continuous_splitBottOp m n)
    (splitPositiveMap m n) (splitNegativeMap m n) splitMaps_join f

theorem transitionFunction_apply (f : Stage m) (x : SplitStageSpace m n) :
    transitionFunction f x = splitSpectralEval x (f (splitPositive x),f (splitNegative x)) := rfl

def splitTransition (m n : ℕ) :=
  fieldHom (transitionFunction (m:=m) (n:=n)) splitSpectralEval splitPositive splitNegative transitionFunction_apply

end Bost.Amenable.HigsonKasparov
