module

public import Bost.Lafforgue.Banach.TensorOp

@[expose] public section

noncomputable section

open scoped TensorProduct
open UniformSpace Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

section Iso

variable {G N : Type*} [Group G] [NonUnitalNormedRing N] [NormedSpace ℂ N]

def isoCLM (ν : IsometricAction ℂ G N) (g : G) : N →L[ℂ] N where
  toFun := ν g
  map_add' := map_add (ν g)
  map_smul' c n := ν.map_smul g c n
  cont := ν.continuous g

@[simp] theorem isoCLM_apply (ν : IsometricAction ℂ G N) (g : G) (n : N) : isoCLM ν g n = ν g n :=
  rfl

theorem norm_isoCLM_le (ν : IsometricAction ℂ G N) (g : G) : ‖isoCLM ν g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun n => by simp

end Iso

theorem norm_weightedAction_le {G V : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (U : WeightedAction (𝕜 := ℂ) L V) (g : G) :
    ‖(U.action g).toContinuousLinearMap‖ ≤ L.weight g :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => U.growth g v

namespace CoeffData

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  {𝒞 N 𝒟 : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
  [NonUnitalNormedRing N] [NormedSpace ℂ N] [NonUnitalNormedRing 𝒟] [NormedSpace ℂ 𝒟]
  (D : CoeffData 𝒞 N 𝒟) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (ρ : 𝒞 →L[ℂ] V →L[ℂ] V) (U : WeightedAction (𝕜 := ℂ) L V)
  (hU : ∀ g b v, U.action g (ρ b v) = ρ b (U.action g v)) (ν : IsometricAction ℂ G N)

def actComm (g : G) : commSub ρ ρ := ⟨(U.action g).toContinuousLinearMap, fun b v => hU g b v⟩

def sideAt (g : G) : D.Side ρ →L[ℂ] D.Side ρ := D.sideMap ρ ρ (actComm ρ U hU g) (isoCLM ν g)

@[simp] theorem sideAt_tm (g : G) (v : V) (n : N) :
    D.sideAt ρ U hU ν g (D.sideTm ρ v n) = D.sideTm ρ (U.action g v) (ν g n) :=
  D.sideMap_tm _ _ _ _ v n

theorem sideAt_mul (g h : G) (x : D.Side ρ) :
    D.sideAt ρ U hU ν g (D.sideAt ρ U hU ν h x) = D.sideAt ρ U hU ν (g * h) x := by
  have key : (D.sideAt ρ U hU ν g).comp (D.sideAt ρ U hU ν h) = D.sideAt ρ U hU ν (g * h) :=
    D.side_ext ρ _ _ fun v n => by
      rw [ContinuousLinearMap.comp_apply, sideAt_tm, sideAt_tm, sideAt_tm]
      congr 1
      · rw [map_mul]
        rfl
      · exact (ν.mul_apply g h n).symm
  exact congrArg (fun F : D.Side ρ →L[ℂ] D.Side ρ => F x) key

theorem sideAt_one (x : D.Side ρ) : D.sideAt ρ U hU ν 1 x = x := by
  have key : D.sideAt ρ U hU ν 1 = ContinuousLinearMap.id ℂ _ :=
    D.side_ext ρ _ _ fun v n => by
      rw [sideAt_tm, ν.one_apply, map_one]
      rfl
  exact congrArg (fun F : D.Side ρ →L[ℂ] D.Side ρ => F x) key

theorem norm_sideAt_le (g : G) : ‖D.sideAt ρ U hU ν g‖ ≤ L.weight g :=
  (D.norm_sideMap_le _ _ _ _).trans
    ((mul_le_mul (norm_weightedAction_le U g) (norm_isoCLM_le ν g) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_one _))

theorem continuous_sideAt [ν.StronglyContinuous] (x : D.Side ρ) :
    Continuous fun g => D.sideAt ρ U hU ν g x := by
  refine continuous_apply_of_dense (fun g => D.sideAt ρ U hU ν g) (fun g => L.weight g)
    (Real.continuous_exp.comp L.continuous_toFun) (D.norm_sideAt_le ρ U hU ν) (D.dense_sideTm ρ)
    (fun y hy => ?_) x
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨v, n⟩, rfl⟩ := hy
    simp only [sideAt_tm]
    exact ((D.sideTmL ρ).continuous.comp (U.continuous_orbit v)).clm_apply
      (IsometricAction.StronglyContinuous.continuous_orbit n)
  | zero => simp only [map_zero]; exact continuous_const
  | add y y' _ _ hy hy' => simp only [map_add]; exact hy.add hy'
  | smul c y _ hy => simp only [map_smul]; exact hy.const_smul c

def sideAction [ν.StronglyContinuous] : WeightedAction (𝕜 := ℂ) L (D.Side ρ) where
  action :=
    { toFun := fun g => ContinuousLinearEquiv.equivOfInverse (D.sideAt ρ U hU ν g)
        (D.sideAt ρ U hU ν g⁻¹)
        (fun x => by rw [sideAt_mul, inv_mul_cancel, sideAt_one])
        (fun x => by rw [sideAt_mul, mul_inv_cancel, sideAt_one])
      map_one' := ContinuousLinearEquiv.ext (funext fun x => D.sideAt_one ρ U hU ν x)
      map_mul' := fun g h => ContinuousLinearEquiv.ext (funext fun x =>
        (D.sideAt_mul ρ U hU ν g h x).symm) }
  continuous_orbit x := D.continuous_sideAt ρ U hU ν x
  growth g x := ((D.sideAt ρ U hU ν g).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (D.norm_sideAt_le ρ U hU ν g) (norm_nonneg _))

theorem sideAction_apply [ν.StronglyContinuous] (g : G) (x : D.Side ρ) :
    (D.sideAction ρ U hU ν).action g x = D.sideAt ρ U hU ν g x := rfl

end CoeffData

end Bost.Lafforgue
