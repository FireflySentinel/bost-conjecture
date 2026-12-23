module
public import Bost.Criterion.Universal.Fixed
public import Bost.KK.Category
@[expose] public section
noncomputable section
open ContinuousLinearMap TopologicalSpace
namespace Bost.Analytic.HilbertModule
variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  (M : HilbertModule 𝕜 B) (P : M.adjointable)
local notation "N" => M.fixedModule P

def restrictFixed (T : M.V →L[𝕜] M.V) (hT : Commute (P).val T) : (N).V →L[𝕜] (N).V :=
  (T.comp (M.fixedSubmodule P).subtypeL).codRestrict (M.fixedSubmodule P) (fun x => by
    apply (M.mem_fixedSubmodule P _).mpr
    change (P).val (T x.val) = T x.val
    rw [show (P).val (T x.val) = T ((P).val x.val) from DFunLike.congr_fun hT.eq x.val,
      (M.mem_fixedSubmodule P x.val).mp x.property])

theorem restrictFixed_val (T : M.V →L[𝕜] M.V) (hT : Commute (P).val T) (x : (N).V) :
    (restrictFixed M P T hT x).val = T x.val := rfl

theorem restrictFixed_norm (T : M.V →L[𝕜] M.V) (hT : Commute (P).val T) :
    ‖restrictFixed M P T hT‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact T.le_opNorm x.val

def restrictFixedAdj (T : M.adjointable) (hT : Commute (P).val T.val)
    (hT' : Commute (P).val (star T).val) : (N).adjointable :=
  ⟨restrictFixed M P T.val hT, restrictFixed M P (star T).val hT', fun x y => M.isAdjoint_star T x.val y.val⟩

theorem restrictFixedAdj_val (T : M.adjointable) (hT : Commute (P).val T.val)
    (hT' : Commute (P).val (star T).val) (x : (N).V) :
    ((restrictFixedAdj M P T hT hT').val x).val = T.val x.val := rfl

end Bost.Analytic.HilbertModule
