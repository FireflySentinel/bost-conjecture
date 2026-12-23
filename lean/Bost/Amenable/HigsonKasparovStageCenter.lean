module

public import Bost.Amenable.HigsonKasparovTransition
public import Bost.Amenable.HigsonKasparovAction

@[expose] public noncomputable section

open Filter Topology Set Metric
open scoped ZeroAtInfty InnerProductSpace CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem continuous_weakVector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Continuous (weakVector H) := by
  apply WeakDual.continuous_of_continuous_eval
  intro v
  simp only [weakVector_apply]
  exact continuous_inner.comp (continuous_id.prodMk continuous_const)

def stageCenterPoint (x : StageSpace m) : Center (RealVec m) :=
  ⟨((weakVector (RealVec m) x.2.1,weakVector (RealVec m) x.2.2),(bottRadius x)^2),by
    change vectorRadius (RealVec m) (weakVector (RealVec m) x.2.1) +
      vectorRadius (RealVec m) (weakVector (RealVec m) x.2.2) ≤ (bottRadius x)^2
    rw [vectorRadius_weakVector,vectorRadius_weakVector,bottRadius_sq]
    nlinarith [sq_nonneg x.1]⟩

theorem continuous_stageCenterPoint (m : ℕ) : Continuous (stageCenterPoint (m:=m)) := by
  apply Continuous.subtype_mk
  let h := continuous_weakVector (RealVec m)
  exact ((h.comp continuous_snd.fst).prodMk (h.comp continuous_snd.snd)).prodMk
    ((continuous_bottRadius m).pow 2)

theorem stageCenterPoint_height (x : StageSpace m) :
    height (RealVec m) (stageCenterPoint x) = (bottRadius x)^2 := rfl

theorem surjective_stageCenterPoint (m : ℕ) : Function.Surjective (stageCenterPoint (m:=m)) := by
  intro z
  let v := strongVector (RealVec m) z.val.1.1
  let w := strongVector (RealVec m) z.val.1.2
  have h : ‖v‖^2+‖w‖^2 ≤ height (RealVec m) z := by
    rw [norm_strongVector,norm_strongVector]
    exact z.property
  refine ⟨(Real.sqrt (height (RealVec m) z-‖v‖^2-‖w‖^2),v,w),Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact Prod.ext (weakVector_strongVector _ _) (weakVector_strongVector _ _)
  · change (bottRadius _)^2 = height (RealVec m) z
    rw [bottRadius_sq]
    change (Real.sqrt (height (RealVec m) z-‖v‖^2-‖w‖^2))^2 + ‖v‖^2 + ‖w‖^2 = _
    rw [Real.sq_sqrt (by linarith)]
    ring

theorem proper_stageCenterPoint (m : ℕ) : IsProperMap (stageCenterPoint (m:=m)) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_stageCenterPoint m,fun {K} hK => ?_⟩
  obtain ⟨r,hr⟩ := hK.bddAbove_image (continuous_height (RealVec m)).continuousOn
  refine (isCompact_closedBall (0 : StageSpace m) (Real.sqrt r)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_stageCenterPoint m)) ?_
  intro x hx
  have h := hr ⟨stageCenterPoint x,hx,rfl⟩
  change (bottRadius x)^2 ≤ r at h
  exact mem_closedBall_zero_iff.mpr ((norm_le_bottRadius x).trans
    ((Real.le_sqrt (bottRadius_nonneg x) ((sq_nonneg _).trans h)).mpr h))

def stageCenterFunction (f : C₀(Center (RealVec m),ℂ)) : Stage m where
  toFun x := algebraMap ℂ (SpinOps m) (f (stageCenterPoint x))
  continuous_toFun := (map_continuous (StarAlgHom.ofId ℂ (SpinOps m))).comp
    ((map_continuous f).comp (continuous_stageCenterPoint m))
  zero_at_infty' := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp
      ((isProperMap_iff_tendsto_cocompact.mp (proper_stageCenterPoint m)).2)
    let ι := StarAlgHom.ofId ℂ (SpinOps m)
    have hι := (map_continuous ι).tendsto (0:ℂ)
    rw [map_zero] at hι
    exact hι.comp h

theorem stageCenterFunction_apply (f : C₀(Center (RealVec m),ℂ)) (x : StageSpace m) :
    stageCenterFunction f x = algebraMap ℂ (SpinOps m) (f (stageCenterPoint x)) := rfl

def stageCenterHom (m : ℕ) :=
  fieldHom (stageCenterFunction (m:=m)) (fun _ => (StarAlgHom.ofId ℂ (SpinOps m)).comp (StarAlgHom.fst ℂ ℂ ℂ))
    stageCenterPoint stageCenterPoint stageCenterFunction_apply

theorem stageCenterFunction_commute (f : C₀(Center (RealVec m),ℂ)) (g : Stage m) :
    Commute (stageCenterFunction f) g := by
  change stageCenterFunction f * g = g * stageCenterFunction f
  exact ZeroAtInftyContinuousMap.ext fun x => Algebra.commutes (f (stageCenterPoint x)) (g x)

theorem stageCenterPoint_splitNegative (x : SplitStageSpace m n) :
    stageCenterPoint (splitNegative x) = stageCenterPoint (splitPositive x) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (bottRadius (splitNegative x))^2 = (bottRadius (splitPositive x))^2
    rw [bottRadius_sq,bottRadius_sq]
    simp [splitNegative,splitPositive]

theorem transition_stageCenterFunction (f : C₀(Center (RealVec m),ℂ)) (x : SplitStageSpace m n) :
    transitionFunction (stageCenterFunction f) x =
      algebraMap ℂ (SplitSpinOps m n) (f (stageCenterPoint (splitPositive x))) := by
  rw [transitionFunction_apply,stageCenterFunction_apply,stageCenterFunction_apply,
    stageCenterPoint_splitNegative]
  let z := f (stageCenterPoint (splitPositive x))
  change spectralPair (firstTensor (Fock m) (Fock n)) _ _ _ _ _
    (algebraMap ℂ (SpinOps m) z,algebraMap ℂ (SpinOps m) z) = _
  rw [spectralPair_diagonal]
  exact (firstTensor (Fock m) (Fock n)).commutes z

end Bost.Amenable.HigsonKasparov
