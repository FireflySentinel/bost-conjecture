module

public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open ContinuousLinearMap Set

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)
    (P : M.adjointable)

def fixedVectors : Submodule ℂ M.V := ((P.val-1) : M.V →L[ℂ] M.V).ker

@[simp] theorem mem_fixedVectors (x : M.V) : x ∈ M.fixedVectors P ↔ P.val x = x := by
  change P.val x-x = 0 ↔ P.val x = x
  exact sub_eq_zero

theorem fixedVectors_closed : IsClosed (M.fixedVectors P : Set M.V) :=
  (P.val-1).isClosed_ker

theorem right_mem_fixedVectors (b : B) (x : M.fixedVectors P) :
    M.right b x.val ∈ M.fixedVectors P := by
  rw [M.mem_fixedVectors,(M.isAdjoint_star P).rightLinear, (M.mem_fixedVectors P x.val).mp x.property]

def fixedRight : B →ₗ[ℂ] M.fixedVectors P →ₗ[ℂ] M.fixedVectors P :=
  LinearMap.mk₂ ℂ (fun b x => ⟨M.right b x.val,M.right_mem_fixedVectors P b x⟩)
    (fun b c x => Subtype.ext ((M.right.flip x.val).map_add b c))
    (fun r b x => Subtype.ext ((M.right.flip x.val).map_smul r b))
    (fun b x y => Subtype.ext ((M.right b).map_add x.val y.val))
    (fun r b x => Subtype.ext ((M.right b).map_smul r x.val))

def fixedHilbertModule : HilbertModule ℂ B where
  V := M.fixedVectors P
  complete := (M.fixedVectors_closed P).completeSpace_coe
  right := (M.fixedRight P).mkContinuous₂ 1 (fun b x => by
    rw [one_mul]
    exact M.right_bound b x.val)
  right_mul b c x := Subtype.ext (M.right_mul b c x.val)
  right_bound b x := M.right_bound b x.val
  inner x y := M.inner x.val y.val
  inner_add x y z := M.inner_add x.val y.val z.val
  inner_smul r x y := M.inner_smul r x.val y.val
  inner_right x y b := M.inner_right x.val y.val b
  inner_star x y := M.inner_star x.val y.val
  inner_positive x := M.inner_positive x.val
  inner_norm x := M.inner_norm x.val
  inner_bound x y := M.inner_bound x.val y.val

def projectToFixed (hIdem : P*P = P) : M.V →L[ℂ] (M.fixedHilbertModule P).V :=
  P.val.codRestrict (M.fixedVectors P) (fun x => (M.mem_fixedVectors P _).mpr
    (congrArg (fun T : M.adjointable => T.val x) hIdem))

@[simp] theorem projectToFixed_val (hIdem : P*P = P) (x : M.V) :
    (M.projectToFixed P hIdem x).val = P.val x := rfl

theorem projectToFixed_surjective (hIdem : P*P = P) : Function.Surjective (M.projectToFixed P hIdem) :=
  fun x => ⟨x.val,Subtype.ext ((M.mem_fixedVectors P x.val).mp x.property)⟩

theorem projectToFixed_inner (hIdem : P*P = P) (hStar : star P = P)
    (x : M.V) (y : (M.fixedHilbertModule P).V) :
    (M.fixedHilbertModule P).inner (M.projectToFixed P hIdem x) y = M.inner x y.val := by
  change M.inner (P.val x) y.val = _
  rw [M.isAdjoint_star P,hStar,(M.mem_fixedVectors P y.val).mp y.property]

def compressToFixedCLM (hIdem : P*P=P) : (M.V →L[ℂ] M.V) →L[ℂ]
    ((M.fixedHilbertModule P).V →L[ℂ] (M.fixedHilbertModule P).V) :=
  ((ContinuousLinearMap.compL ℂ (M.fixedHilbertModule P).V M.V (M.fixedHilbertModule P).V)
    (M.projectToFixed P hIdem)).comp
    ((ContinuousLinearMap.compL ℂ (M.fixedHilbertModule P).V M.V M.V).flip (M.fixedVectors P).subtypeL)

theorem compressToFixed_isAdjoint (hIdem : P*P=P) (hStar : star P=P) (T : M.adjointable) :
    (M.fixedHilbertModule P).IsAdjoint (M.compressToFixedCLM P hIdem T.val)
      (M.compressToFixedCLM P hIdem (star T).val) := by
  let L := M.compressToFixedCLM P hIdem
  intro x y
  change (M.fixedHilbertModule P).inner (M.projectToFixed P hIdem (T.val x.val)) y =
    (M.fixedHilbertModule P).inner x (M.projectToFixed P hIdem ((star T).val y.val))
  rw [M.projectToFixed_inner P hIdem hStar,M.isAdjoint_star T]
  change M.inner x.val ((star T).val y.val) = M.inner x.val (P.val ((star T).val y.val))
  have h := M.isAdjoint_star P x.val ((star T).val y.val)
  rw [hStar,(M.mem_fixedVectors P x.val).mp x.property] at h
  exact h

def compressToFixedAdjointable (hIdem : P*P=P) (hStar : star P=P) (T : M.adjointable) :
    (M.fixedHilbertModule P).adjointable :=
  ⟨M.compressToFixedCLM P hIdem T.val,M.compressToFixedCLM P hIdem (star T).val,
    M.compressToFixed_isAdjoint P hIdem hStar T⟩

theorem compressToFixed_star (hIdem : P*P=P) (hStar : star P=P) (T : M.adjointable) :
    star (M.compressToFixedAdjointable P hIdem hStar T) = M.compressToFixedAdjointable P hIdem hStar (star T) :=
  Subtype.ext (((M.fixedHilbertModule P).isAdjoint_star _).unique (M.compressToFixed_isAdjoint P hIdem hStar T))

theorem compressToFixed_odd (hIdem : P*P=P) (hStar : star P=P) (Γ H : M.adjointable)
    (hComm : Commute Γ P) (hOdd : Γ*H=-(H*Γ)) :
    let s := M.compressToFixedAdjointable P hIdem hStar
    s Γ*s H=-(s H*s Γ) := by
  let f := M.compressToFixedAdjointable P hIdem hStar
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change P.val (Γ.val (P.val (H.val x.val))) = -P.val (H.val (P.val (Γ.val x.val)))
  have ha (y : M.V) : Γ.val (P.val y)=P.val (Γ.val y) :=
    congrArg (fun T : M.adjointable => T.val y) hComm.eq
  have hb (y : M.V) : P.val (P.val y)=P.val y := congrArg (fun T : M.adjointable => T.val y) hIdem
  have hx : P.val x.val=x.val := (M.mem_fixedVectors P x.val).mp x.property
  have hc : Γ.val (H.val x.val)=-(H.val (Γ.val x.val)) :=
    congrArg (fun T : M.adjointable => T.val x.val) hOdd
  rw [ha (H.val x.val),hb,← ha x.val,hx,hc,map_neg]

end Bost.Analytic.HilbertModule
