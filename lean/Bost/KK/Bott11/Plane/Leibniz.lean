module

public import Bost.KK.Bott11.Plane.SchwartzCore
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction FourierTransform SchwartzMap ContDiff
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

structure SmoothComp where
  value : Euc →ᵇ ℂ
  compact : HasCompactSupport value
  smooth : ContDiff ℝ ∞ value

def derivativeFun (i : Fin 2) (f : SmoothComp) : Euc → ℂ := fun x => fderiv ℝ f.value x (basisDir i)

theorem derivativeFun_smooth (i : Fin 2) (f : SmoothComp) : ContDiff ℝ ∞ (derivativeFun i f) := by
  exact (contDiff_infty_iff_fderiv.1 f.smooth).2.clm_apply contDiff_const

def derivativeComp (i : Fin 2) (f : SmoothComp) : SmoothComp where
  value := ofCompactSupport (derivativeFun i f) (derivativeFun_smooth i f).continuous (f.compact.fderiv_apply ℝ _)
  compact := f.compact.fderiv_apply ℝ _
  smooth := derivativeFun_smooth i f

def mulSCValue (f : SmoothComp) (u : SC) : SC :=
  (f.compact.mono (Function.support_mul_subset_left f.value u)).toSchwartzMap (f.smooth.mul (u.smooth (⊤ : ℕ∞)))

theorem mulSCValue_apply (f : SmoothComp) (u : SC) (x : Euc) : mulSCValue f u x = f.value x*u x := rfl

def mulSC (f : SmoothComp) : SC →ₗ[ℂ] SC where
  toFun := mulSCValue f
  map_add' u v := by ext x; simp [mulSCValue_apply,mul_add]
  map_smul' a u := by ext x; simp [mulSCValue_apply,smul_eq_mul,mul_left_comm]

theorem mulSC_apply (f : SmoothComp) (u : SC) (x : Euc) : mulSC f u x = f.value x*u x := rfl

theorem mulSC_toLp (f : SmoothComp) (u : SC) : (mulSC f u).toLp 2 (volume : Measure Euc) = mulOp f.value (u.toLp 2 (volume : Measure Euc)) := by
  apply Lp.ext
  filter_upwards [(mulSC f u).coeFn_toLp 2,mulOp_ae f.value (u.toLp 2 (volume : Measure Euc)),u.coeFn_toLp 2] with x h h1 h2
  rw [h,h1,h2,mulSC_apply]

theorem deriv_mulSC (i : Fin 2) (f : SmoothComp) (u : SC) :
    deriv i (mulSC f u) = mulSC (derivativeComp i f) u+mulSC f (deriv i u) := by
  ext x
  rw [deriv_apply,add_apply,mulSC_apply,mulSC_apply,deriv_apply]
  change fderiv ℝ ((f.value : Euc → ℂ)*(u : Euc → ℂ)) x (basisDir i) = fderiv ℝ f.value x (basisDir i)*u x+f.value x*(fderiv ℝ u x (basisDir i))
  rw [fderiv_mul (f.smooth.differentiable (by simp) x) (u.differentiable x)]
  simp [mul_comm,add_comm]

theorem deriv_two_mulSC (i : Fin 2) (f : SmoothComp) (u : SC) :
    deriv i (deriv i (mulSC f u)) = mulSC f (deriv i (deriv i u)) +
      (deriv i (mulSC (derivativeComp i f) u) + mulSC (derivativeComp i f) (deriv i u)) := by
  rw [deriv_mulSC,deriv_add,deriv_mulSC i f (deriv i u)]
  abel

theorem lapShift_mulSC (a : ℝ) (f : SmoothComp) (u : SC) :
    lapShift a (mulSC f u) = mulSC f (lapShift a u) -
      ∑ i, (deriv i (mulSC (derivativeComp i f) u) + mulSC (derivativeComp i f) (deriv i u)) := by
  unfold lapShift
  simp only [deriv_two_mulSC,Finset.sum_add_distrib,map_sub,map_sum,map_smul]
  abel

theorem toLp_add (u v : SC) : (u+v).toLp 2 (volume : Measure Euc) = u.toLp 2 (volume : Measure Euc) + v.toLp 2 (volume : Measure Euc) := map_add (SchwartzMap.toLpCLM ℂ ℂ 2 volume) u v

theorem toLp_sub (u v : SC) : (u-v).toLp 2 (volume : Measure Euc) = u.toLp 2 (volume : Measure Euc) - v.toLp 2 (volume : Measure Euc) := map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 volume) u v

theorem toLp_sum {ι : Type*} (s : Finset ι) (u : ι → SC) : (∑ i ∈ s,u i).toLp 2 (volume : Measure Euc) = ∑ i ∈ s,(u i).toLp 2 (volume : Measure Euc) := map_sum (SchwartzMap.toLpCLM ℂ ℂ 2 volume) u s

abbrev scLp : SC →L[ℂ] H := SchwartzMap.toLpCLM ℂ ℂ 2 volume

theorem scLp_mulSC (f : SmoothComp) (u : SC) :
    scLp (mulSC f u) = mulOp f.value (scLp u) := mulSC_toLp f u

theorem qOp_scLp_lapShift (a : ℝ) (ha : 0 < a) (u : SC) :
    qOp a ha (scLp (lapShift a u)) = scLp u := qOp_lapShift a ha u

theorem rOp_scLp_lapShift (a : ℝ) (ha : 0 < a) (j : Fin 2) (u : SC) :
    rOp a ha j (scLp (lapShift a u)) = scLp (deriv j u) := rOp_lapShift a ha j u

theorem rOp_scLp_deriv (a : ℝ) (ha : 0 < a) (i j : Fin 2) (u : SC) :
    rOp a ha j (scLp (deriv i u)) = secondOp a ha i j (scLp u) := rOp_deriv a ha i j u

theorem rOp_lapShift_mulSC (a : ℝ) (ha : 0 < a) (j : Fin 2) (f : SmoothComp) (u : SC) :
    rOp a ha j (scLp (mulSC f (lapShift a u))) =
      scLp (deriv j (mulSC f u)) +
      ∑ i, (secondOp a ha i j (scLp (mulSC (derivativeComp i f) u)) +
        rOp a ha j (scLp (mulSC (derivativeComp i f) (deriv i u)))) := by
  have he := lapShift_mulSC a f u
  let w : Fin 2 → SC := fun i => deriv i (mulSC (derivativeComp i f) u) +
    mulSC (derivativeComp i f) (deriv i u)
  have he' : mulSC f (lapShift a u) = lapShift a (mulSC f u) + ∑ i,w i := by
    change mulSC f (lapShift a u) = lapShift a (mulSC f u) +
      ∑ i,(deriv i (mulSC (derivativeComp i f) u) + mulSC (derivativeComp i f) (deriv i u))
    rw [he]
    abel
  have hh (i : Fin 2) : rOp a ha j (scLp (w i)) =
      secondOp a ha i j (scLp (mulSC (derivativeComp i f) u)) +
        rOp a ha j (scLp (mulSC (derivativeComp i f) (deriv i u))) := by
    change rOp a ha j (scLp (deriv i (mulSC (derivativeComp i f) u) +
      mulSC (derivativeComp i f) (deriv i u))) = _
    rw [map_add,map_add,rOp_scLp_deriv]
  calc
    _ = rOp a ha j (scLp (lapShift a (mulSC f u))) + ∑ i,rOp a ha j (scLp (w i)) := by
      rw [he',map_add,map_sum,map_add,map_sum]
    _ = _ := by
      rw [rOp_scLp_lapShift]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => hh i)

theorem rOp_commutator_core (a : ℝ) (ha : 0 < a) (j : Fin 2) (f : SmoothComp) (u : SC) :
    rOp a ha j (mulOp f.value (scLp (lapShift a u))) -
      mulOp f.value (rOp a ha j (scLp (lapShift a u))) =
      mulOp (derivativeComp j f).value (scLp u) +
      ∑ i, (secondOp a ha i j (mulOp (derivativeComp i f).value (scLp u)) +
        rOp a ha j (mulOp (derivativeComp i f).value (scLp (deriv i u)))) := by
  let d : H := mulOp (derivativeComp j f).value (scLp u)
  let b : H := mulOp f.value (scLp (deriv j u))
  let S : H := ∑ i, (secondOp a ha i j (scLp (mulSC (derivativeComp i f) u)) +
      rOp a ha j (scLp (mulSC (derivativeComp i f) (deriv i u))))
  let W : H := ∑ i, (secondOp a ha i j (mulOp (derivativeComp i f).value (scLp u)) +
      rOp a ha j (mulOp (derivativeComp i f).value (scLp (deriv i u))))
  have hs : S = W := by
    unfold S W
    apply Finset.sum_congr rfl
    intro i _
    rw [scLp_mulSC,scLp_mulSC]
  have hd : scLp (deriv j (mulSC f u)) = d+b := by
    rw [deriv_mulSC,map_add,scLp_mulSC,scLp_mulSC]
  have hL : rOp a ha j (mulOp f.value (scLp (lapShift a u))) = (d+b)+S := by
    calc
      _ = rOp a ha j (scLp (mulSC f (lapShift a u))) :=
        congrArg (rOp a ha j) (scLp_mulSC f (lapShift a u)).symm
      _ = scLp (deriv j (mulSC f u))+S := rOp_lapShift_mulSC a ha j f u
      _ = (d+b)+S := congrArg (fun z : H => z+S) hd
  have hB : mulOp f.value (rOp a ha j (scLp (lapShift a u)))=b :=
    congrArg (mulOp f.value) (rOp_scLp_lapShift a ha j u)
  change rOp a ha j (mulOp f.value (scLp (lapShift a u))) -
    mulOp f.value (rOp a ha j (scLp (lapShift a u))) = d+W
  calc
    _ = (d+b)+S-b := congrArg₂ (· - ·) hL hB
    _ = d+S := by abel
    _ = d+W := congrArg (fun z : H => d+z) hs

theorem hilbertOp_mul_eval (A B : H →L[ℂ] H) (x : H) : (A*B) x=A (B x) := rfl

theorem rOp_commutator_identity (a : ℝ) (ha : 0 < a) (j : Fin 2) (f : SmoothComp) :
    rOp a ha j * mulOp f.value - mulOp f.value * rOp a ha j =
      mulOp (derivativeComp j f).value * qOp a ha + ∑ i,
      (secondOp a ha i j * mulOp (derivativeComp i f).value * qOp a ha +
        rOp a ha j * mulOp (derivativeComp i f).value * rOp a ha i) := by
  let A := rOp a ha j * mulOp f.value - mulOp f.value * rOp a ha j
  let B := mulOp (derivativeComp j f).value * qOp a ha + ∑ i,
      (secondOp a ha i j * mulOp (derivativeComp i f).value * qOp a ha +
        rOp a ha j * mulOp (derivativeComp i f).value * rOp a ha i)
  change A = B
  ext1 x
  have hd : DenseRange (fun u : SC => scLp (lapShift a u)) := dense_lapShift a ha
  refine DenseRange.induction_on (p := fun x : H => A x = B x) hd x
    (isClosed_eq A.continuous B.continuous) ?_
  intro u
  dsimp only [A,B]
  simp only [sub_apply,hilbertOp_mul_eval,add_apply,sum_apply,qOp_scLp_lapShift,rOp_scLp_lapShift]
  simpa only [rOp_scLp_lapShift] using rOp_commutator_core a ha j f u

end Bost.KK.Bott11.Plane
