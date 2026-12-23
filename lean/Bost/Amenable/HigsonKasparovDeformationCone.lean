module

public import Bost.Amenable.HigsonKasparovDeformationKernel

@[expose] public noncomputable section

open Set Filter Topology Metric ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def multiplyTime (s t : ClosedTime) : ClosedTime :=
  ⟨(s:ℝ)*(t:ℝ),mul_nonneg s.property.1 t.property.1,
    (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩

theorem multiplyTime_initial_right (s : ClosedTime) :
    multiplyTime s initialTime=initialTime :=
  Subtype.ext (mul_zero _)

theorem multiplyTime_initial_left (t : ClosedTime) :
    multiplyTime initialTime t=initialTime :=
  Subtype.ext (zero_mul _)

theorem multiplyTime_final_left (t : ClosedTime) :
    multiplyTime finalTime t=t :=
  Subtype.ext (one_mul _)

def timeComposition (s : ClosedTime) : C(ClosedTime,ClosedTime) :=
  ⟨multiplyTime s,(continuous_const.mul continuous_subtype_val).subtype_mk _⟩

def coneRescale (s : ClosedTime) (f : Cone (E:=E)) : Cone (E:=E) :=
  ⟨f.val.comp (timeComposition s),by
    change f.val (multiplyTime s initialTime)=0
    rw [multiplyTime_initial_right]
    exact f.property⟩

theorem coneRescale_initial (f : Cone (E:=E)) : coneRescale initialTime f=0 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change f.val (multiplyTime initialTime t)=0
  rw [multiplyTime_initial_left]
  exact f.property

theorem coneRescale_final (f : Cone (E:=E)) : coneRescale finalTime f=f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact congrArg f.val (multiplyTime_final_left t)

theorem dist_multiplyTime_le (s r t : ClosedTime) :
    dist (multiplyTime s t) (multiplyTime r t) ≤ dist s r := by
  change dist ((s:ℝ)*(t:ℝ)) ((r:ℝ)*(t:ℝ)) ≤ dist (s:ℝ) (r:ℝ)
  rw [Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (abs_nonneg _) t.property.2

theorem continuous_coneRescale (f : Cone (E:=E)) :
    Continuous (fun s => coneRescale s f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hu := CompactSpace.uniformContinuous_of_continuous f.val.continuous
  obtain ⟨δ,hδ,hnear⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun r hr => ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change dist (f.val.comp (timeComposition r)) (f.val.comp (timeComposition s)) ≤ ε/2
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro t
  exact (hnear ((dist_multiplyTime_le r s t).trans_lt hr)).le

def coneContraction : Cone (E:=E) →⋆ₙₐ[ℂ] C(ClosedTime,Cone (E:=E)) where
  toFun f := ⟨fun s => coneRescale s f,continuous_coneRescale f⟩
  map_zero' := ContinuousMap.ext fun _ => rfl
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => rfl
  map_star' _ := ContinuousMap.ext fun _ => rfl

theorem coneContraction_initial (f : Cone (E:=E)) : coneContraction f initialTime=0 :=
  coneRescale_initial f

theorem coneContraction_final (f : Cone (E:=E)) : coneContraction f finalTime=f :=
  coneRescale_final f

end Bost.Amenable.HigsonKasparov.Deformation
