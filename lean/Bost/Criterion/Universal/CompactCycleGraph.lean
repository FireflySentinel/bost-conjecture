module

public import Bost.KK.Descent.Factorization.CycleAlgebraFull
public import Bost.KK.Descent.Factorization.Matrix2Morita

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal

open Analytic Statement KK KK.Factorization KK.RealCStar

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "M" => c.E.hilbert
local notation "P" => evenProjection c
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local instance compactGraphModuleContinuous : c.E.StronglyContinuous := c.continuous_module
local instance compactGraphModuleSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c
local notation "K" => compactObj c.E
local notation "J" => Kernel.obj (cycleCornerQuotient c hc)

local instance compactCycleGraphFact : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

def graphFirstProjection : EquivHom (cycleObject c hc) (Matrix2.obj X) where
  toHom :=
    { toFun := fun a => a.val.1
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant _ _ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem graphFirst_diag (i : Fin 2) :
    (cycleDiag c hc i).comp (graphFirstProjection c hc)=Matrix2.corner X i := by
  apply EquivHom.ext
  intro a
  apply Matrix2.entry_ext
  intro m n
  change Matrix2.entry X (matrixUnit i i a) m n=Matrix2.entry X ((Matrix2.corner X i).toHom a) m n
  rw [entry_matrixUnit,Matrix2.corner_entry]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem graphFirst_corner :
    ((cycleCorner c hc).cornerInclusion).comp (graphFirstProjection c hc)=
      (cycleCornerQuotient c hc).comp (Matrix2.corner X 0) := by
  apply EquivHom.ext
  intro a
  apply Matrix2.entry_ext
  intro m n
  change Matrix2.entry X a.val.val.1 m n=Matrix2.entry X ((Matrix2.corner X 0).toHom (Matrix2.entry X a.val.val.1 0 0)) m n
  rw [cornerEntry_eq c hc,Matrix2.corner_entry]

variable (hcomp : ∀ a : X.alg.carrier, (repHom c a).val∈c.E.hilbert.compactOperators)

include hcomp in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem liftMatrix_compact (a : compact (Matrix2.E X)) :
    (liftMatrix c a).val∈(M).compactOperators := by
  rw [liftMatrix_apply]
  change (∑ i : Fin 2, ∑ j : Fin 2, (liftedEntry c i j (Matrix2.entry X a i j)).val) ∈ _
  apply (M).compactOperators.sum_mem
  intro i _
  apply (M).compactOperators.sum_mem
  intro j _
  rw [liftedEntry_apply]
  exact (M).mul_adjointable_mem_compact _ ((M).adjointable_mul_mem_compact _ (hcomp _))

include hcomp in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem graphSecond_compact (a : A) : a.val.2.val∈(M).compactOperators := by
  have he := (cycleAlgebra_mem c hc a.val).mp a.property
  have h := (M).compactOperators.add_mem he (liftMatrix_compact c hcomp a.val.1)
  change ((a.val.2-liftMatrix c a.val.1)+liftMatrix c a.val.1).val∈_ at h
  rwa [sub_add_cancel] at h

def graphCompactProjection : EquivHom (cycleObject c hc) K where
  toHom :=
    { toFun := fun a => ⟨a.val.2,graphSecond_compact c hc hcomp a⟩
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl
      map_mul' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl
      map_star' _ := Subtype.ext rfl }
  equivariant _ _ := Subtype.ext rfl

def compactRepHom : EquivHom X K where
  toHom :=
    { toFun := fun a => ⟨repHom c a,hcomp a⟩
      map_zero' := Subtype.ext (map_zero (repHom c))
      map_add' a b := Subtype.ext (map_add (repHom c) a b)
      map_mul' a b := Subtype.ext (map_mul (repHom c) a b)
      map_smul' r a := Subtype.ext (map_smul (repHom c) r a)
      map_star' a := Subtype.ext (map_star (repHom c) a) }
  equivariant g a := Subtype.ext (translate_rep c g a).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem graphCompact_kernel :
    ((Kernel.incl (cycleCornerQuotient c hc)).comp (cycleCorner c hc).cornerInclusion).comp
      (graphCompactProjection c hc hcomp)=cycleKernelCompact c hc s :=
  EquivHom.ext fun _ => rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem graphCompact_diag (hgrade : c.grading=1) (i : Fin 2) :
    (cycleDiag c hc i).comp (graphCompactProjection c hc hcomp)=
      if i=0 then compactRepHom c hcomp else EquivHom.zero X K := by
  have hp : P=1 := by
    change (((1/2 : ℝ):𝕜)) • (1+c.grading)=1
    rw [hgrade,← two_smul 𝕜 (1:D),smul_smul]
    rw [show (((1/2:ℝ):𝕜))*2=1 by push_cast; norm_num,one_smul]
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  change liftMatrix c (matrixUnit i i a)=_
  rw [liftMatrix_matrixUnit,liftedEntry_apply,liftedProjection,liftedSwitch,ite_eq_left rfl,hp]
  by_cases hi : i=0
  · simp only [hi,ite_true,one_mul,mul_one]
    rfl
  · simp only [hi,ite_false,sub_self,zero_mul,mul_one]
    rfl

end Bost.Criterion.Universal
