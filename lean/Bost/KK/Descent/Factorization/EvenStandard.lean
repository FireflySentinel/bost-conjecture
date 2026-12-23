module

public import Bost.KK.Descent.Factorization.CycleMatrix
public import Bost.Criterion.Universal.CornerData
public import Bost.KK.HomomorphismHomotopy
public import Bost.KK.Zero

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G}

set_option backward.isDefEq.respectTransparency false

local instance evenStandardCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

theorem moduleSeparable (c : X.Cycle Y) : SeparableSpace c.E.hilbert.V := by
  obtain ⟨x,hx⟩ := c.countablyGenerated
  let S : ℕ → Set c.E.hilbert.V := fun n => Set.range (c.E.hilbert.right.flip (x n))
  have hs (n : ℕ) : IsSeparable (S n) := isSeparable_range (c.E.hilbert.right.flip (x n)).continuous
  have hS : (⋃ n,S n) = {z : c.E.hilbert.V | ∃ n b, c.E.hilbert.right b (x n)=z} := by
    ext z; simp [S]
  have hd : Dense (Submodule.span 𝕜 (⋃ n,S n) : Set c.E.hilbert.V) := hS.symm ▸ hx
  exact isSeparable_univ_iff.mp (hd.closure_eq ▸ ((IsSeparable.iUnion hs).span (R := 𝕜)).closure)

structure EvenStandard (c : X.Cycle Y) where
  create : Y.alg.carrier →L[𝕜] c.E.hilbert.V
  annihilate : c.E.hilbert.V →L[𝕜] Y.alg.carrier
  adjoint : ∀ b x, c.E.hilbert.inner (create b) x = star b*annihilate x
  annihilate_create : ∀ b, annihilate (create b)=b
  create_equivariant : ∀ g b, c.E.act g (create b)=create (Y.alg.action g b)
  annihilate_equivariant : ∀ g x, annihilate (c.E.act g x)=Y.alg.action g (annihilate x)
  even : ∀ b, c.grading.val (create b)=create b

namespace EvenStandard

variable {c : X.Cycle Y} (S : EvenStandard c)

abbrev cornerData : CornerData Y where
  E := c.E
  strong := c.continuous_module
  separable := moduleSeparable c
  countablyGenerated := c.countablyGenerated
  create := S.create
  annihilate := S.annihilate
  adjoint := S.adjoint
  annihilate_create := S.annihilate_create
  create_equivariant := S.create_equivariant
  annihilate_equivariant := S.annihilate_equivariant

theorem projection_create (b : Y.alg.carrier) : (evenProjection c).val (S.create b)=S.create b := by
  change (((1/2 : ℝ):𝕜)) • (S.create b+c.grading.val (S.create b))=S.create b
  rw [S.even,← two_smul 𝕜,smul_smul]
  rw [show (((1/2:ℝ):𝕜))*2=1 by push_cast; norm_num,one_smul]

end EvenStandard

def addEvenStandard (c : X.Cycle Y) : X.Cycle Y := sumCycleC c (selfCycle (EquivHom.zero X Y))

def addedEvenStandard (c : X.Cycle Y) : EvenStandard (addEvenStandard c) where
  create := (prodToSum c.E.hilbert (selfCycle (EquivHom.zero X Y)).E.hilbert).comp
    (ContinuousLinearMap.inr 𝕜 c.E.hilbert.V Y.alg.carrier)
  annihilate := (ContinuousLinearMap.snd 𝕜 c.E.hilbert.V Y.alg.carrier).comp
    (sumToProd c.E.hilbert (selfCycle (EquivHom.zero X Y)).E.hilbert)
  adjoint b x := by
    change c.E.hilbert.inner 0 x.1 + star b*(show Y.alg.carrier from x.2)=star b*(show Y.alg.carrier from x.2)
    rw [c.E.hilbert.inner_zero_left,zero_add]
  annihilate_create _ := rfl
  create_equivariant g b := by
    apply SumSpace.ext
    · exact map_zero _
    · rfl
  annihilate_equivariant _ _ := rfl
  even b := by
    apply SumSpace.ext
    · change c.grading.val 0=0; exact map_zero _
    · rfl

theorem addEvenStandard_SA (c : X.Cycle Y) (hc : Uniqueness.IsSA c) :
    Uniqueness.IsSA (addEvenStandard c) := by
  change star (diagAdj c.E.hilbert (selfCycle (EquivHom.zero X Y)).E.hilbert (c.operator,0))=_
  rw [← map_star]
  congr 1
  exact Prod.ext hc (star_zero _)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem addEvenStandard_class (c : X.Cycle Y) : cls (addEvenStandard c)=cls c := by
  rw [addEvenStandard,← cls_add_cls,← ofHom_eq_cls_selfCycle,ofHom_zero,add_zero]

end Bost.KK.Factorization
