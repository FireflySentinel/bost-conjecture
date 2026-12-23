module

public import Bost.Criterion.GammaLift.CentralCycle

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.Factorization Analytic Statement Criterion.Gamma Criterion.Universal

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X D : Obj.{u} ℂ G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  (θX : CentralAction X Y) (θ : CentralAction D Y)

local instance centralCorTargetCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
local instance centralCorSourceCStar : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩

section Cycle

variable (c : X.Cycle D) (hc : Uniqueness.IsSA c)
  (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
    c.representation ((θX.hom f).fst a) x =
      (moduleCentral θ c.E.hilbert f).val (c.representation a x))

local instance centralCornerStrong : c.E.StronglyContinuous := c.continuous_module
local instance centralCornerSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cycleCorner_stable (f : C₀(Y, ℂ)) (z : (cycleCornerObj c hc).alg.carrier) :
    ∃ b', (CornerMultiplier.cornerInclusion (cycleCorner c hc)).toHom b' =
      ((cycleCentral θX θ c hc hC).hom f).fst
        ((CornerMultiplier.cornerInclusion (cycleCorner c hc)).toHom z) := by
  have h1 : Matrix2.projection X * z.val.val.1.val = z.val.val.1.val :=
    congrArg (fun w : (cycleObject c hc).alg.carrier => w.val.1.val) z.property.1
  have h2 : evenProjection c * z.val.val.2 = z.val.val.2 :=
    congrArg (fun w : (cycleObject c hc).alg.carrier => w.val.2) z.property.1
  have h3 : z.val.val.1.val * Matrix2.projection X = z.val.val.1.val :=
    congrArg (fun w : (cycleObject c hc).alg.carrier => w.val.1.val) z.property.2
  have h4 : z.val.val.2 * evenProjection c = z.val.val.2 :=
    congrArg (fun w : (cycleObject c hc).alg.carrier => w.val.2) z.property.2
  refine ⟨⟨cycleOp θX θ c hc hC f z.val,
    Subtype.ext (Prod.ext (Subtype.ext ?_) ?_),
    Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩, rfl⟩
  · exact (central_mul_right θX (Matrix2.E X) f _ _).symm.trans
      (congrArg (moduleCentral θX (Matrix2.E X).hilbert f * ·) h1)
  · exact (central_mul_right θ c.E f _ _).symm.trans
      (congrArg (moduleCentral θ c.E.hilbert f * ·) h2)
  · exact (central_mul_left θX (Matrix2.E X) f _ _).symm.trans
      (congrArg (moduleCentral θX (Matrix2.E X).hilbert f * ·) h3)
  · exact (central_mul_left θ c.E f _ _).symm.trans
      (congrArg (moduleCentral θ c.E.hilbert f * ·) h4)

def cornerCentral : CentralAction (cycleCornerObj c hc) Y :=
  restrictAction (cycleCentral θX θ c hc hC)
    (CornerMultiplier.cornerInclusion (cycleCorner c hc)) Subtype.val_injective
    (cycleCorner_stable θX θ c hc hC)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cornerCentral_val (f : C₀(Y, ℂ)) (z : (cycleCornerObj c hc).alg.carrier) :
    (((cornerCentral θX θ c hc hC).hom f).fst z).val = cycleOp θX θ c hc hC f z.val :=
  restrictAction_intertwines (cycleCentral θX θ c hc hC)
    (CornerMultiplier.cornerInclusion (cycleCorner c hc)) Subtype.val_injective
    (cycleCorner_stable θX θ c hc hC) f z

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem quotient_central (f : C₀(Y, ℂ)) (z : (cycleCornerObj c hc).alg.carrier) :
    (cycleCornerQuotient c hc).toHom (((cornerCentral θX θ c hc hC).hom f).fst z) =
      (θX.hom f).fst ((cycleCornerQuotient c hc).toHom z) := by
  change Matrix2.entry X (((cornerCentral θX θ c hc hC).hom f).fst z).val.val.1 0 0 = _
  rw [cornerCentral_val]
  exact entry_matrixOp θX f z.val.val.1 0 0

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem kernel_stable (f : C₀(Y, ℂ))
    (z : (Kernel.obj (cycleCornerQuotient c hc)).alg.carrier) :
    ∃ b', (Kernel.incl (cycleCornerQuotient c hc)).toHom b' =
      ((cornerCentral θX θ c hc hC).hom f).fst
        ((Kernel.incl (cycleCornerQuotient c hc)).toHom z) := by
  refine ⟨⟨((cornerCentral θX θ c hc hC).hom f).fst z.val, ?_⟩, rfl⟩
  change (cycleCornerQuotient c hc).toHom (((cornerCentral θX θ c hc hC).hom f).fst z.val) = 0
  have hz : (cycleCornerQuotient c hc).toHom z.val = 0 := z.property
  rw [quotient_central, hz, map_zero]

def kernelCentral : CentralAction (Kernel.obj (cycleCornerQuotient c hc)) Y :=
  restrictAction (cornerCentral θX θ c hc hC) (Kernel.incl (cycleCornerQuotient c hc))
    Subtype.val_injective (kernel_stable θX θ c hc hC)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem kernelCentral_val (f : C₀(Y, ℂ))
    (z : (Kernel.obj (cycleCornerQuotient c hc)).alg.carrier) :
    (((kernelCentral θX θ c hc hC).hom f).fst z).val =
      ((cornerCentral θX θ c hc hC).hom f).fst z.val :=
  restrictAction_intertwines (cornerCentral θX θ c hc hC)
    (Kernel.incl (cycleCornerQuotient c hc)) Subtype.val_injective
    (kernel_stable θX θ c hc hC) f z

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem diag_central (i : Fin 2) (f : C₀(Y, ℂ)) (a : X.alg.carrier) :
    (cycleDiag c hc i).toHom ((θX.hom f).fst a) =
      ((cycleCentral θX θ c hc hC).hom f).fst ((cycleDiag c hc i).toHom a) := by
  have h := matrixOp_matrixUnit θX f i a
  refine Subtype.ext (Prod.ext h.symm ?_)
  change liftMatrix c (matrixUnit i i ((θX.hom f).fst a)) =
    moduleCentral θ c.E.hilbert f * liftMatrix c (matrixUnit i i a)
  rw [← h, liftMatrix_central θX θ c hC]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem split_central (f : C₀(Y, ℂ)) (a : X.alg.carrier) :
    (cycleCornerSplit c hc).toHom ((θX.hom f).fst a) =
      ((cornerCentral θX θ c hc hC).hom f).fst ((cycleCornerSplit c hc).toHom a) := by
  refine Subtype.ext ?_
  rw [cornerCentral_val]
  exact diag_central θX θ c hc hC 0 f a

end Cycle

end Bost.Criterion.GammaLift
