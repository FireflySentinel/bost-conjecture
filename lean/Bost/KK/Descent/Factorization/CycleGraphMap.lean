module

public import Bost.KK.Descent.Factorization.CycleGraphMapBasic

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

set_option backward.isDefEq.respectTransparency false

section Abstract

variable {U U' V V' : Obj.{u} 𝕜 G}

def mapCorner (P : CornerMultiplier U) (Q : CornerMultiplier U') (g : EquivHom U U')
    (hl : ∀ a, g.toHom (P.left a) = Q.left (g.toHom a))
    (hr : ∀ a, g.toHom (P.right a) = Q.right (g.toHom a)) :
    EquivHom P.cornerObject Q.cornerObject where
  toHom :=
    { toFun := fun a => ⟨g.toHom a.val, ⟨(hl _).symm.trans (congrArg g.toHom a.property.1),
        (hr _).symm.trans (congrArg g.toHom a.property.2)⟩⟩
      map_zero' := Subtype.ext (map_zero g.toHom)
      map_add' a b := Subtype.ext (map_add g.toHom a.val b.val)
      map_smul' r a := Subtype.ext (map_smul g.toHom r a.val)
      map_mul' a b := Subtype.ext (map_mul g.toHom a.val b.val)
      map_star' a := Subtype.ext (map_star g.toHom a.val) }
  equivariant k a := Subtype.ext (g.equivariant k a.val)

def mapKernel (p : EquivHom U V) (p' : EquivHom U' V') (g : EquivHom U U') (h : EquivHom V V')
    (comm : ∀ a, p'.toHom (g.toHom a) = h.toHom (p.toHom a)) :
    EquivHom (Kernel.obj p) (Kernel.obj p') where
  toHom :=
    { toFun := fun a => ⟨g.toHom a.val, (comm _).trans ((congrArg h.toHom a.property).trans (map_zero h.toHom))⟩
      map_zero' := Subtype.ext (map_zero g.toHom)
      map_add' a b := Subtype.ext (map_add g.toHom a.val b.val)
      map_smul' r a := Subtype.ext (map_smul g.toHom r a.val)
      map_mul' a b := Subtype.ext (map_mul g.toHom a.val b.val)
      map_star' a := Subtype.ext (map_star g.toHom a.val) }
  equivariant k a := Subtype.ext (g.equivariant k a.val)

end Abstract

namespace CycleGraphMapData

variable {X X' Y Y' : Obj.{u} 𝕜 G} {c : X.Cycle Y} {d : X'.Cycle Y'} {f : EquivHom X X'}
  (H : CycleGraphMapData c d f) (hc : Uniqueness.IsSA c) (hd : Uniqueness.IsSA d)

local notation "P" => cycleCorner c hc
local notation "Q" => cycleCorner d hd
local notation "D" => c.E.hilbert.adjointable
local notation "D'" => d.E.hilbert.adjointable

local instance cycleGraphCornerSourceCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleGraphCornerTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩

def cornerMap : EquivHom (cycleCornerObj c hc) (cycleCornerObj d hd) :=
  mapCorner P Q (H.graphMap hc hd) (H.graphMap_left hc hd) (H.graphMap_right hc hd)

theorem cornerMap_inclusion :
    (H.cornerMap hc hd).comp (Q).cornerInclusion = (P).cornerInclusion.comp (H.graphMap hc hd) :=
  EquivHom.ext (fun _ => rfl)

theorem cornerMap_quotient_apply (a : (P).cornerAlgebra) :
    (cycleCornerQuotient d hd).toHom ((H.cornerMap hc hd).toHom a) =
      f.toHom ((cycleCornerQuotient c hc).toHom a) := by
  change Matrix2.entry X' ((matrix2Map f).toHom a.val.val.1) 0 0 =
    f.toHom (Matrix2.entry X a.val.val.1 0 0)
  exact matrix2Map_entry f a.val.val.1 0 0

theorem cornerMap_quotient : (H.cornerMap hc hd).comp (cycleCornerQuotient d hd) = (cycleCornerQuotient c hc).comp f :=
  EquivHom.ext (fun a => H.cornerMap_quotient_apply hc hd a)

theorem cornerMap_split : (cycleCornerSplit c hc).comp (H.cornerMap hc hd) = f.comp (cycleCornerSplit d hd) := by
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  exact H.graphMap_diag hc hd 0 a

theorem graphMap_diag_comp (i : Fin 2) : (cycleDiag c hc i).comp (H.graphMap hc hd) = f.comp (cycleDiag d hd i) :=
  EquivHom.ext (fun a => H.graphMap_diag hc hd i a)

def kernelMap : EquivHom (Kernel.obj (cycleCornerQuotient c hc)) (Kernel.obj (cycleCornerQuotient d hd)) :=
  mapKernel (cycleCornerQuotient c hc) (cycleCornerQuotient d hd) (H.cornerMap hc hd) f
    (H.cornerMap_quotient_apply hc hd)

theorem kernelMap_inclusion :
    (H.kernelMap hc hd).comp (Kernel.incl (cycleCornerQuotient d hd)) =
      (Kernel.incl (cycleCornerQuotient c hc)).comp (H.cornerMap hc hd) :=
  EquivHom.ext (fun _ => rfl)

variable (s : EvenStandard c) (s' : EvenStandard d)

local instance cycleGraphCompactSourceStrong : c.E.StronglyContinuous := c.continuous_module
local instance cycleGraphCompactTargetStrong : d.E.StronglyContinuous := d.continuous_module
local instance cycleGraphCompactSourceSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c
local instance cycleGraphCompactTargetSeparable : SeparableSpace d.E.hilbert.V := moduleSeparable d

def compactMap : EquivHom (compactObj s.cornerData.E) (compactObj s'.cornerData.E) where
  toHom :=
    { toFun := fun T => ⟨H.amp T.val, H.compact T.val T.property⟩
      map_zero' := Subtype.ext (map_zero H.amp)
      map_add' a b := Subtype.ext (map_add H.amp a.val b.val)
      map_smul' r a := Subtype.ext (map_smul H.amp r a.val)
      map_mul' a b := Subtype.ext (map_mul H.amp a.val b.val)
      map_star' a := Subtype.ext (map_star H.amp a.val) }
  equivariant g a := Subtype.ext (H.equivariant g a.val)

theorem kernelMap_compact : (H.kernelMap hc hd).comp (cycleKernelCompact d hd s') =
    (cycleKernelCompact c hc s).comp (H.compactMap s s') :=
  EquivHom.ext (fun _ => rfl)

end CycleGraphMapData

end Bost.KK.Factorization
