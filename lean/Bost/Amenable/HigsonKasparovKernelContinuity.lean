module

public import Bost.Amenable.HigsonKasparovFormContinuity

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hF : ∀ a, Continuous fun g => F.map g a)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier

local instance kernelContinuityOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance kernelContinuityStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

include hF in
theorem continuous_singleForm_comp [E.StronglyContinuous]
    (q : E.hilbert.V × Algebraic (E := E) P) (x : E.hilbert.V) {g : G → G} {b : G → A}
    (hg : Continuous g) (hb : Continuous b) :
    Continuous fun y : G => singleForm F q (g y) x (b y) := by
  have h := continuous_singleForm F hF q x
  have h1 := h.comp (hg.prodMk hb)
  exact h1

include hF in
theorem continuous_kernelSum [E.StronglyContinuous]
    (q p : E.hilbert.V × Algebraic (E := E) P) {c : G → A} (hc : Continuous c) :
    Continuous fun g : G => ∑ k ∈ p.2.support,
      singleForm F q (g * k.group) (p.2 k) (c g * P.obj.alg.action g k.value) := by
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous fun g : G => c g * P.obj.alg.action g k.value :=
    hc.mul (IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) k.value)
  have h2 : Continuous fun g : G => g * k.group := continuous_id.mul continuous_const
  exact continuous_singleForm_comp F hF q (p.2 k) h2 h1

include hF in
theorem continuous_kernelForm [E.StronglyContinuous]
    (q p : E.hilbert.V × Algebraic (E := E) P) {c : G → A} (hc : Continuous c) :
    Continuous fun g : G => kernelForm F q p g (c g) := by
  have h1 := continuous_singleForm_comp F hF q p.1 continuous_id hc
  have h2 := continuous_kernelSum F hF q p hc
  refine Continuous.congr (h1.add h2) fun g => ?_
  exact (kernelForm_value F q p g (c g)).symm

end Bost.Amenable.HigsonKasparov.ProperExtension
