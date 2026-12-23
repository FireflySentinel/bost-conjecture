module

public import Bost.Amenable.HigsonKasparovDiracEntries

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (H1 : HilbertModule.{0, u, u} ℂ D.alg.carrier)
  (e : H1.V ≃ₗᵢ[ℂ] essential F hD)

local notation "A" => P.obj.alg.carrier
local notation "M" => stinespring F hD

local instance adjointOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance adjointStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem inner_of_model (j : H1.V → (stinespring F hD).V)
    (hei : ∀ x y : H1.V, H1.inner x y = (stinespring F hD).inner (j x) (j y))
    (a : A) (x : H.module.hilbert.V) (u : H1.V) (y : H1.V)
    (hu : j u = (rep F hD a).val (baseIsometry F hD x)) (z : H.module.hilbert.V)
    (hz : z = baseProjection F hD ((rep F hD (star a)).val (j y))) :
    H1.inner u y = H.module.hilbert.inner x z := by
  refine (hei u y).trans ?_
  rw [hu, hz]
  exact (rep_star_inner F hD a _ _).trans (base_adjoint F hD x _)

omit [IsTopologicalGroup G] in
theorem inner_flip (u y : H1.V) (x z : H.module.hilbert.V)
    (h : H1.inner u y = H.module.hilbert.inner x z) :
    H.module.hilbert.inner z x = H1.inner y u := by
  rw [← H.module.hilbert.inner_star, ← H1.inner_star u y, h]

end Bost.Amenable.HigsonKasparov.ProperExtension
