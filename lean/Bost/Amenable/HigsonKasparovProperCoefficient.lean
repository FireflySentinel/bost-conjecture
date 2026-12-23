module

public import Bost.Amenable.HigsonKasparovProperModuleAction
public import Bost.Amenable.HigsonKasparovKernelContinuity

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P) (hF : ∀ a, Continuous fun g => F.map g a)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier

local instance coefficientOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance coefficientStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

include hF in
theorem continuous_translation_coefficient [E.StronglyContinuous] (a : A)
    (p : E.hilbert.V × Algebraic (E := E) P) :
    Continuous fun g : G => (essentialModule F hD).inner
      (leftVector F hD d ⟨1, a⟩ (state F hD p))
      (translation F hD d g (leftVector F hD d ⟨1, a⟩ (state F hD p))) := by
  have h : (fun g : G => (essentialModule F hD).inner
        (leftVector F hD d ⟨1, a⟩ (state F hD p))
        (translation F hD d g (leftVector F hD d ⟨1, a⟩ (state F hD p)))) =
      fun g => kernelForm F p p g (star a * P.obj.alg.action g a) := by
    funext g
    rw [translation_leftVector]
    change (stinespring F hD).inner ((rep F hD a).val (state F hD p))
      ((leftAdjointable F hD (move g ⟨1, a⟩)).val (state F hD p)) = _
    have h1 := (stinespring F hD).isAdjoint_star (rep F hD a) (state F hD p)
      ((leftAdjointable F hD (move g ⟨1, a⟩)).val (state F hD p))
    have h2 : star (rep F hD a) * leftAdjointable F hD (move g ⟨1, a⟩) =
        leftAdjointable F hD ⟨g, star a * P.obj.alg.action g a⟩ := by
      rw [← map_star, rep_eq, leftAdjointable_mul]
      congr 1
      unfold move CrossedElement.mul
      change (⟨1 * (g * 1), star a * P.obj.alg.action 1 (P.obj.alg.action g a)⟩ :
        CrossedElement P) = _
      rw [mul_one, one_mul, P.obj.alg.action.one_apply]
    have h3 : (stinespring F hD).inner (state F hD p)
          ((leftAdjointable F hD ⟨g, star a * P.obj.alg.action g a⟩).val (state F hD p)) =
        kernelForm F p p g (star a * P.obj.alg.action g a) := by
      change (stinespring F hD).inner (state F hD p)
        (leftValue F hD ⟨g, star a * P.obj.alg.action g a⟩ (state F hD p)) = _
      rw [leftValue_state, state_inner, formPairing_leftMap_eq]
    rw [h1, ← h3, ← h2]
    rfl
  rw [h]
  exact continuous_kernelForm F hF p p (continuous_const.mul
    (IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) a))

end Bost.Amenable.HigsonKasparov.ProperExtension
