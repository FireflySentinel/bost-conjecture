module

public import Bost.LocallyCompact.KasparovCycle
public import Bost.Analytic.HilbertModuleRestriction

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 : Type} {G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)
  (D : NonUnitalStarSubalgebra 𝕜 B) (V : Submodule 𝕜 E.hilbert.V)

local instance : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

variable (δ : IsometricAction 𝕜 G D) (hδ : ∀ g d, (δ g d).val = β g d.val)
  (hV : IsClosed (V : Set E.hilbert.V))
  (hRight : ∀ (d : D) (v : V), E.hilbert.right d.val v.val ∈ V)
  (hInner : ∀ (v w : V), E.hilbert.inner v.val w.val ∈ D)
  (hPos : ∀ v : V, ∃ d : D, E.hilbert.inner v.val v.val = star d.val * d.val)
  (hAct : ∀ g, MapsTo (E.act g) (V : Set E.hilbert.V) (V : Set E.hilbert.V))

def restrictedAct (g : G) : V ≃ₗᵢ[𝕜] V where
  toFun x := ⟨E.act g x.val, hAct g x.property⟩
  invFun x := ⟨E.act g⁻¹ x.val,hAct g⁻¹ x.property⟩
  left_inv x := Subtype.ext (by
    change E.act g⁻¹ (E.act g x.val) = x.val
    rw [← E.act_mul,inv_mul_cancel,E.act_one])
  right_inv x := Subtype.ext (E.act_inv g x.val)
  map_add' x y := Subtype.ext (map_add (E.act g) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (E.act g) r x.val)
  norm_map' x := (E.act g).norm_map x.val

def restrictCoefficients : EquivariantHilbertModule δ where
  hilbert := E.hilbert.restrictCoefficients D V hRight hInner hV hPos
  act := restrictedAct E V hAct
  act_one x := Subtype.ext (E.act_one x.val)
  act_mul g h x := Subtype.ext (E.act_mul g h x.val)
  act_right g x b := Subtype.ext (by
    change E.act g (E.hilbert.right b.val x.val) = E.hilbert.right (δ g b).val (E.act g x.val)
    rw [hδ,E.act_right])
  act_inner g x y := Subtype.ext (by
    change E.hilbert.inner (E.act g x.val) (E.act g y.val) =
      (δ g ⟨E.hilbert.inner x.val y.val,hInner x y⟩).val
    rw [hδ]
    exact E.act_inner g x.val y.val)

instance [E.StronglyContinuous] :
    (E.restrictCoefficients D V δ hδ hV hRight hInner hPos hAct).StronglyContinuous where
  continuous_orbit x := (StronglyContinuous.continuous_orbit (E := E) x.val).subtype_mk _

end Bost.Analytic.EquivariantHilbertModule
