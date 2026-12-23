module

public import Bost.KK.Orbit.InductionData
public import Bost.KK.Orbit.ComponentOrbits

@[expose] public noncomputable section

open Set Topology
open scoped Classical

namespace Bost.KK.Orbit

universe v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] (U : OpenSubgroup G) (V : Subgroup G)

local instance mackeyAction : MulAction V (Cosets U) := inferInstance
local instance mackeyContinuous : ContinuousSMul V (Cosets U) := inferInstance

abbrev MackeyIndex := MulAction.orbitRel.Quotient V (Cosets U)

def mackeyClass (i : Cosets U) : MackeyIndex U V := Quotient.mk _ i

def mackeyStabilizer (o : MackeyIndex U V) : OpenSubgroup V :=
  ⟨MulAction.stabilizer V o.out,stabilizer_isOpen V o.out⟩

def mackeyOrbit (o : MackeyIndex U V) (j : Cosets (mackeyStabilizer U V o)) : Cosets U :=
  (representatives (mackeyStabilizer U V o) j) • o.out

theorem mackeyOrbit_class (o : MackeyIndex U V) (j : Cosets (mackeyStabilizer U V o)) :
    mackeyClass U V (mackeyOrbit U V o j) = o := by
  change mackeyClass U V ((representatives (mackeyStabilizer U V o) j) • o.out) = o
  exact (MulAction.orbitRel.Quotient.quotient_smul_eq (g := representatives (mackeyStabilizer U V o) j)).trans (Quotient.out_eq o)

theorem mackeyOrbit_injective (o : MackeyIndex U V) : Function.Injective (mackeyOrbit U V o) := by
  let W := mackeyStabilizer U V o
  intro i j h
  change representatives W i • o.out = representatives W j • o.out at h
  have hh : (representatives W j)⁻¹ * representatives W i ∈ W := by
    change ((representatives W j)⁻¹ * representatives W i) • o.out = o.out
    rw [mul_smul,h,inv_smul_smul]
  have he : ((representatives W j)⁻¹ * representatives W i) • origin W = origin W := fixes_origin W _ hh
  have h' := congrArg (representatives W j • ·) he
  rw [← mul_smul,mul_inv_cancel_left,representatives_smul,representatives_smul] at h'
  exact h'

theorem mackeyOrbit_surjective (o : MackeyIndex U V) (i : Cosets U)
    (hi : mackeyClass U V i = o) : ∃ j, mackeyOrbit U V o j = i := by
  let W := mackeyStabilizer U V o
  have h : mackeyClass U V i = mackeyClass U V o.out := hi.trans (Quotient.out_eq o).symm
  obtain ⟨v,hv⟩ := Quotient.exact h
  change v • o.out = i at hv
  let j := v • origin W
  have hk : (representatives W j)⁻¹ * v ∈ W := by
    apply (stabilizer_origin_iff W _).mp
    change ((representatives W j)⁻¹ * v) • origin W = origin W
    rw [mul_smul,show v • origin W = j from rfl]
    exact (congrArg ((representatives W j)⁻¹ • ·) (representatives_smul W j).symm).trans (inv_smul_smul _ _)
  have he : ((representatives W j)⁻¹ * v) • o.out = o.out := hk
  refine ⟨j,?_⟩
  change representatives W j • o.out = i
  have h' := congrArg (representatives W j • ·) he
  rw [← mul_smul,mul_inv_cancel_left,hv] at h'
  exact h'.symm

def mackeyOrbitEquiv :
    (Σ o : MackeyIndex U V,Cosets (mackeyStabilizer U V o)) ≃ Cosets U :=
  Equiv.ofBijective (fun p => mackeyOrbit U V p.1 p.2) (by
    constructor
    · intro ⟨o,i⟩ ⟨q,j⟩ h
      have he : o = q := (mackeyOrbit_class U V o i).symm.trans ((congrArg (mackeyClass U V) h).trans (mackeyOrbit_class U V q j))
      subst q
      exact congrArg (Sigma.mk o) (mackeyOrbit_injective U V o h)
    · intro i
      obtain ⟨j,hj⟩ := mackeyOrbit_surjective U V (mackeyClass U V i) i rfl
      exact ⟨⟨_,j⟩,hj⟩)

theorem mackeyOrbit_equivariant (o : MackeyIndex U V) (g : V)
    (j : Cosets (mackeyStabilizer U V o)) :
    mackeyOrbit U V o (g • j) = g • mackeyOrbit U V o j := by
  let W := mackeyStabilizer U V o
  have hk : (representatives W (g • j))⁻¹ * g * representatives W j ∈ W := by
    apply (stabilizer_origin_iff W _).mp
    change ((representatives W (g • j))⁻¹ * g * representatives W j) • origin W = origin W
    rw [mul_smul,mul_smul,representatives_smul]
    exact (congrArg ((representatives W (g • j))⁻¹ • ·) (representatives_smul W (g • j)).symm).trans (inv_smul_smul _ _)
  have hh : ((representatives W (g • j))⁻¹ * g * representatives W j) • o.out = o.out := hk
  have h' := congrArg (representatives W (g • j) • ·) hh
  rw [← mul_smul, mul_assoc (representatives W (g • j))⁻¹, mul_inv_cancel_left,mul_smul] at h'
  exact h'.symm

def mackeyConjugation (o : MackeyIndex U V) : mackeyStabilizer U V o →* U where
  toFun k := ⟨(representatives U o.out)⁻¹ * (k.val.val : G) * representatives U o.out,by
    apply (stabilizer_origin_iff U _).mp
    have hk : (k.val.val : G) • o.out = o.out := k.property
    change ((representatives U o.out)⁻¹ * (k.val.val : G) * representatives U o.out) • origin U = origin U
    rw [mul_smul,mul_smul,representatives_smul,hk]
    exact (congrArg ((representatives U o.out)⁻¹ • ·) (representatives_smul U o.out).symm).trans (inv_smul_smul _ _)⟩
  map_one' := by
    apply Subtype.ext
    change (representatives U o.out)⁻¹ * 1 * representatives U o.out = 1
    group
  map_mul' a b := by
    apply Subtype.ext
    change (representatives U o.out)⁻¹ * (a.val.val*b.val.val) * representatives U o.out =
      ((representatives U o.out)⁻¹ * a.val.val * representatives U o.out) *
      ((representatives U o.out)⁻¹ * b.val.val * representatives U o.out)
    group

theorem continuous_mackeyConjugation (o : MackeyIndex U V) : Continuous (mackeyConjugation U V o) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  change Continuous (fun k : mackeyStabilizer U V o =>
    (representatives U o.out)⁻¹ * k.val.val * representatives U o.out)
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const

theorem finite_mackeyCosets [CompactSpace (V ⧸ Subgroup.connectedComponentOfOne V)]
    (o : MackeyIndex U V) : Finite (Cosets (mackeyStabilizer U V o)) := by
  let r := fun v : V => v • o.out
  have hr : (range r).Finite := finite_orbit_almostConnected o.out
  let : Finite (range r) := hr.to_subtype
  apply Finite.of_injective (fun j => (⟨mackeyOrbit U V o j,representatives (mackeyStabilizer U V o) j,rfl⟩ : range r))
  intro i j h
  exact mackeyOrbit_injective U V o (congrArg Subtype.val h)

end Bost.KK.Orbit
