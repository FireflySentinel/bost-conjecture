module

public import Bost.Amenable.Asymptotic.ConstantPath
public import Bost.Amenable.HigsonKasparovRestriction
public import Bost.Analytic.HilbertModuleDirectSum
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Amenable.HigsonKasparov.Join

open Bost.Analytic Bost.Asymptotic Bost.KK ProperExtension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Bost.KK.Obj.{u} ℂ G} (E E' : HilbertObj D)

local instance joinOrder : PartialOrder D.path.alg.carrier := CStarAlgebra.spectralOrder _
local instance joinStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def vanishing (t : I) : Submodule ℂ E.constantPath.module.hilbert.V where
  carrier := {f | (show C(I, E.module.hilbert.V) from f) t = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by
    change (show C(I, E.module.hilbert.V) from f) t + (show C(I, E.module.hilbert.V) from g) t = 0
    rw [hf, hg, add_zero]
  smul_mem' r f hf := by
    change r • (show C(I, E.module.hilbert.V) from f) t = 0
    rw [hf, smul_zero]

theorem isClosed_vanishing (t : I) :
    IsClosed (vanishing E t : Set E.constantPath.module.hilbert.V) :=
  by
    have h : Continuous fun f : C(I, E.module.hilbert.V) => f t := continuous_eval_const t
    exact isClosed_eq h continuous_const

theorem vanishing_right (t : I) (b : D.path.alg.carrier) (f : E.constantPath.module.hilbert.V)
    (hf : f ∈ vanishing E t) : E.constantPath.module.hilbert.right b f ∈ vanishing E t := by
  change E.module.hilbert.right ((show C(I, D.alg.carrier) from b) t)
    ((show C(I, E.module.hilbert.V) from f) t) = 0
  rw [show (show C(I, E.module.hilbert.V) from f) t = 0 from hf, map_zero]

theorem vanishing_act (t : I) (g : G) (f : E.constantPath.module.hilbert.V)
    (hf : f ∈ vanishing E t) : E.constantPath.module.act g f ∈ vanishing E t := by
  change E.module.act g ((show C(I, E.module.hilbert.V) from f) t) = 0
  rw [show (show C(I, E.module.hilbert.V) from f) t = 0 from hf, map_zero]

def vanishingModule (t : I) : EquivariantHilbertModule D.path.alg.action where
  hilbert := submoduleHilbert E.constantPath.module.hilbert (vanishing E t)
    (isClosed_vanishing E t) (vanishing_right E t)
  act g :=
    { toLinearEquiv :=
        { toFun := fun (f : vanishing E t) =>
            (⟨E.constantPath.module.act g f.val, vanishing_act E t g f.val f.property⟩ :
              vanishing E t)
          invFun := fun (f : vanishing E t) =>
            (⟨E.constantPath.module.act g⁻¹ f.val, vanishing_act E t g⁻¹ f.val f.property⟩ :
              vanishing E t)
          left_inv := fun (f : vanishing E t) => Subtype.ext (by
            change E.constantPath.module.act g⁻¹ (E.constantPath.module.act g f.val) = f.val
            rw [← E.constantPath.module.act_mul, inv_mul_cancel, E.constantPath.module.act_one])
          right_inv := fun (f : vanishing E t) => Subtype.ext (by
            change E.constantPath.module.act g (E.constantPath.module.act g⁻¹ f.val) = f.val
            rw [← E.constantPath.module.act_mul, mul_inv_cancel, E.constantPath.module.act_one])
          map_add' := fun (f f' : vanishing E t) =>
            Subtype.ext (map_add (E.constantPath.module.act g) f.val f'.val)
          map_smul' := fun r (f : vanishing E t) =>
            Subtype.ext (map_smul (E.constantPath.module.act g) r f.val) }
      norm_map' := fun (f : vanishing E t) =>
        (E.constantPath.module.act g).norm_map f.val }
  act_one := fun (f : vanishing E t) => Subtype.ext (E.constantPath.module.act_one f.val)
  act_mul g h := fun (f : vanishing E t) =>
    Subtype.ext (E.constantPath.module.act_mul g h f.val)
  act_right g := fun (f : vanishing E t) b =>
    Subtype.ext (E.constantPath.module.act_right g f.val b)
  act_inner g := fun (f f' : vanishing E t) =>
    E.constantPath.module.act_inner g f.val f'.val

def vanishingValue (t : I) :
    (vanishingModule E t).hilbert.V →L[ℂ] C(I, E.module.hilbert.V) :=
  LinearMap.mkContinuous
    { toFun := fun z => (show vanishing E t from z).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun z => le_of_eq (one_mul ‖z‖).symm

def joinModule : EquivariantHilbertModule D.path.alg.action :=
  HilbertModule.directSumEquivariant (vanishingModule E 1) (vanishingModule E' 0)

def joinFirst (f : (joinModule E E').hilbert.V) : C(I, E.module.hilbert.V) :=
  (show vanishing E 1 from ((show (vanishingModule E 1).hilbert.directSum
    (vanishingModule E' 0).hilbert |>.V from f).1)).val

def joinSecond (f : (joinModule E E').hilbert.V) : C(I, E'.module.hilbert.V) :=
  (show vanishing E' 0 from ((show (vanishingModule E 1).hilbert.directSum
    (vanishingModule E' 0).hilbert |>.V from f).2)).val

theorem joinFirst_one (f : (joinModule E E').hilbert.V) : joinFirst E E' f 1 = 0 :=
  (show vanishing E 1 from ((show (vanishingModule E 1).hilbert.directSum
    (vanishingModule E' 0).hilbert |>.V from f).1)).property

theorem joinSecond_zero (f : (joinModule E E').hilbert.V) : joinSecond E E' f 0 = 0 :=
  (show vanishing E' 0 from ((show (vanishingModule E 1).hilbert.directSum
    (vanishingModule E' 0).hilbert |>.V from f).2)).property

def joinMk (x : C(I, E.module.hilbert.V)) (y : C(I, E'.module.hilbert.V)) (hx : x 1 = 0)
    (hy : y 0 = 0) : (joinModule E E').hilbert.V :=
  ((vanishingModule E 1).hilbert.directSumCoordinates (vanishingModule E' 0).hilbert).symm
    ((⟨x, hx⟩ : vanishing E 1), (⟨y, hy⟩ : vanishing E' 0))

theorem joinFirst_joinMk (x : C(I, E.module.hilbert.V)) (y : C(I, E'.module.hilbert.V))
    (hx : x 1 = 0) (hy : y 0 = 0) : joinFirst E E' (joinMk E E' x y hx hy) = x := rfl

theorem joinSecond_joinMk (x : C(I, E.module.hilbert.V)) (y : C(I, E'.module.hilbert.V))
    (hx : x 1 = 0) (hy : y 0 = 0) : joinSecond E E' (joinMk E E' x y hx hy) = y := rfl

theorem join_ext (f g : (joinModule E E').hilbert.V) (h1 : joinFirst E E' f = joinFirst E E' g)
    (h2 : joinSecond E E' f = joinSecond E E' g) : f = g := by
  refine ((vanishingModule E 1).hilbert.directSumCoordinates
    (vanishingModule E' 0).hilbert).injective (Prod.ext ?_ ?_)
  · exact Subtype.ext h1
  · exact Subtype.ext h2

theorem join_inner_apply (f g : (joinModule E E').hilbert.V) (r : I) :
    (show C(I, D.alg.carrier) from (joinModule E E').hilbert.inner f g) r =
      E.module.hilbert.inner (joinFirst E E' f r) (joinFirst E E' g r) +
        E'.module.hilbert.inner (joinSecond E E' f r) (joinSecond E E' g r) := rfl

theorem continuous_joinFirst : Continuous (joinFirst E E') := by
  have h : Continuous fun f : (joinModule E E').hilbert.V =>
      (((vanishingModule E 1).hilbert.directSumCoordinates
        (vanishingModule E' 0).hilbert) f).1 :=
    continuous_fst.comp ((WithCStarModule.equivL ℂ
      (A := D.path.alg.carrierᵐᵒᵖ)).continuous)
  exact (vanishingValue E 1).continuous.comp h

theorem continuous_joinSecond : Continuous (joinSecond E E') := by
  have h : Continuous fun f : (joinModule E E').hilbert.V =>
      (((vanishingModule E 1).hilbert.directSumCoordinates
        (vanishingModule E' 0).hilbert) f).2 :=
    continuous_snd.comp ((WithCStarModule.equivL ℂ
      (A := D.path.alg.carrierᵐᵒᵖ)).continuous)
  exact (vanishingValue E' 0).continuous.comp h

def joinObj : HilbertObj D.path where
  module := joinModule E E'
  continuous := ⟨fun f => by
    have h (F : HilbertObj D) (t : I) (z : (vanishingModule F t).hilbert.V) :
        Continuous fun g : G => (vanishingModule F t).act g z := by
      let z' : vanishing F t := z
      have := F.constantPath.continuous
      have h := (EquivariantHilbertModule.StronglyContinuous.continuous_orbit
        (E := F.constantPath.module) z'.val)
      exact h.subtype_mk fun g => vanishing_act F t g z'.val z'.property
    exact ((vanishingModule E 1).hilbert.continuous_directSumCoordinates_symm
      (vanishingModule E' 0).hilbert).comp ((h E 1 _).prodMk (h E' 0 _))⟩
  separable := by
    have : SeparableSpace (vanishingModule E 1).hilbert.V :=
      inferInstanceAs (SeparableSpace (vanishing E 1))
    have : SeparableSpace (vanishingModule E' 0).hilbert.V :=
      inferInstanceAs (SeparableSpace (vanishing E' 0))
    exact ((vanishingModule E 1).hilbert.directSumCoordinates
      (vanishingModule E' 0).hilbert).symm.surjective.denseRange.separableSpace
      ((vanishingModule E 1).hilbert.continuous_directSumCoordinates_symm
        (vanishingModule E' 0).hilbert)

def lineFunction : C(I, ℂ) := ⟨fun r => ((r : ℝ) : ℂ),
  Complex.continuous_ofReal.comp continuous_subtype_val⟩

def joinStart : ModuleFiber (joinObj E E') 0 E where
  map :=
    { toFun := fun f => joinFirst E E' f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_eval_const (0 : I)).comp (continuous_joinFirst E E') }
  dense := Function.Surjective.denseRange fun y => by
    refine ⟨joinMk E E' ⟨fun r => (1 - lineFunction r) • y,
      (continuous_const.sub lineFunction.continuous).smul continuous_const⟩ 0 ?_ rfl, ?_⟩
    · change (1 - ((1 : ℝ) : ℂ)) • y = 0
      rw [Complex.ofReal_one, sub_self, zero_smul]
    · change (1 - ((0 : ℝ) : ℂ)) • y = y
      rw [Complex.ofReal_zero, sub_zero, one_smul]
  right _ _ := rfl
  inner x y := by
    have h : E'.module.hilbert.inner (joinSecond E E' x 0) (joinSecond E E' y 0) = 0 :=
      (congrArg (fun z => E'.module.hilbert.inner z (joinSecond E E' y 0))
        (joinSecond_zero E E' x)).trans (E'.module.hilbert.inner_zero_left _)
    refine Eq.trans ?_ (join_inner_apply E E' x y 0).symm
    exact ((congrArg (fun z => E.module.hilbert.inner (joinFirst E E' x 0)
      (joinFirst E E' y 0) + z) h).trans (add_zero _)).symm
  action _ _ := rfl

def joinFinish : ModuleFiber (joinObj E E') 1 E' where
  map :=
    { toFun := fun f => joinSecond E E' f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_eval_const (1 : I)).comp (continuous_joinSecond E E') }
  dense := Function.Surjective.denseRange fun y => by
    refine ⟨joinMk E E' 0 ⟨fun r => lineFunction r • y,
      lineFunction.continuous.smul continuous_const⟩ rfl ?_, ?_⟩
    · change ((0 : ℝ) : ℂ) • y = 0
      rw [Complex.ofReal_zero, zero_smul]
    · change ((1 : ℝ) : ℂ) • y = y
      rw [Complex.ofReal_one, one_smul]
  right _ _ := rfl
  inner x y := by
    have h : E.module.hilbert.inner (joinFirst E E' x 1) (joinFirst E E' y 1) = 0 :=
      (congrArg (fun z => E.module.hilbert.inner z (joinFirst E E' y 1))
        (joinFirst_one E E' x)).trans (E.module.hilbert.inner_zero_left _)
    refine Eq.trans ?_ (join_inner_apply E E' x y 1).symm
    exact ((congrArg (fun z => z + E'.module.hilbert.inner (joinSecond E E' x 1)
      (joinSecond E E' y 1)) h).trans (zero_add _)).symm
  action _ _ := rfl

end Bost.Amenable.HigsonKasparov.Join
