module

public import Bost.Amenable.Asymptotic.RhoTwoFamily
public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.PlaneMultiplier
public import Bost.Amenable.Asymptotic.Class

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Criterion.Universal

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoIdentity1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

def planeSymbolOf (b : PlaneB.{u} G) : Square →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (squareValue G b) (squareValue_continuous G b) ‖b‖
    (norm_squareValue_le G b)

theorem planeSymbolOf_apply (b : PlaneB.{u} G) (p : Square) :
    planeSymbolOf G b p = squareValue G b p := rfl

theorem planeSymbolOf_vanishes (b : PlaneB.{u} G) :
    Tendsto (planeSymbolOf G b) (cocompact Square) (𝓝 0) := squareValue_tendsto G b

def planeCompact (b : PlaneB.{u} G) : (unitModule.{u} G).compacts.alg.carrier :=
  (⟨planeOp G (planeSymbolOf G b), planeOp_mem G _ (planeSymbolOf_vanishes G b)⟩ :
    compact (unitModule.{u} G).module)

theorem inclusion_planeCompact (b : PlaneB.{u} G) :
    (unitModule.{u} G).compactsInclusion (planeCompact G b) = planeOp G (planeSymbolOf G b) :=
  rfl

def planeCompactHom : PlaneB.{u} G →⋆ₙₐ[ℂ] (unitModule.{u} G).compacts.alg.carrier where
  toFun := planeCompact G
  map_smul' r b := (unitModule.{u} G).compactsInclusion_injective (by
    rw [MonoidHom.id_apply, map_smul, inclusion_planeCompact, inclusion_planeCompact]
    have e : planeSymbolOf G (r • b) = r • planeSymbolOf G b := BoundedContinuousFunction.ext
      fun _ => rfl
    rw [e]
    exact map_smul (planeHom.{u} G) r _)
  map_zero' := (unitModule.{u} G).compactsInclusion_injective (by
    rw [map_zero, inclusion_planeCompact]
    have e : planeSymbolOf G (0 : PlaneB.{u} G) = 0 := BoundedContinuousFunction.ext fun _ => rfl
    rw [e]
    exact map_zero (planeHom.{u} G))
  map_add' a b := (unitModule.{u} G).compactsInclusion_injective (by
    rw [map_add, inclusion_planeCompact, inclusion_planeCompact, inclusion_planeCompact]
    have e : planeSymbolOf G (a + b) = planeSymbolOf G a + planeSymbolOf G b :=
      BoundedContinuousFunction.ext fun _ => rfl
    rw [e]
    exact map_add (planeHom.{u} G) _ _)
  map_mul' a b := (unitModule.{u} G).compactsInclusion_injective (by
    rw [map_mul, inclusion_planeCompact, inclusion_planeCompact, inclusion_planeCompact]
    have e : planeSymbolOf G (a * b) = planeSymbolOf G a * planeSymbolOf G b :=
      BoundedContinuousFunction.ext fun _ => rfl
    rw [e]
    exact map_mul (planeHom.{u} G) _ _)
  map_star' b := (unitModule.{u} G).compactsInclusion_injective (by
    rw [map_star, inclusion_planeCompact, inclusion_planeCompact]
    have e : planeSymbolOf G (star b) = star (planeSymbolOf G b) :=
      BoundedContinuousFunction.ext fun _ => rfl
    rw [e]
    exact map_star (planeHom.{u} G) _)

theorem continuous_planeCompact : Continuous (planeCompact.{u} G) :=
  AddMonoidHomClass.continuous_of_bound (planeCompactHom.{u} G) 1 fun b => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le (planeCompactHom.{u} G) b

theorem action_planeCompact (g : G) (b : PlaneB.{u} G) :
    (unitModule.{u} G).compacts.alg.action g (planeCompact G b) = planeCompact G b :=
  (unitModule.{u} G).compactsInclusion_injective (by
    rw [(unitModule.{u} G).compactsInclusion_equivariant, inclusion_planeCompact]
    exact translate_planeOp G g _)

def idMorphism : AsymptoticMorphism (cplxUnit.{u} G).susp.susp.alg.action
    (unitModule.{u} G).compacts.alg.action where
  map _ b := planeCompact G b
  bounded b := ⟨‖planeCompact G b‖, fun _ => le_rfl⟩
  continuous_time _ := continuous_const
  equicontinuous_orbit := by
    intro p₀
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    have h : Continuous fun p : G × (cplxUnit.{u} G).susp.susp.alg.carrier =>
        planeCompact.{u} G p.2 := (continuous_planeCompact G).comp continuous_snd
    refine (Metric.tendsto_nhds.mp (h.tendsto p₀) ε hε).mono fun p hp _ => ?_
    rw [action_planeCompact, action_planeCompact, dist_comm]
    exact hp
  asymptotic_mul a b := by
    refine tendsto_const_nhds.congr fun _ => ?_
    exact (sub_eq_zero.mpr (map_mul (planeCompactHom.{u} G) a b)).symm
  asymptotic_add a b := by
    refine tendsto_const_nhds.congr fun _ => ?_
    have h : planeCompact.{u} G (a + b) = planeCompact G a + planeCompact G b :=
      map_add (planeCompactHom.{u} G) a b
    rw [h, add_sub_cancel_left, sub_self]
  asymptotic_smul r a := by
    refine tendsto_const_nhds.congr fun _ => ?_
    exact (sub_eq_zero.mpr (map_smul (planeCompactHom.{u} G) r a)).symm
  asymptotic_star a := by
    refine tendsto_const_nhds.congr fun _ => ?_
    exact (sub_eq_zero.mpr (map_star (planeCompactHom.{u} G) a)).symm
  asymptotic_equivariant g a := by
    refine tendsto_const_nhds.congr fun _ => ?_
    have h : (cplxUnit.{u} G).susp.susp.alg.action g a = a := plane2_action G g a
    rw [h, action_planeCompact, sub_self]

def idCycle : ModuleCycle (cplxUnit.{u} G).susp.susp (plane2.{u} G) :=
  ⟨unitModule G, idMorphism G⟩

theorem rhoEntry_idCycle (a : C₀(openCube 1, C₀(openCube 1, ℂ))) (x : openCube 1) :
    rhoEntry (B := plane2.{u} G) (idCycle G) a x =
      planeOp G ((rhoWeight x : ℂ) • planeSymbolOf G (unitSectionHomTwo a)) := by
  change (unitModule.{u} G).compactsInclusion
    (rhoWeight x • planeCompact G (unitSectionHomTwo a)) = _
  have h : planeOp.{u} G ((rhoWeight x : ℂ) • planeSymbolOf G (unitSectionHomTwo a)) =
      (rhoWeight x : ℂ) • planeOp G (planeSymbolOf G (unitSectionHomTwo a)) :=
    map_smul (planeHom.{u} G) (rhoWeight x : ℂ) _
  rw [h, ← Complex.coe_smul (rhoWeight x) (planeCompact G (unitSectionHomTwo a)), map_smul,
    inclusion_planeCompact]
  rfl

end Bost.Asymptotic
