module

public import Bost.Amenable.Asymptotic.RhoCycle
public import Bost.Amenable.Asymptotic.RhoChange

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Path

variable (B : Obj.{u} ℂ G)

def suspPathEquiv : IsometricStarAlgebraEquiv ℂ B.path.susp.alg.carrier B.susp.path.alg.carrier :=
  pathsStarEquiv 1

theorem suspPathEquiv_equivariant (g : G) (b : B.path.susp.alg.carrier) :
    (suspPathEquiv B).toLinearIsometryEquiv (B.path.susp.alg.action g b) =
      B.susp.path.alg.action g ((suspPathEquiv B).toLinearIsometryEquiv b) :=
  ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

variable {B} {P : HilbertObj B.path} {t : I} {E : HilbertObj B} (f : ModuleFiber P t E)

def suspFiber :
    ModuleFiber (P.suspension.changeCoefficients (suspPathEquiv B) (suspPathEquiv_equivariant B)) t
      E.suspension where
  map := constField f.map
  dense := by
    have hd := dense_weighted (𝕜 := ℂ) (Y := openCube 1) f.dense
    refine hd.mono fun x hx => ?_
    have hle : Submodule.span ℂ {q : C₀(openCube 1, E.module.hilbert.V) |
          ∃ v ∈ Set.range f.map, ∃ g h : C₀(openCube 1, ℂ), weighted (g * star h) v = q} ≤
        LinearMap.range (constField (Y := openCube 1) f.map).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨v, rfl⟩, g, h, rfl⟩
      exact LinearMap.mem_range.mpr ⟨weighted (g * star h) v,
        ZeroAtInftyContinuousMap.ext fun _ => map_smul f.map _ _⟩
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hle hx)
    exact ⟨y, hy⟩
  right _ _ := ZeroAtInftyContinuousMap.ext fun _ => f.right _ _
  inner _ _ := ZeroAtInftyContinuousMap.ext fun _ => f.inner _ _
  action g _ := ZeroAtInftyContinuousMap.ext fun _ => f.action g _

variable (V : openCube 1 →ᵇ P.module.hilbert.adjointable) (W : openCube 1 →ᵇ E.module.hilbert.adjointable)
  (hVW : ∀ (x : openCube 1) (y : P.module.hilbert.V), (W x).val (f.map y) = f.map ((V x).val y))

def UnitaryFamily.homotopy {E' : HilbertObj B} {W' : openCube 1 →ᵇ E'.module.hilbert.adjointable}
    {f' : ModuleFiber P 1 E'} {f₀ : ModuleFiber P 0 E}
    (h : UnitaryFamily P V) (h₀ : UnitaryFamily E W) (h₁ : UnitaryFamily E' W')
    (hW : ∀ (x : openCube 1) (y : P.module.hilbert.V), (W x).val (f₀.map y) = f₀.map ((V x).val y))
    (hW' : ∀ (x : openCube 1) (y : P.module.hilbert.V),
      (W' x).val (f'.map y) = f'.map ((V x).val y)) :
    EvenHomotopy h₀.cycle h₁.cycle where
  path := h.cycle.changeCoefficients (suspPathEquiv B) (suspPathEquiv_equivariant B)
  start := suspFiber f₀
  finish := suspFiber f'
  start_representation _ _ := ZeroAtInftyContinuousMap.ext fun _ => (map_smul f₀.map _ _).symm
  finish_representation _ _ := ZeroAtInftyContinuousMap.ext fun _ => (map_smul f'.map _ _).symm
  start_operator _ := ZeroAtInftyContinuousMap.ext fun x => hW x _
  finish_operator _ := ZeroAtInftyContinuousMap.ext fun x => hW' x _

def ProjectionFamily.homotopy {E' : HilbertObj B}
    {W' : openCube 1 →ᵇ E'.module.hilbert.adjointable}
    {f' : ModuleFiber P 1 E'} {f₀ : ModuleFiber P 0 E}
    (h : ProjectionFamily P V) (h₀ : ProjectionFamily E W) (h₁ : ProjectionFamily E' W')
    (hW : ∀ (x : openCube 1) (y : P.module.hilbert.V), (W x).val (f₀.map y) = f₀.map ((V x).val y))
    (hW' : ∀ (x : openCube 1) (y : P.module.hilbert.V),
      (W' x).val (f'.map y) = f'.map ((V x).val y)) :
    OddHomotopy h₀.cycle h₁.cycle where
  path := h.cycle.changeCoefficients (suspPathEquiv B) (suspPathEquiv_equivariant B)
  start := suspFiber f₀
  finish := suspFiber f'
  start_representation _ _ := ZeroAtInftyContinuousMap.ext fun _ => (map_smul f₀.map _ _).symm
  finish_representation _ _ := ZeroAtInftyContinuousMap.ext fun _ => (map_smul f'.map _ _).symm
  start_operator _ := ZeroAtInftyContinuousMap.ext fun x => hW x _
  finish_operator _ := ZeroAtInftyContinuousMap.ext fun x => hW' x _

end Path

end Bost.Asymptotic
