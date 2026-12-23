module

public import Bost.Amenable.Asymptotic.RhoTwoFamily
public import Bost.Amenable.Asymptotic.OddKK

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Two

variable {B : Obj.{u} ℂ G} (c : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => c.target.module.hilbert
local notation "D" => sumModule c.target.module.hilbert c.target.module.hilbert

theorem rhoEntry_intertwines
    {d : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B.path}
    {t : I} (f : ModuleFiber d.target t c.target)
    (h : ∀ (s : Set.Ici (1 : ℝ)) (a : (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.carrier)
      (y : d.target.module.hilbert.V),
      (show compact c.target.module from c.morphism.map s a).val.val (f.map y) =
        f.map ((show compact d.target.module from d.morphism.map s a).val.val y))
    (a : C₀(openCube 1, C₀(openCube 1, ℂ))) (x : openCube 1) (z : d.target.module.hilbert.V) :
    (rhoEntry c a x).val (f.map z) = f.map ((rhoEntry d a x).val z) :=
  compactsInclusion_intertwines f (rhoWeight x) _ _
    (h (rhoTime x) (unitSectionHomTwo a)) z

def doubleFiber {d : HilbertObj B.path} {t : I} (f : ModuleFiber d t c.target) :
    ModuleFiber d.double t c.target.double where
  map := doubleMap f
  dense := denseRange_doubleMap f
  right x b := SumSpace.ext (f.right x.1 b) (f.right x.2 b)
  inner x y := by
    change c.target.module.hilbert.inner (f.map x.1) (f.map y.1) +
      c.target.module.hilbert.inner (f.map x.2) (f.map y.2) = _
    rw [f.inner, f.inner]
    rfl
  action g x := SumSpace.ext (f.action g x.1) (f.action g x.2)

theorem rhoProjection_intertwines (en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ))
    {d : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B.path}
    {t : I} (f : ModuleFiber d.target t c.target)
    (h : ∀ (s : Set.Ici (1 : ℝ)) (a : (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.carrier)
      (y : d.target.module.hilbert.V),
      (show compact c.target.module from c.morphism.map s a).val.val (f.map y) =
        f.map ((show compact d.target.module from d.morphism.map s a).val.val y))
    (x : openCube 1) (y : (sumModule d.target.module.hilbert d.target.module.hilbert).V) :
    (rhoProjection c en x).val (doubleMap f y) = doubleMap f ((rhoProjection d en x).val y) := by
  rw [rhoProjection_apply, rhoProjection_apply]
  refine matrixOp_intertwines f (rhoEntry_intertwines c f h _ x)
    (rhoEntry_intertwines c f h _ x) (rhoEntry_intertwines c f h _ x) (fun z => ?_) y
  change f.map z + (rhoEntry c (en 1 1) x).val (f.map z) =
    f.map (z + (rhoEntry d (en 1 1) x).val z)
  rw [rhoEntry_intertwines c f h, map_add]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def rhoOddHomotopy {x y : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B}
    (H : ModuleHomotopy x y) : OddHomotopy (rhoOddCycle x) (rhoOddCycle y) :=
  ProjectionFamily.homotopy (B := B) (P := H.path.target.double) (E := x.target.double)
    (E' := y.target.double) (W' := rhoProjection y bottEntry) (f₀ := doubleFiber x H.start)
    (f' := doubleFiber y H.finish) (rhoProjection H.path bottEntry) (rhoProjection x bottEntry)
    (rhoProjection_family H.path bottEntry_projectionEntries)
    (rhoProjection_family x bottEntry_projectionEntries)
    (rhoProjection_family y bottEntry_projectionEntries)
    (rhoProjection_intertwines x bottEntry H.start H.start_map)
    (rhoProjection_intertwines y bottEntry H.finish H.finish_map)

def rhoOdd : Classes (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B →
    OddClasses (Obj.unit (G := G) : Obj.{u} ℂ G) B.susp :=
  Quotient.map (rhoOddCycle (B := B)) fun c d (h : Relation.EqvGen _ c d) => by
    change Relation.EqvGen _ _ _
    induction h with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ (hxy.map rhoOddHomotopy)
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

def rhoTwo (x : Classes (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B) :
    (Obj.unit (G := G) : Obj.{u} ℂ G) ⟶ B.susp.susp :=
  oddClass (rhoOdd x)

theorem rhoTwo_mk : rhoTwo (Quotient.mk _ c) = cls (rhoOddCycle c).suspensionCycle := rfl

end Two

end Bost.Asymptotic
