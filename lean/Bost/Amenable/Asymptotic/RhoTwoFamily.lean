module

public import Bost.Amenable.Asymptotic.RhoTwoEntry

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Intertwining

variable {B : Obj.{u} ℂ G} {P : HilbertObj B.path} {t : I} {E : HilbertObj B}
  (f : ModuleFiber P t E)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩
local instance : Fact (IsCStar ℂ B.path.alg.carrier) := ⟨B.path.admissible.2.1⟩

theorem compactsInclusion_intertwines (r : ℝ) (k : E.compacts.alg.carrier)
    (k' : P.compacts.alg.carrier)
    (h : ∀ y, (E.compactsInclusion k).val (f.map y) = f.map ((P.compactsInclusion k').val y))
    (y : P.module.hilbert.V) :
    (E.compactsInclusion (r • k)).val (f.map y) =
      f.map ((P.compactsInclusion (r • k')).val y) := by
  rw [E.compactsInclusion_real_smul, P.compactsInclusion_real_smul, map_smul]
  exact congrArg (fun z => (r : ℂ) • z) (h y)

theorem matrixOp_intertwines {a b c d : E.module.hilbert.adjointable}
    {a' b' c' d' : P.module.hilbert.adjointable}
    (ha : ∀ z, a.val (f.map z) = f.map (a'.val z)) (hb : ∀ z, b.val (f.map z) = f.map (b'.val z))
    (hc : ∀ z, c.val (f.map z) = f.map (c'.val z)) (hd : ∀ z, d.val (f.map z) = f.map (d'.val z))
    (y : (sumModule P.module.hilbert P.module.hilbert).V) :
    (matrixOp E a b c d).val (doubleMap f y) = doubleMap f ((matrixOp P a' b' c' d').val y) := by
  rw [matrixOp_apply, matrixOp_apply]
  apply SumSpace.ext
  · change a.val (f.map y.1) + b.val (f.map y.2) = f.map (a'.val y.1 + b'.val y.2)
    rw [ha, hb, map_add]
  · change c.val (f.map y.1) + d.val (f.map y.2) = f.map (c'.val y.1 + d'.val y.2)
    rw [hc, hd, map_add]

end Intertwining

section Two

variable {B : Obj.{u} ℂ G} (c : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => c.target.module.hilbert
local notation "D" => sumModule c.target.module.hilbert c.target.module.hilbert

theorem rhoProjection_translate_sub (en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) (g : G) (x : openCube 1) :
    (sumEquivariant c.target.module c.target.module).translate g (rhoProjection c en x) -
        rhoProjection c en x =
      matrixOp c.target
        (c.target.module.translate g (rhoEntry c (en 0 0) x) - rhoEntry c (en 0 0) x)
        (c.target.module.translate g (rhoEntry c (en 0 1) x) - rhoEntry c (en 0 1) x)
        (c.target.module.translate g (rhoEntry c (en 1 0) x) - rhoEntry c (en 1 0) x)
        (c.target.module.translate g (rhoEntry c (en 1 1) x) -
          rhoEntry c (en 1 1) x) := by
  have h : c.target.module.translate g (1 + rhoEntry c (en 1 1) x) =
      1 + c.target.module.translate g (rhoEntry c (en 1 1) x) := by
    change multiplierAction c.target.module g (1 + rhoEntry c (en 1 1) x) = _
    rw [map_add, map_one]
    rfl
  change (sumEquivariant c.target.module c.target.module).translate g (rhoProjection c en x) -
    rhoProjection c en x = _
  rw [rhoProjection_apply, matrixOp_translate, matrixOp_sub, h, add_sub_add_left_eq_sub]

theorem continuous_translate_rhoProjection (en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) :
    Continuous fun g : G => translateFamily c.target.double g (rhoProjection c en) := by
  have e (g : G) : translateFamily c.target.double g (rhoProjection c en) =
      matrixFamily c.target (translateFamily c.target g (rhoEntry c (en 0 0)))
        (translateFamily c.target g (rhoEntry c (en 0 1)))
        (translateFamily c.target g (rhoEntry c (en 1 0)))
        (1 + translateFamily c.target g (rhoEntry c (en 1 1))) := by
    refine BoundedContinuousFunction.ext fun x => ?_
    have h : c.target.module.translate g (1 + rhoEntry c (en 1 1) x) =
        1 + c.target.module.translate g (rhoEntry c (en 1 1) x) := by
      change multiplierAction c.target.module g (1 + rhoEntry c (en 1 1) x) = _
      rw [map_add, map_one]
      rfl
    change (sumEquivariant c.target.module c.target.module).translate g (rhoProjection c en x) = _
    rw [rhoProjection_apply, matrixOp_translate, h]
    rfl
  simp only [e]
  exact continuous_matrixFamily c.target (continuous_translateFamily_rhoEntry c _)
    (continuous_translateFamily_rhoEntry c _) (continuous_translateFamily_rhoEntry c _)
    (continuous_const.add (continuous_translateFamily_rhoEntry c _))

theorem rhoProjection_family {en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)} (hh : ProjectionEntries en) : ProjectionFamily c.target.double (rhoProjection c en) := by
  refine ⟨fun x => ?_, tendsto_rhoProjection_adjoint c hh, fun x => ?_,
    tendsto_rhoProjection_square c hh, fun g x => ?_, fun g => ?_,
    continuous_translate_rhoProjection c en⟩
  · have e : star (rhoProjection c en x) - rhoProjection c en x =
        matrixOp c.target
          (star (rhoEntry c (en 0 0) x) - rhoEntry c (en 0 0) x)
          (star (rhoEntry c (en 1 0) x) - rhoEntry c (en 0 1) x)
          (star (rhoEntry c (en 0 1) x) - rhoEntry c (en 1 0) x)
          (star (rhoEntry c (en 1 1) x) - rhoEntry c (en 1 1) x) := by
      rw [rhoProjection_apply, matrixOp_star, matrixOp_sub, star_add, star_one,
        add_sub_add_left_eq_sub]
    have hs (a : C₀(openCube 1, C₀(openCube 1, ℂ))) :
        (star (rhoEntry c a x)).val ∈ (M).compactOperators :=
      KK.Uniqueness.star_val_mem_compact M (rhoEntry_mem c a x)
    change (star (rhoProjection c en x) - rhoProjection c en x).val ∈ (D).compactOperators
    rw [e]
    exact matrixOp_mem c.target ((M).compactOperators.sub_mem (hs _) (rhoEntry_mem c _ x))
      ((M).compactOperators.sub_mem (hs _) (rhoEntry_mem c _ x))
      ((M).compactOperators.sub_mem (hs _) (rhoEntry_mem c _ x))
      ((M).compactOperators.sub_mem (hs _) (rhoEntry_mem c _ x))
  · have hm (a b : C₀(openCube 1, C₀(openCube 1, ℂ))) :
        (rhoEntry c a x * rhoEntry c b x).val ∈ (M).compactOperators :=
      (M).adjointable_mul_mem_compact _ (rhoEntry_mem c b x)
    change (rhoProjection c en x * rhoProjection c en x - rhoProjection c en x).val ∈
      (D).compactOperators
    rw [rhoProjection_square_sub]
    exact matrixOp_mem c.target
      ((M).compactOperators.sub_mem ((M).compactOperators.add_mem (hm _ _) (hm _ _))
        (rhoEntry_mem c _ x))
      ((M).compactOperators.add_mem (hm _ _) (hm _ _))
      ((M).compactOperators.add_mem (hm _ _) (hm _ _))
      ((M).compactOperators.add_mem ((M).compactOperators.add_mem (hm _ _) (hm _ _))
        (rhoEntry_mem c _ x))
  · change ((sumEquivariant c.target.module c.target.module).translate g (rhoProjection c en x) -
      rhoProjection c en x).val ∈ (D).compactOperators
    rw [rhoProjection_translate_sub]
    exact matrixOp_mem c.target (translate_rhoEntry_mem c g _ x) (translate_rhoEntry_mem c g _ x)
      (translate_rhoEntry_mem c g _ x) (translate_rhoEntry_mem c g _ x)
  · exact (tendsto_matrixOp c.target (tendsto_translate_rhoEntry c g (en 0 0))
      (tendsto_translate_rhoEntry c g (en 0 1))
      (tendsto_translate_rhoEntry c g (en 1 0))
      (tendsto_translate_rhoEntry c g (en 1 1))).congr fun x =>
        (rhoProjection_translate_sub c en g x).symm

def rhoOddCycle : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) B.susp :=
  (rhoProjection_family c bottEntry_projectionEntries).cycle

end Two

end Bost.Asymptotic
