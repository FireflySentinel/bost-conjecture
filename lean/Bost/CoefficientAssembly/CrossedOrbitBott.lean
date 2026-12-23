module

public import Bost.CoefficientAssembly.CrossedOrbit
public import Bost.CoefficientAssembly.CrossedLimit
public import Bost.CoefficientAssembly.SystemMap
public import Bost.OrHom.Base

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.Spec Bost.TopK
open Bost.Strict (Orbit Weight)

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A : Type*} [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    {α : IsometricAction 𝕜 G A}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {ι : Type} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (BI 𝕜) := inferInstanceAs (DecidableEq (Fin 2 × Fin (BottData.c 𝕜)))

theorem crossedPushProjection_bott (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (v : Euclid (B 𝕜)) (p : CrossedProjections α X ι) :
    crossedPushProjection f hf (crossedBott v p) = crossedBott v (crossedPushProjection f hf p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [crossedPush, crossedBottPositioned, bottPositioned, embedPositioned, Function.comp_apply]
    rcases interleave (Next 𝕜 ι) (Next 𝕜 ι) i with (k | k) <;>
      rcases k with (k | k) <;> rfl

def crossedOrbitBottCocone (v : Euclid (B 𝕜)) :
    CrossedOrbitCocone α X ι (CrossedOrbitCoend α X (Next 𝕜 ι ⊕ Next 𝕜 ι)) where
  run _ x := crossedOrbitCell x.1 (crossedBott v (Quotient.mk _ x.2))
  cont T := by
    have hc : Continuous fun z : Weight T X × CrossedPositioned α T.T (ι ⊕ ι) =>
        crossedBottPositioned (ι := ι) v z.2 :=
      (continuous_crossedBottPositioned (α := α) (ι := ι) (X := T.T)).comp
        (continuous_const.prodMk continuous_snd)
    exact (continuous_crossedOrbitRep (α := α) (ι := Next 𝕜 ι ⊕ Next 𝕜 ι)).comp
      (continuous_fst.prodMk hc)
  balance := by
    intro T U a w p
    exact (crossedOrbitCell_bal a w
      (crossedBott v (Quotient.mk _ p : CrossedProjections α T.T ι))).trans
      (congrArg (crossedOrbitCell w) (crossedPushProjection_bott a.val a.property v (Quotient.mk _ p)))
  reference_eq x y hx hy := by
    let a := Classical.arbitrary x.1.T
    let b := Classical.arbitrary y.1.T
    change crossedOrbitCell x.2.1 (crossedBott v (Quotient.mk _ x.2.2 : CrossedProjections α x.1.T ι)) =
      crossedOrbitCell y.2.1 (crossedBott v (Quotient.mk _ y.2.2 : CrossedProjections α y.1.T ι))
    rw [crossedMk_eq_basepoint a x.2.2 hx, crossedMk_eq_basepoint b y.2.2 hy,
      crossedBott_base, crossedBott_base]
    exact Quot.sound (CrossedOrbitRel.pt _ _ rfl rfl)

def crossedOrbitBott (v : Euclid (B 𝕜)) :
    CrossedOrbitCoend α X ι → CrossedOrbitCoend α X (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  (crossedOrbitBottCocone v).descend

theorem crossedOrbitBott_cell {T : Orbit G} (w : Weight T X) (v : Euclid (B 𝕜))
    (p : CrossedProjections α T.T ι) :
    crossedOrbitBott v (crossedOrbitCell w p) = crossedOrbitCell w (crossedBott v p) :=
  Quotient.inductionOn p fun _ => rfl

theorem continuous_crossedOrbitBott :
    Continuous fun z : Euclid (B 𝕜) × CrossedOrbitCoend α X ι => crossedOrbitBott z.1 z.2 := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  let F : (Σ T : Orbit G, (Weight T X × CrossedPositioned α T.T (ι ⊕ ι)) × Euclid (B 𝕜)) →
      CrossedOrbitCoend α X (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
    fun z => crossedOrbitRep (ι := Next 𝕜 ι ⊕ Next 𝕜 ι) z.2.1.1
      (crossedBottPositioned (ι := ι) z.2.2 z.2.1.2)
  have hc : Continuous F := by
    apply continuous_sigma_iff.mpr
    intro T
    exact (continuous_crossedOrbitRep (α := α) (X := X) (T := T) (ι := Next 𝕜 ι ⊕ Next 𝕜 ι)).comp
      (continuous_fst.fst.prodMk ((continuous_crossedBottPositioned (α := α) (ι := ι) (X := T.T)).comp
        (continuous_snd.prodMk continuous_fst.snd)))
  exact (hc.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr (fun _ => rfl)

theorem crossedOrbitEval_bott (v : Euclid (B 𝕜)) (p : CrossedOrbitCoend α X ι) :
    crossedOrbitEval (crossedOrbitBott v p) = crossedBott v (crossedOrbitEval p) := by
  induction p using Quot.inductionOn with
  | _ p =>
    change crossedOrbitEval (crossedOrbitCell p.2.1
      (crossedBott v (Quotient.mk _ p.2.2 : CrossedProjections α p.1.T ι))) =
      crossedBott v (crossedPushProjection p.2.1.val p.2.1.property (Quotient.mk _ p.2.2))
    rw [crossedOrbitEval_cell, crossedPushProjection_bott]

theorem crossedOrbitMap_bott (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (v : Euclid (B 𝕜)) (p : CrossedOrbitCoend α X ι) :
    crossedOrbitMap f hf (crossedOrbitBott v p) = crossedOrbitBott v (crossedOrbitMap f hf p) :=
  Quot.inductionOn p fun _ => rfl

def crossedOrbitBasepoint (x : X) : CrossedOrbitCoend α X ι :=
  crossedOrbitCell (T := OrHom.regular G) ⟨fun g => (show G from g) • x, fun g t => mul_smul g t x⟩
    (crossedBasepoint (show (OrHom.regular G).T from (1 : G)))

theorem crossedOrbitRep_eq_basepoint (x : X) {T : Orbit G} (w : Weight T X)
    (p : CrossedPositioned α T.T (ι ⊕ ι)) (hp : p.val.2 = reference _ _) :
    crossedOrbitRep w p = crossedOrbitBasepoint x :=
  Quot.sound (CrossedOrbitRel.pt _ _ hp rfl)

theorem crossedOrbitCell_eq_basepoint (x : X) {T : Orbit G} (w : Weight T X)
    (p : CrossedProjections α T.T ι) (hp : crossedUnposition p = reference _ _) :
    crossedOrbitCell w p = crossedOrbitBasepoint x := by
  induction p using Quotient.inductionOn with
  | _ p => exact crossedOrbitRep_eq_basepoint x w p hp

@[simp] theorem crossedOrbitEval_base (x : X) :
    crossedOrbitEval (crossedOrbitBasepoint x : CrossedOrbitCoend α X ι) = crossedBasepoint x := by
  rw [crossedOrbitBasepoint, crossedOrbitEval_cell, crossedPushProjection_base]
  exact congrArg crossedBasepoint (one_smul G x)

theorem crossedOrbitBott_base (x : X) (v : Euclid (B 𝕜)) :
    crossedOrbitBott v (crossedOrbitBasepoint x : CrossedOrbitCoend α X ι) = crossedOrbitBasepoint x := by
  conv_lhs => rw [crossedOrbitBasepoint, crossedOrbitBott_cell]
  apply crossedOrbitCell_eq_basepoint x
  rw [crossedUnposition_bott, crossedUnposition_basepoint, structure_base]

theorem crossedOrbitBott_outer (x : X) {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖)
    (p : CrossedOrbitCoend α X ι) : crossedOrbitBott v p = crossedOrbitBasepoint x := by
  induction p using Quot.inductionOn with
  | _ z =>
    change crossedOrbitCell z.2.1
      (crossedBott v (Quotient.mk _ z.2.2 : CrossedProjections α z.1.T ι)) = _
    rw [crossedBott_outer (Classical.arbitrary z.1.T) hv]
    exact crossedOrbitCell_eq_basepoint x _ _ (crossedUnposition_basepoint _)

theorem finite_stabilizer_of_proper_weight {T : Orbit G} (w : Weight T (Proper.Simplex G)) (t : T.T) :
    Finite (MulAction.stabilizer G t) := by
  apply EFin.finite_of_fixed (MulAction.stabilizer G t)
  refine ⟨(w.val t).val, fun g hg => ?_⟩
  have hw : g • w.val t = w.val t := (w.property g t).symm.trans
    (congrArg w.val (show g • t = t from hg))
  exact congrArg Proper.Simplex.val hw

def crossedOrbitSystem (α : IsometricAction 𝕜 G A) (x : X) : BottSystem 𝕜 (CrossedProduct α) where
  Space a := CrossedOrbitCoend α X (Telescope.Width 𝕜 a)
  topology _ := inferInstance
  base _ := crossedOrbitBasepoint x
  bott _ := crossedOrbitBott
  continuous_bott _ := continuous_crossedOrbitBott
  bott_base _ := crossedOrbitBott_base x
  bott_outer _ := crossedOrbitBott_outer x
  forget _ := crossedUnposition ∘ crossedOrbitEval
  continuous_forget _ := continuous_crossedUnposition.comp continuous_crossedOrbitEval
  forget_base _ := by rw [Function.comp_apply, crossedOrbitEval_base, crossedUnposition_basepoint]
  forget_bott a v p :=
    (congrArg (crossedUnposition (ι := Telescope.Width 𝕜 (a + 1))) (crossedOrbitEval_bott v p)).trans
      (crossedUnposition_bott v (crossedOrbitEval p))

def crossedOrbitPositionMap (α : IsometricAction 𝕜 G A) (x : X) :
    BottSystem.CoeffMap (ContinuousAlgHom.id 𝕜 (CrossedProduct α))
      (crossedOrbitSystem α x) (crossedSystem α x) where
  stage _ := crossedOrbitEval
  continuous_stage _ := continuous_crossedOrbitEval
  stage_base _ := crossedOrbitEval_base x
  stage_bott _ := crossedOrbitEval_bott
  stage_forget _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)

variable [NeZero (BottData.d 𝕜)]

theorem crossedOrbit_evaluate_factor (α : IsometricAction 𝕜 G A) (x : X) (j : ℤ) :
    ((crossedSystem α x).evaluate j).comp ((crossedOrbitPositionMap α x).map j) =
      (crossedOrbitSystem α x).evaluate j := by
  rw [(crossedOrbitPositionMap α x).map_evaluate, TopK.map_id, AddMonoidHom.id_comp]

end Bost.CoefficientAssembly
