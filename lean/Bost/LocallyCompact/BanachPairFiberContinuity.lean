module

public import Bost.LocallyCompact.BanachPairFiberOperators
public import Bost.LocallyCompact.BanachPairCompactAction
public import Bost.Analytic.KHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval Topology
open Filter ContinuousLinearMap MulOpposite

namespace Bost.Analytic.BanachPair.MapOver


variable {𝕜 : Type} {B C Z : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [TopologicalSpace Z]
    {f : Z → B →ₙₐ[𝕜] C} {E : BanachPair 𝕜 B} {F : BanachPair 𝕜 C}
    (h : ∀ t, MapOver (f t) E F) (l : F.Left →L[𝕜] E.Left) (r : F.Right →L[𝕜] E.Right)
    (hl : ∀ t, Function.RightInverse l (h t).left) (hr : ∀ t, Function.RightInverse r (h t).right)

local instance (priority := high) pairModuleOperatorModule {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    (P : BanachPair 𝕜 D) : Module 𝕜 P.moduleOperatorAlgebra := Submodule.module P.moduleOperatorAlgebra.toSubmodule

local instance (priority := high) pairCompactOperatorModule {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    (P : BanachPair 𝕜 D) : Module 𝕜 P.compactOperatorAlgebra := Submodule.module P.compactOperatorAlgebra.toSubmodule

local instance (priority := high) pairModuleOperatorNormedRing {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    (P : BanachPair 𝕜 D) : NormedRing P.moduleOperatorAlgebra := Subalgebra.normedRing _

local instance (priority := high) pairCompactOperatorNormedRing {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    (P : BanachPair 𝕜 D) : NonUnitalNormedRing P.compactOperatorAlgebra := NonUnitalSubalgebra.nonUnitalNormedRing _

local instance (priority := high) pairCompactOperatorNormedSpace {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    (P : BanachPair 𝕜 D) : NormedSpace 𝕜 P.compactOperatorAlgebra :=
  letI : NormedSpace 𝕜 P.moduleOperatorAlgebra := Submodule.normedSpace P.moduleOperatorAlgebra.toSubmodule
  Submodule.normedSpace P.compactOperatorAlgebra.toSubmodule

local instance (priority := high) pairCompactOperatorTower {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    (P : BanachPair 𝕜 D) : IsScalarTower 𝕜 P.compactOperatorAlgebra P.compactOperatorAlgebra :=
  ⟨fun a x y => Subtype.ext (smul_assoc a x.val y.val)⟩

local instance (priority := high) pairCompactOperatorComm {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
    (P : BanachPair 𝕜 D) : SMulCommClass 𝕜 P.compactOperatorAlgebra P.compactOperatorAlgebra :=
  ⟨fun a x y => Subtype.ext (smul_comm a x.val y.val)⟩

include hl hr in
theorem continuous_fiberCompact_parameter (T : E.compactOperatorAlgebra)
    (hNorm : ∀ t, ‖(h t).fiberOperator l r‖ ≤ 1)
    (hLeft : ∀ y, Continuous fun t => (h t).left y)
    (hRight : ∀ x, Continuous fun t => (h t).right x) :
    Continuous fun t => ((h t).fiberCompact l r (hl t) (hr t)).toFun T := by
  have hT : E.operatorComponents T.val ∈ E.compactOperators :=
    (E.mem_compactOperatorIdeal _).mp (TwoSidedIdeal.mem_asIdeal.mp T.property)
  have hRank (x : E.Right) (y : E.Left) :
      Continuous (fun t => (h t).fiberOperator l r (E.rankOne x y)) :=
    (F.continuous_rankOne.comp ((hRight x).prodMk (hLeft y))).congr fun t =>
      ((h t).fiberOperator_rankOne l r (hl t) (hr t) x y).symm
  have hc := E.continuous_compact_image (fun t => (h t).fiberOperator l r) hNorm hRank hT
  exact ((continuous_op.comp hc.fst).prodMk hc.snd).subtype_mk _ |>.subtype_mk _

include hl hr in
theorem norm_fiberCompact_le (t : Z) (T : E.compactOperatorAlgebra)
    (hNorm : ‖(h t).fiberOperator l r‖ ≤ 1) :
    ‖((h t).fiberCompact l r (hl t) (hr t)).toFun T‖ ≤ ‖T‖ := by
  change ‖(h t).fiberOperator l r (E.operatorComponents T.val)‖ ≤ ‖E.operatorComponents T.val‖
  exact (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hNorm)

include hl hr in
theorem continuous_fiberCompact_family (hNorm : ∀ t, ‖(h t).fiberOperator l r‖ ≤ 1)
    (hLeft : ∀ y, Continuous fun t => (h t).left y)
    (hRight : ∀ x, Continuous fun t => (h t).right x) :
    Continuous fun z : Z × E.compactOperatorAlgebra => ((h z.1).fiberCompact l r (hl z.1) (hr z.1)).toFun z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let q t := (h t).fiberCompact l r (hl t) (hr t)
  have h₁ : ∀ᶠ y : Z × E.compactOperatorAlgebra in 𝓝 z, dist y.2 z.2 < ε / 2 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt _ (half_pos hε)
  have h₂ : ∀ᶠ y : Z × E.compactOperatorAlgebra in 𝓝 z, dist (q y.1 z.2) (q z.1 z.2) < ε / 2 :=
    Metric.tendsto_nhds.mp
      ((continuous_fiberCompact_parameter h l r hl hr z.2 hNorm hLeft hRight).comp
        continuous_fst).continuousAt _ (half_pos hε)
  filter_upwards [h₁, h₂] with y hy hy'
  apply (dist_triangle _ (q y.1 z.2) _).trans_lt
  have hle : dist (q y.1 y.2) (q y.1 z.2) ≤ dist y.2 z.2 := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_fiberCompact_le h l r hl hr y.1 (y.2 - z.2) (hNorm y.1)
  linarith

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def fiberCompactK_endpoints {f : I → B →ₙₐ[𝕜] C}
    (h : ∀ t, MapOver (f t) E F)
    (hl : ∀ t, Function.RightInverse l (h t).left) (hr : ∀ t, Function.RightInverse r (h t).right)
    (hNorm : ∀ t, ‖(h t).fiberOperator l r‖ ≤ 1)
    (hLeft : ∀ y, Continuous fun t => (h t).left y)
    (hRight : ∀ x, Continuous fun t => (h t).right x) (j : ℤ) :=
  nonUnitalK_map_eq_of_algHomotopy (fun t => (h t).fiberCompact l r (hl t) (hr t))
    (continuous_fiberCompact_family h l r hl hr hNorm hLeft hRight) j

end Bost.Analytic.BanachPair.MapOver
