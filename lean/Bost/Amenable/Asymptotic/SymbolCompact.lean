module

public import Bost.Amenable.Asymptotic.SymbolOuter

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

def SymbolVanishes (a : SymbolRing) : Prop :=
  Tendsto (fun z : openCube 1 × (openCube 1 × Square) => a z.1 z.2.1 z.2.2) (cocompact _) (𝓝 0)

theorem SymbolVanishes.exists_compact {a : SymbolRing} (h : SymbolVanishes a) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : Set (openCube 1 × (openCube 1 × Square)), IsCompact K ∧
      ∀ y x z, (y, (x, z)) ∉ K → ‖a y x z‖ ≤ ε := by
  have h1 : ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)), ‖a z.1 z.2.1 z.2.2‖ ≤ ε := by
    have h2 := Metric.tendsto_nhds.mp h ε hε
    refine h2.mono fun z hz => ?_
    rw [dist_zero_right] at hz
    exact hz.le
  obtain ⟨K, hK, hs⟩ := mem_cocompact.mp h1
  exact ⟨K, hK, fun y x z hz => hs hz⟩

theorem SymbolVanishes.tendsto_point {a : SymbolRing} (h : SymbolVanishes a) (y x : openCube 1) :
    Tendsto (a y x) (cocompact Square) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, hK, hs⟩ := h.exists_compact (half_pos hε)
  have hp : IsCompact ((fun w : openCube 1 × (openCube 1 × Square) => w.2.2) '' K) :=
    hK.image (continuous_snd.comp continuous_snd)
  filter_upwards [hp.compl_mem_cocompact] with z hz
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hs y x z fun hm => hz ⟨_, hm, rfl⟩) (half_lt_self hε)

theorem SymbolVanishes.tendsto_middle {a : SymbolRing} (h : SymbolVanishes a) (y : openCube 1) :
    Tendsto (a y) (cocompact (openCube 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, hK, hs⟩ := h.exists_compact (half_pos hε)
  have hp : IsCompact ((fun w : openCube 1 × (openCube 1 × Square) => w.2.1) '' K) :=
    hK.image (continuous_fst.comp continuous_snd)
  filter_upwards [hp.compl_mem_cocompact] with x hx
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun z =>
    hs y x z fun hm => hx ⟨_, hm, rfl⟩

theorem SymbolVanishes.tendsto_outer {a : SymbolRing} (h : SymbolVanishes a) :
    Tendsto a (cocompact (openCube 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, hK, hs⟩ := h.exists_compact (half_pos hε)
  have hp : IsCompact ((fun w : openCube 1 × (openCube 1 × Square) => w.1) '' K) :=
    hK.image continuous_fst
  filter_upwards [hp.compl_mem_cocompact] with y hy
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x =>
    (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun z =>
      hs y x z fun hm => hy ⟨_, hm, rfl⟩

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance symbolCompact1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

theorem innerOp_mem (N : Matrix (Fin 2) (Fin 2) PlaneSymbol)
    (hp : ∀ i j x, Tendsto (N i j x) (cocompact Square) (𝓝 0))
    (h0 : ∀ i j, Tendsto (N i j) (cocompact (openCube 1)) (𝓝 0)) :
    (innerOp.{u} G N).val ∈ (innerModule.{u} G).module.hilbert.compactOperators := by
  have hv (i j : Fin 2) :
      Tendsto (fun x => planeFamily.{u} G (N i j) x) (cocompact (openCube 1)) (𝓝 0) := by
    refine squeeze_zero_norm (fun x => (planeL.{u} G).le_opNorm (N i j x)) ?_
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp (h0 i j)).const_mul ‖planeL.{u} G‖
    rwa [mul_zero] at h
  have hk (i j : Fin 2) (x : openCube 1) :
      (planeFamily.{u} G (N i j) x).val ∈ (unitModule.{u} G).module.hilbert.compactOperators :=
    planeOp_mem G _ (hp i j x)
  exact fieldHom_mem (unitModule.{u} G).double _
    (fun x => matrixOp_mem (unitModule.{u} G) (hk 0 0 x) (hk 0 1 x) (hk 1 0 x) (hk 1 1 x))
    (tendsto_matrixOp (unitModule.{u} G) (hv 0 0) (hv 0 1) (hv 1 0) (hv 1 1))

theorem middleFamily_mem (P : Matrix (Fin 2) (Fin 2) SymbolRing)
    (h : ∀ i j, SymbolVanishes (P i j)) (y : openCube 1) :
    (middleFamily.{u} G P y).val ∈ (innerModule.{u} G).module.hilbert.compactOperators :=
  innerOp_mem G (symbolSlice y P) (fun i j x => (h i j).tendsto_point y x)
    fun i j => (h i j).tendsto_middle y

theorem tendsto_middleFamily (P : Matrix (Fin 2) (Fin 2) SymbolRing)
    (h : ∀ i j, SymbolVanishes (P i j)) :
    Tendsto (fun y => middleFamily.{u} G P y) (cocompact (openCube 1)) (𝓝 0) := by
  have hn (i j : Fin 2) : Tendsto (fun y => ‖P i j y‖) (cocompact (openCube 1)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (h i j).tendsto_outer
  have hs : Tendsto (fun y => ‖P 0 0 y‖ + ‖P 0 1 y‖ + ‖P 1 0 y‖ + ‖P 1 1 y‖)
      (cocompact (openCube 1)) (𝓝 0) := by
    simpa only [add_zero] using (((hn 0 0).add (hn 0 1)).add (hn 1 0)).add (hn 1 1)
  refine squeeze_zero_norm (a := fun y => innerBound.{u} G
    (‖P 0 0 y‖ + ‖P 0 1 y‖ + ‖P 1 0 y‖ + ‖P 1 1 y‖)) (fun y => ?_) ?_
  · refine norm_innerOp_le G _ fun i j => ?_
    change ‖P i j y‖ ≤ _
    have h0 : 0 ≤ ‖P 0 0 y‖ := by positivity
    have h1 : 0 ≤ ‖P 0 1 y‖ := by positivity
    have h2 : 0 ≤ ‖P 1 0 y‖ := by positivity
    have h3 : 0 ≤ ‖P 1 1 y‖ := by positivity
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  · have h := (hs.const_mul ‖planeL.{u} G‖).const_mul
      (‖cornerOne (unitModule.{u} G)‖ + ‖cornerTwo (unitModule.{u} G)‖ +
        ‖cornerThree (unitModule.{u} G)‖ + ‖cornerFour (unitModule.{u} G)‖)
    rw [mul_zero, mul_zero] at h
    exact h

theorem symbolOperator_mem (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing))
    (h : ∀ i j k l, SymbolVanishes (M i j k l)) :
    (symbolOperator.{u} G M).val ∈ (outerModule.{u} G).module.hilbert.compactOperators :=
  fieldHom_mem (innerModule.{u} G).double _
    (fun y => matrixOp_mem (innerModule.{u} G) (middleFamily_mem G _ (h 0 0) y)
      (middleFamily_mem G _ (h 0 1) y) (middleFamily_mem G _ (h 1 0) y)
      (middleFamily_mem G _ (h 1 1) y))
    (tendsto_matrixOp (innerModule.{u} G) (tendsto_middleFamily G _ (h 0 0))
      (tendsto_middleFamily G _ (h 0 1)) (tendsto_middleFamily G _ (h 1 0))
      (tendsto_middleFamily G _ (h 1 1)))

theorem translate_innerOp (g : G) (N : Matrix (Fin 2) (Fin 2) PlaneSymbol) :
    (innerModule.{u} G).module.translate g (innerOp G N) = innerOp G N := by
  have h (f : PlaneSymbol) : translateFamily (unitModule.{u} G) g (planeFamily G f) =
      planeFamily G f :=
    BoundedContinuousFunction.ext fun x => translate_planeOp G g (f x)
  refine (translate_fieldHom (unitModule.{u} G).double g _).trans ?_
  rw [matrixFamily_translate, h, h, h, h]
  rfl

theorem translate_symbolOperator (g : G)
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    (outerModule.{u} G).module.translate g (symbolOperator G M) = symbolOperator G M := by
  have h (P : Matrix (Fin 2) (Fin 2) SymbolRing) :
      translateFamily (innerModule.{u} G) g (middleFamily G P) = middleFamily G P :=
    BoundedContinuousFunction.ext fun y => translate_innerOp G g (symbolSlice y P)
  refine (translate_fieldHom (innerModule.{u} G).double g _).trans ?_
  rw [matrixFamily_translate, h, h, h, h]
  rfl

end Bost.Asymptotic
