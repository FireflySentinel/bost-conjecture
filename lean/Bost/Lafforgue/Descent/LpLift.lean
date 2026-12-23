module

public import Mathlib.Analysis.Normed.Group.ControlledClosure
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

open MeasureTheory

namespace Bost.Lafforgue

theorem compLpL_one_surjective {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (h : E →L[ℂ] F) (hh : Function.Surjective h) :
    Function.Surjective (h.compLpL 1 μ) := by
  obtain ⟨C, hC, hpre⟩ := h.exists_preimage_norm_le hh
  choose σ hσ hσn using hpre
  let T : Lp E 1 μ →L[ℂ] Lp F 1 μ := h.compLpL 1 μ
  let f : NormedAddGroupHom (Lp E 1 μ) (Lp F 1 μ) :=
    AddMonoidHom.mkNormedAddGroupHom (T : Lp E 1 μ →+ Lp F 1 μ) ‖T‖ fun v => T.le_opNorm v
  have hK : f.SurjectiveOnWith (Lp.simpleFunc F 1 μ) C := by
    intro g hg
    let s : SimpleFunc α F :=Lp.simpleFunc.toSimpleFunc (⟨g, hg⟩ : Lp.simpleFunc F 1 μ)
    have hs : (s : α → F) =ᵐ[μ] g := Lp.simpleFunc.toSimpleFunc_eq_toFun _
    have hsm : MemLp s 1 μ := Lp.simpleFunc.memLp _
    have hkm : MemLp (s.map σ) 1 μ :=
      hsm.of_le_mul (s.map σ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun a => by
          rw [SimpleFunc.map_apply]
          exact hσn (s a))
    refine ⟨hkm.toLp _, ?_, ?_⟩
    · change T (hkm.toLp _) = g
      apply Lp.ext
      filter_upwards [h.coeFn_compLpL (μ := μ) (p := 1) (hkm.toLp _), hkm.coeFn_toLp, hs]
        with a h1 h2 h3
      rw [h1, h2, SimpleFunc.map_apply, hσ, h3]
    · apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hkm.coeFn_toLp, hs] with a h2 h3
      rw [h2, SimpleFunc.map_apply, ← h3]
      exact hσn _
  have hcl := controlled_closure_of_complete hC one_pos hK
  intro y
  have hy : y ∈ (Lp.simpleFunc F 1 μ).topologicalClosure := by
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
    exact Lp.simpleFunc.dense ENNReal.one_ne_top y
  obtain ⟨x, hx, -⟩ := hcl y hy
  exact ⟨x, hx⟩

end Bost.Lafforgue
