module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.LocallyCompact

variable {𝕜 X V W : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)

def lpProdCoordinates : Lp (V × W) p μ →L[𝕜] Lp V p μ × Lp W p μ :=
  ((ContinuousLinearMap.fst 𝕜 V W).compLpL p μ).prod ((ContinuousLinearMap.snd 𝕜 V W).compLpL p μ)

def lpProdJoin : Lp V p μ × Lp W p μ →L[𝕜] Lp (V × W) p μ :=
  ((ContinuousLinearMap.inl 𝕜 V W).compLpL p μ).comp (ContinuousLinearMap.fst 𝕜 _ _) +
    ((ContinuousLinearMap.inr 𝕜 V W).compLpL p μ).comp (ContinuousLinearMap.snd 𝕜 _ _)

theorem lpProdCoordinates_fst_ae (u : Lp (V × W) p μ) :
    (fun x => (lpProdCoordinates (𝕜 := 𝕜) p μ u).1 x) =ᵐ[μ] fun x => (u x).1 :=
  (ContinuousLinearMap.fst 𝕜 V W).coeFn_compLpL u

theorem lpProdCoordinates_snd_ae (u : Lp (V × W) p μ) :
    (fun x => (lpProdCoordinates (𝕜 := 𝕜) p μ u).2 x) =ᵐ[μ] fun x => (u x).2 :=
  (ContinuousLinearMap.snd 𝕜 V W).coeFn_compLpL u

theorem lpProdJoin_ae (u : Lp V p μ) (v : Lp W p μ) :
    (lpProdJoin (𝕜 := 𝕜) p μ (u, v) : Lp (V × W) p μ) =ᵐ[μ] fun x => (u x, v x) := by
  let F := (ContinuousLinearMap.inl 𝕜 V W).compLpL p μ
  let G := (ContinuousLinearMap.inr 𝕜 V W).compLpL p μ
  filter_upwards [Lp.coeFn_add (F u) (G v), (ContinuousLinearMap.inl 𝕜 V W).coeFn_compLpL u,
    (ContinuousLinearMap.inr 𝕜 V W).coeFn_compLpL v] with x hadd hu hv
  change (F u + G v) x = (u x, v x)
  rw [hadd, Pi.add_apply, hu, hv]
  exact Prod.ext (add_zero _) (zero_add _)

def lpProdCoordinatesEquiv : Lp (V × W) p μ ≃L[𝕜] Lp V p μ × Lp W p μ where
  toLinearEquiv :=
    { (lpProdCoordinates (𝕜 := 𝕜) (V := V) (W := W) p μ).toLinearMap with
      invFun := lpProdJoin (𝕜 := 𝕜) p μ
      left_inv := by
        intro u
        apply Lp.ext
        refine (lpProdJoin_ae p μ _ _).trans ?_
        filter_upwards [lpProdCoordinates_fst_ae (𝕜 := 𝕜) p μ u, lpProdCoordinates_snd_ae (𝕜 := 𝕜) p μ u]
          with x h₁ h₂
        exact Prod.ext h₁ h₂
      right_inv := by
        rintro ⟨u,v⟩
        apply Prod.ext <;> apply Lp.ext
        · exact (lpProdCoordinates_fst_ae (𝕜 := 𝕜) p μ _).trans
            ((lpProdJoin_ae (𝕜 := 𝕜) p μ u v).fun_comp Prod.fst)
        · exact (lpProdCoordinates_snd_ae (𝕜 := 𝕜) p μ _).trans
            ((lpProdJoin_ae (𝕜 := 𝕜) p μ u v).fun_comp Prod.snd) }
  continuous_toFun := (lpProdCoordinates (𝕜 := 𝕜) (V := V) (W := W) p μ).continuous
  continuous_invFun := (lpProdJoin (𝕜 := 𝕜) (V := V) (W := W) p μ).continuous

theorem lpProdCoordinatesEquiv_fst_ae (u : Lp (V × W) p μ) :
    (fun x => (lpProdCoordinatesEquiv (𝕜 := 𝕜) p μ u).1 x) =ᵐ[μ] fun x => (u x).1 :=
  lpProdCoordinates_fst_ae (𝕜 := 𝕜) p μ u

theorem lpProdCoordinatesEquiv_snd_ae (u : Lp (V × W) p μ) :
    (fun x => (lpProdCoordinatesEquiv (𝕜 := 𝕜) p μ u).2 x) =ᵐ[μ] fun x => (u x).2 :=
  lpProdCoordinates_snd_ae (𝕜 := 𝕜) p μ u

def lpCoeffEquiv (e : V ≃L[𝕜] W) : Lp V p μ ≃L[𝕜] Lp W p μ where
  toLinearEquiv :=
    { (e.toContinuousLinearMap.compLpL p μ).toLinearMap with
      invFun := e.symm.toContinuousLinearMap.compLpL p μ
      left_inv := by
        intro u
        apply Lp.ext
        exact (e.symm.toContinuousLinearMap.coeFn_compLpL (e.toContinuousLinearMap.compLpL p μ u)).trans
          ((e.toContinuousLinearMap.coeFn_compLpL u).mono fun x hx =>
            (congrArg e.symm hx).trans (e.symm_apply_apply (u x)))
      right_inv := by
        intro v
        apply Lp.ext
        exact (e.toContinuousLinearMap.coeFn_compLpL (e.symm.toContinuousLinearMap.compLpL p μ v)).trans
          ((e.symm.toContinuousLinearMap.coeFn_compLpL v).mono fun x hx =>
            (congrArg e hx).trans (e.apply_symm_apply (v x))) }
  continuous_toFun := (e.toContinuousLinearMap.compLpL p μ).continuous
  continuous_invFun := (e.symm.toContinuousLinearMap.compLpL p μ).continuous

theorem lpCoeffEquiv_ae (e : V ≃L[𝕜] W) (u : Lp V p μ) :
    (lpCoeffEquiv p μ e u : Lp W p μ) =ᵐ[μ] fun x => e (u x) := e.toContinuousLinearMap.coeFn_compLpL u

end Bost.LocallyCompact
