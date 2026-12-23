module

public import Bost.Statement.Assembly
public import Bost.TopSide.CutoffK
public import Bost.TopSide.ModelUniversal

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.TopSide

universe v

section Cutoff

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [ProperSMul G X]

omit [T2Space X] in
theorem Cutoff.isCutoffProjection (μ : Measure G) [IsHaarMeasure μ]
    (Y : Statement.CocompactSubspace G X) (c : Cutoff μ Y) :
    Statement.IsCutoffProjection (𝕜 := 𝕜) μ Y (c.projection 𝕜 (-1/2)) := by
  refine ⟨c.projection_idempotent 𝕜 _, c.function, c.compactSupport, c.nonneg, c.normalize, ?_⟩
  filter_upwards [LocallyCompact.HaarCrossedProduct.coe_ofIntegrable
    (α := Analytic.zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜))
    (c.coefficient 𝕜 (-1/2)) (c.integrable_coefficient 𝕜 _)] with g hg y
  change c.projection 𝕜 (-1/2) g y = _
  have h : c.projection 𝕜 (-1/2) g = c.coefficient 𝕜 (-1/2) g := hg
  rw [h, Cutoff.coefficient_apply, RCLike.algebraMap_eq_ofReal]
  congr 2
  rw [modularPower, modularFunction, show (-1/2 : ℝ) = -(1/2) by ring]

theorem exists_isCutoffProjection (μ : Measure G) [IsHaarMeasure μ] [LocallyCompactSpace X]
    [FirstCountableTopology X] (Y : Statement.CocompactSubspace G X) :
    ∃ e, Statement.IsCutoffProjection (𝕜 := 𝕜) μ Y e :=
  ⟨_, (Classical.choice (Y.exists_cutoff μ)).isCutoffProjection μ Y⟩

end Cutoff

section EG

universe u

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

instance small_model : Small.{u} (Model G) := by
  let d := TopologicalSpace.denseSeq C₀(G, ℝ)
  refine small_of_injective (f := fun φ : Model G => fun n => φ.1 (d n)) fun φ ψ h => ?_
  have hc (φ : Model G) : Continuous fun f : C₀(G, ℝ) => φ.1 f :=
    (WeakDual.toStrongDual φ.1).continuous
  have hd := (hc φ).ext_on (TopologicalSpace.denseRange_denseSeq C₀(G, ℝ)) (hc ψ)
    (by rintro _ ⟨n, rfl⟩; exact congrFun h n)
  exact Subtype.ext (DFunLike.coe_injective hd)

theorem egModelExists : Statement.EGModelExists.{u} G := by
  borelize G
  let H : Model G ≃ₜ Shrink.{u} (Model G) := Shrink.homeomorph (Model G)
  let : MulAction G (Shrink.{u} (Model G)) := H.toEquiv.symm.mulAction G
  have hH (g : G) (x : Shrink.{u} (Model G)) : H.symm (g • x) = g • H.symm x := by
    change H.symm (H (g • H.symm x)) = g • H.symm x
    exact H.symm_apply_apply _
  have hH' (g : G) (y : Model G) : H (g • y) = g • H y := by
    have h := hH g (H y)
    rw [H.symm_apply_apply] at h
    exact (H.symm_apply_eq.mp h).symm
  refine ⟨Shrink.{u} (Model G), inferInstance, inferInstance, ⟨?_⟩, ⟨?_⟩,
    H.symm.isEmbedding.t2Space, H.symm.isClosedEmbedding.locallyCompactSpace,
    H.symm.isEmbedding.secondCountableTopology, ?_⟩
  · exact H.continuous.comp (continuous_fst.smul (H.symm.continuous.comp continuous_snd))
  · have hF : IsProperMap (fun p : G × Model G => (p.1 • p.2, p.2)) :=
      ProperSMul.isProperMap_smul_pair
    have he : (fun p : G × Shrink.{u} (Model G) => (p.1 • p.2, p.2)) =
        (H.prodCongr H) ∘ (fun p : G × Model G => (p.1 • p.2, p.2)) ∘
          ((Homeomorph.refl G).prodCongr H.symm) := by
      funext p
      exact Prod.ext rfl (H.apply_symm_apply p.2).symm
    convert (H.prodCongr H).isProperMap.comp
      (hF.comp ((Homeomorph.refl G).prodCongr H.symm).isProperMap) using 1
    exact he
  · intro Z _ _ _ _ _ _ _
    refine ⟨?_, fun f f' hf hf' => ?_⟩
    · obtain ⟨f, hf⟩ := Model.exists_equivariant (G := G) Z
      exact ⟨(H : C(Model G, Shrink.{u} (Model G))).comp f, fun g z => by
        change H (f (g • z)) = g • H (f z)
        exact (congrArg H (hf g z)).trans (hH' g (f z))⟩
    · let f₀ : C(Z, Model G) := (H.symm : C(Shrink.{u} (Model G), Model G)).comp f
      let f₁ : C(Z, Model G) := (H.symm : C(Shrink.{u} (Model G), Model G)).comp f'
      have h₀ (g : G) (z : Z) : f₀ (g • z) = g • f₀ z := by
        change H.symm (f (g • z)) = g • H.symm (f z)
        exact (congrArg H.symm (hf g z)).trans (hH g (f z))
      have h₁ (g : G) (z : Z) : f₁ (g • z) = g • f₁ z := by
        change H.symm (f' (g • z)) = g • H.symm (f' z)
        exact (congrArg H.symm (hf' g z)).trans (hH g (f' z))
      let F := Model.homotopy f₀ f₁ h₀ h₁
      refine ⟨((ContinuousMap.Homotopy.refl (H : C(Model G, Shrink.{u} (Model G)))).comp
        F.toHomotopy).cast
        (ContinuousMap.ext fun z => H.apply_symm_apply (f z))
        (ContinuousMap.ext fun z => H.apply_symm_apply (f' z)), fun t g z => ?_⟩
      change H (F.toHomotopy (t, g • z)) = g • H (F.toHomotopy (t, z))
      exact (congrArg H (F.map_smul' t g z)).trans (hH' g _)

end EG

end Bost.TopSide
