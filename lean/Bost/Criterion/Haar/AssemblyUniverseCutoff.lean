module

public import Bost.Criterion.Haar.AssemblyUniverseSpace

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.TopK.map Bost.Analytic.scalarQuotient
  Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.Analytic.RelativeK
  Bost.TopK.K
open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct TopSide

universe u v

attribute [local instance] Top.group

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν]
  (e : H ≃ₜ* G) (he : MeasurePreserving e ν μ)

section Cutoffs

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [MulAction H S] [ContinuousSMul H S] [ProperSMul H S] (hs : ∀ (h : H) (s : S), h • s = e h • s)

theorem transportK_cutoff (Z : CocompactSubspace G S) :
    universeTransportK μ ν e he (spaceObj 𝕜 Z) (cutoff μ 𝕜 Z) =
      nonUnitalKComparisonMap (crossed ν (spaceTransportHom (𝕜 := 𝕜) e hs Z))
        (continuous_crossed ν _) 0 (cutoff ν 𝕜 (subspaceTransport e hs Z)) := by
  refine (Z.exists_cutoff μ).elim fun c => ?_
  let c' := cutoffTransport μ ν e he hs Z c
  have hc : cutoff μ 𝕜 Z = idealIdempotentKZero (𝕜 := 𝕜) (c.projection 𝕜 (-1 / 2))
      (c.projection_idempotent 𝕜 (-1 / 2)) :=
    CocompactSubspace.cutoffClass_eq 𝕜 Z c (-1 / 2)
  have hc' : cutoff ν 𝕜 (subspaceTransport e hs Z) =
      idealIdempotentKZero (𝕜 := 𝕜) (c'.projection 𝕜 (-1 / 2))
        (c'.projection_idempotent 𝕜 (-1 / 2)) :=
    CocompactSubspace.cutoffClass_eq 𝕜 (subspaceTransport e hs Z) c' (-1 / 2)
  have hp : transportAlg μ ν e he (spaceObj 𝕜 Z) (c.projection 𝕜 (-1 / 2)) =
      crossed ν (spaceTransportHom (𝕜 := 𝕜) e hs Z) (c'.projection 𝕜 (-1 / 2)) := by
    apply HaarCrossedProduct.ext
    have h₁ := coe_transportAlg μ ν e he (spaceObj 𝕜 Z) (c.projection 𝕜 (-1 / 2))
    have h₂ := he.quasiMeasurePreserving.ae
      (HaarCrossedProduct.coe_ofIntegrable
        (α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Z) (A := 𝕜))
        (c.coefficient 𝕜 (-1 / 2)) (c.integrable_coefficient 𝕜 (-1 / 2)))
    have h₃ := HaarCrossedProduct.coe_mapCoefficients (μ := ν)
      (spaceTransportHom (𝕜 := 𝕜) e hs Z).toHom.toNonUnitalAlgHom
      (Haar.continuous (spaceTransportHom (𝕜 := 𝕜) e hs Z))
      (spaceTransportHom (𝕜 := 𝕜) e hs Z).equivariant (c'.projection 𝕜 (-1 / 2))
    have h₄ := HaarCrossedProduct.coe_ofIntegrable
      (α := zeroAtInftyAction (𝕜 := 𝕜) (G := H) (X := subspaceTransport e hs Z) (A := 𝕜))
      (c'.coefficient 𝕜 (-1 / 2)) (c'.integrable_coefficient 𝕜 (-1 / 2))
    filter_upwards [h₁, h₂, h₃, h₄] with x x₁ x₂ x₃ x₄
    have hk : (show C₀(Z, 𝕜) from c'.coefficient 𝕜 (-1 / 2) x) =
        c.coefficient 𝕜 (-1 / 2) (e x) := by
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change Algebra.algebraMap ℝ 𝕜 (modularPower (-1 / 2) x *
          Real.sqrt (c.function (y : Z) * c.function (x⁻¹ • (show subspaceTransport e hs Z from y)))) =
        Algebra.algebraMap ℝ 𝕜 (modularPower (-1 / 2) (e x) *
          Real.sqrt (c.function y * c.function ((e x)⁻¹ • y)))
      have m : modularPower (-1 / 2) x = modularPower (-1 / 2) (e x) := by
        unfold modularPower modularFunction
        rw [← map_inv e x]
        exact congrArg (fun t : NNReal => (t : ℝ) ^ (-1 / 2 : ℝ))
          (modularCharacterFun_transport μ ν e he x⁻¹).symm
      rw [m]
      exact congrArg (fun t => Algebra.algebraMap ℝ 𝕜 (modularPower (-1 / 2) (e x) *
        Real.sqrt (c.function y * c.function t)))
        (Subtype.ext (transport_inv_smul e hs x (y : S)))
    exact x₁.trans (x₂.trans (hk.symm.trans ((x₃.trans x₄).symm)))
  refine (congrArg (universeTransportK μ ν e he (spaceObj 𝕜 Z)) hc).trans ?_
  refine Eq.trans ?_ (congrArg (nonUnitalKComparisonMap
    (crossed ν (spaceTransportHom (𝕜 := 𝕜) e hs Z)) (continuous_crossed ν _) 0) hc').symm
  refine (map_idealIdempotentKZero (transportAlg μ ν e he (spaceObj 𝕜 Z))
    (continuous_transportAlg μ ν e he _) _ _).trans ?_
  refine Eq.trans ?_ (map_idealIdempotentKZero (crossed ν (spaceTransportHom (𝕜 := 𝕜) e hs Z))
    (continuous_crossed ν _) _ _).symm
  have hidem (p q : GAlgebra.Crossed ν ((groupPullback.{u} (𝕜 := 𝕜) e).obj (spaceObj 𝕜 Z)).alg)
      (hp : p * p = p) (hq : q * q = q) (h : p = q) :
      idealIdempotentKZero (𝕜 := 𝕜) p hp = idealIdempotentKZero (𝕜 := 𝕜) q hq := by
    subst h
    rfl
  exact hidem _ _ _ _ hp

theorem transport_assembly_stage (Y : Obj.{u} 𝕜 G) (Z : CocompactSubspace G S)
    (x : spaceObj 𝕜 Z ⟶ Y) :
    universeTransportK μ ν e he Y (assembly μ S Y (Top.stage Z Y x)) =
      assembly ν S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y)
        (Top.stage (subspaceTransport e hs Z) _
          (ofHom (spaceTransportHom e hs Z) ≫ (groupPullback e).map x)) := by
  have h₁ : assembly μ S Y (Top.stage Z Y x) = liftK μ 0 x (cutoff μ 𝕜 Z) :=
    assembly_stage μ S Z x
  have h₂ : assembly ν S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y)
        (Top.stage (subspaceTransport e hs Z) _
          (ofHom (spaceTransportHom e hs Z) ≫ (groupPullback e).map x)) =
      liftK ν 0 (ofHom (spaceTransportHom e hs Z) ≫ (groupPullback e).map x)
        (cutoff ν 𝕜 (subspaceTransport e hs Z)) :=
    assembly_stage ν S (subspaceTransport e hs Z) _
  refine (congrArg (universeTransportK μ ν e he Y) h₁).trans (Eq.trans ?_ h₂.symm)
  refine (transportK_liftK μ ν e he x _).trans ?_
  refine Eq.trans ?_ (DFunLike.congr_fun (liftK_comp ν 0
    (ofHom (spaceTransportHom e hs Z)) ((groupPullback e).map x)) _).symm
  refine congrArg (liftK ν 0 ((groupPullback e).map x)) ?_
  exact (transportK_cutoff μ ν e he hs Z).trans
    (DFunLike.congr_fun (liftK_ofHom ν 0 (spaceTransportHom e hs Z)) _).symm

theorem transport_assembly (Y : Obj.{u} 𝕜 G) (a : Top.space S Y) :
    universeTransportK μ ν e he Y (assembly μ S Y a) =
      assembly ν S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y) (spaceForward e hs Y a) := by
  refine Top.induction (P := fun a => universeTransportK μ ν e he Y (assembly μ S Y a) =
    assembly ν S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y) (spaceForward e hs Y a)) ?_ a
  intro Z x
  exact transport_assembly_stage μ ν e he hs Y Z x

end Cutoffs

private theorem bijective_of_square {α β γ δ : Type*} (f : α → β) (g : γ → δ) (u : α → γ)
    (v : β → δ) (w : γ → α) (hw : ∀ a, w (u a) = a) (hu : Function.Surjective u)
    (hv : Function.Injective v) (hs : ∀ a, v (f a) = g (u a)) (hg : Function.Bijective g) :
    Function.Bijective f := by
  constructor
  · intro a b hab
    have k : u a = u b := hg.1 ((hs a).symm.trans ((congrArg v hab).trans (hs b)))
    exact (hw a).symm.trans ((congrArg w k).trans (hw b))
  · intro z
    obtain ⟨c, hc⟩ := hg.2 (v z)
    obtain ⟨a, ha⟩ := hu c
    exact ⟨a, hv ((hs a).trans ((congrArg g ha).trans hc))⟩

include e he in
theorem separableAssemblyAt_of_continuousMulEquiv (h : SeparableAssemblyAt.{u,0} 𝕜 ν) :
    SeparableAssemblyAt.{u,v} 𝕜 μ := by
  intro S _ _ _ _ _ _ _ hS Y
  let : MulAction H S := MulAction.compHom S e.toMonoidHom
  have hs (h : H) (s : S) : h • s = e h • s := rfl
  have hs' (g : G) (s : S) : g • s = e.symm g • s := by
    change g • s = e (e.symm g) • s
    rw [e.apply_symm_apply]
  have hc₁ : Continuous (fun p : H × S => (e p.1, p.2)) :=
    ((show Continuous e from e.continuous).comp continuous_fst).prodMk continuous_snd
  let : ContinuousSMul H S :=
    ⟨(continuous_smul : Continuous (fun q : G × S => q.1 • q.2)).comp hc₁⟩
  let : ProperSMul H S :=
    ⟨(ProperSMul.isProperMap_smul_pair (G := G) (X := S)).comp
      (e.toHomeomorph.prodCongr (Homeomorph.refl S)).isProperMap⟩
  have hS' : IsEGModel H S := isEGModel_transport e hs hS
  have hb := h S hS' ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y)
  exact bijective_of_square (assembly μ S Y)
    (assembly ν S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y)) (spaceForward e hs Y)
    (universeTransportK μ ν e he Y) (spaceBackward e hs hs' Y) (spaceBackward_forward e hs hs' Y)
    (spaceForward_surjective e hs hs' Y) (universeTransportK_bijective μ ν e he Y).1
    (transport_assembly μ ν e he hs Y) hb

end Bost.Criterion.Haar
