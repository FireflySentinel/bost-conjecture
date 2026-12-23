module

public import Bost.LocallyCompact.IntegratedRepresentation
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Topology

namespace Bost.Analytic.CovariantRepresentation

open LocallyCompact

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {α : IsometricAction 𝕜 G A} (P : CovariantRepresentation α V)
    (μ : Measure G) [IsMulLeftInvariant μ]

local notation "W" => Lp V 1 μ

def haarShift (g : G) : W →ₗᵢ[𝕜] W :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (fun h => g⁻¹ * h) (measurePreserving_mul_left μ g⁻¹)

omit [SecondCountableTopology G] [R1Space G] in
private theorem haarShift_ae (g : G) (x : W) :
    (haarShift (𝕜 := 𝕜) μ g x : G → V) =ᵐ[μ] fun h => x (g⁻¹ * h) := Lp.coeFn_compMeasurePreserving _ _

def haarDescentGroup (g : G) : W →L[𝕜] W :=
  (P.group g).compLpL 1 μ * (haarShift (𝕜 := 𝕜) μ g).toContinuousLinearMap

omit [SecondCountableTopology G] [R1Space G] in
theorem haarDescentGroup_ae (g : G) (x : W) :
    (P.haarDescentGroup μ g x : G → V) =ᵐ[μ] fun h => P.group g (x (g⁻¹ * h)) :=
  ((P.group g).coeFn_compLp' (haarShift (𝕜 := 𝕜) μ g x)).trans
    ((haarShift_ae (𝕜 := 𝕜) μ g x).mono fun _ h => congrArg (P.group g) h)

omit [SecondCountableTopology G] [R1Space G] in
theorem norm_haarDescentGroup_le (g : G) : ‖P.haarDescentGroup μ g‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((P.group g).norm_compLpL_le.trans (P.group_bound g))).trans
      (haarShift (V := V) (𝕜 := 𝕜) μ g).norm_toContinuousLinearMap_le)

def descentPointwise : (V →L[𝕜] V) →ₐ[𝕜] (W →L[𝕜] W) where
  toFun T := T.compLpL 1 μ
  map_add' := add_compLpL
  map_zero' := by
    ext x : 1
    apply Lp.ext
    filter_upwards [(0 : V →L[𝕜] V).coeFn_compLpL x, Lp.coeFn_zero V 1 μ] with h hx hz
    exact hx.trans (by
      change (0 : V →L[𝕜] V) (x h) = (0 : W) h
      rw [hz]
      rfl)
  map_mul' S T := by
    ext x : 1
    apply Lp.ext
    filter_upwards [(S * T).coeFn_compLpL x, S.coeFn_compLpL (T.compLpL 1 μ x), T.coeFn_compLpL x] with h hst hs ht
    change ((S * T).compLpL 1 μ x) h = (S.compLpL 1 μ (T.compLpL 1 μ x)) h
    rw [hst, hs, ht]
    rfl
  map_one' := by
    ext x : 1
    apply Lp.ext
    exact (1 : V →L[𝕜] V).coeFn_compLpL x
  commutes' c := by
    change (c • (1 : V →L[𝕜] V)).compLpL 1 μ = c • (1 : W →L[𝕜] W)
    rw [smul_compLpL]
    congr 1
    ext x : 1
    apply Lp.ext
    exact (1 : V →L[𝕜] V).coeFn_compLpL x

def haarDescentCovariant : CovariantRepresentation α W where
  representation := (descentPointwise (𝕜 := 𝕜) (V := V) μ).toNonUnitalAlgHom.comp P.representation
  group :=
    { toFun := P.haarDescentGroup μ
      map_one' := by
        ext x : 1
        apply Lp.ext
        filter_upwards [P.haarDescentGroup_ae μ 1 x] with h hh
        simpa only [map_one, inv_one, one_mul, _root_.one_apply_eq_self] using hh
      map_mul' g k := by
        ext x : 1
        apply Lp.ext
        filter_upwards [P.haarDescentGroup_ae μ (g * k) x, P.haarDescentGroup_ae μ g (P.haarDescentGroup μ k x),
          (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (P.haarDescentGroup_ae μ k x)] with h h₁ h₂ h₃
        change P.haarDescentGroup μ (g * k) x h = P.haarDescentGroup μ g (P.haarDescentGroup μ k x) h
        rw [h₁, h₂, h₃, map_mul, mul_inv_rev, mul_assoc]
        rfl }
  representation_bound a := (P.representation a).norm_compLpL_le.trans (P.representation_bound a)
  group_bound := P.norm_haarDescentGroup_le μ
  covariant g a := by
    ext x : 1
    apply Lp.ext
    filter_upwards [P.haarDescentGroup_ae μ g ((P.representation a).compLpL 1 μ x),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae ((P.representation a).coeFn_compLpL x),
      (P.representation (α g a)).coeFn_compLpL (P.haarDescentGroup μ g x),
      P.haarDescentGroup_ae μ g x] with h h₁ h₂ h₃ h₄
    change P.haarDescentGroup μ g ((P.representation a).compLpL 1 μ x) h =
      (P.representation (α g a)).compLpL 1 μ (P.haarDescentGroup μ g x) h
    rw [h₁, h₂, h₃, h₄]
    exact DFunLike.congr_fun (P.covariant g a) (x (g⁻¹ * h))

section Continuity

variable [P.StronglyContinuous] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [R1Space G] [BorelSpace G] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] in
private theorem continuous_compLp_group (x : W) : Continuous fun g : G => (P.group g).compLp x := by
  apply continuous_iff_continuousAt.mpr
  intro g₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let F (g h : G) : ℝ := ‖P.group g (x h) - P.group g₀ (x h)‖
  have hnorm (g : G) : ‖(P.group g).compLp x - (P.group g₀).compLp x‖ = ∫ h, F g h ∂μ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((P.group g).compLp x) ((P.group g₀).compLp x),
      (P.group g).coeFn_compLp x, (P.group g₀).coeFn_compLp x] with h h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
  simp_rw [hnorm]
  have hx := L1.integrable_coeFn x
  have hnorm_group (g : G) (z : V) : ‖P.group g z‖ = ‖z‖ := by
    simpa only [map_zero, dist_zero_right] using (P.group_isometry g).dist_eq z 0
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 g₀)
    (F := F) (f := fun _ => (0 : ℝ)) (fun h => ‖x h‖ + ‖x h‖)
    (Eventually.of_forall fun g => ((P.group g).integrable_comp hx).1.sub ((P.group g₀).integrable_comp hx).1 |>.norm)
    (Eventually.of_forall fun g => ae_of_all _ fun h => by
      simp only [F, norm_norm]
      exact (norm_sub_le _ _).trans_eq (by rw [hnorm_group, hnorm_group]))
    (hx.norm.add hx.norm)
    (ae_of_all _ fun h => by
      have hc : Tendsto (fun _ : G => P.group g₀ (x h)) (𝓝 g₀) (𝓝 (P.group g₀ (x h))) := tendsto_const_nhds
      simpa only [F, sub_self, norm_zero] using
        (((StronglyContinuous.continuous_orbit (P := P) (x h)).tendsto g₀).sub hc).norm)
  rwa [integral_zero] at h

omit [SecondCountableTopology G] in
private theorem continuous_haarShift (x : W) : Continuous fun g : G => haarShift (𝕜 := 𝕜) μ g x := by
  let F : C(G, C(G, G)) := (⟨fun z : G × G => z.1⁻¹ * z.2, continuous_fst.inv.mul continuous_snd⟩ : C(G × G, G)).curry
  exact continuous_const.compMeasurePreservingLp F.continuous
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num : (1 : ENNReal) ≠ ⊤)

theorem continuous_haarDescentGroup (x : W) : Continuous fun g => P.haarDescentGroup μ g x := by
  have hi (g : G) : Isometry ((P.group g).compLpL 1 μ) := by
    apply AddMonoidHomClass.isometry_of_norm _
    intro v
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm v]
    apply integral_congr_ae
    filter_upwards [(P.group g).coeFn_compLpL v] with h hh
    rw [hh]
    simpa only [map_zero, dist_zero_right] using (P.group_isometry g).dist_eq (v h) 0
  have hc := continuous_uncurry_isometric (fun (g : G) (v : W) => (P.group g).compLpL 1 μ v) hi
    (P.continuous_compLp_group μ)
  exact hc.comp (continuous_id.prodMk (continuous_haarShift (𝕜 := 𝕜) μ x))

instance : (P.haarDescentCovariant μ).StronglyContinuous := ⟨P.continuous_haarDescentGroup μ⟩

variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [SFinite μ] [α.StronglyContinuous]

def haarDescentIntegrated : HaarCrossedProduct α μ →ₙₐ[𝕜] (W →L[𝕜] W) :=
  (P.haarDescentCovariant μ).integratedHaarAlgHom μ

omit [IsScalarTower ℝ 𝕜 A] in
theorem norm_haarDescentIntegrated_le (a : HaarCrossedProduct α μ) : ‖P.haarDescentIntegrated μ a‖ ≤ ‖a‖ :=
  (P.haarDescentCovariant μ).integratedHaarAlgHom_norm_le μ a

end Continuity
end Bost.Analytic.CovariantRepresentation
