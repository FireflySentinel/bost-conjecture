module

public import Bost.LocallyCompact.WeightedBanachPair
public import Bost.Analytic.BanachApproximateSurjection
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open Bost.Analytic Topology Filter Set
open scoped ENNReal

namespace Bost.Lafforgue

universe u v w

structure BanachField (Z : Type u) [TopologicalSpace Z] where
  Fiber : Z → Type v
  [norm : ∀ z, NormedAddCommGroup (Fiber z)]
  [space : ∀ z, NormedSpace ℂ (Fiber z)]
  [complete : ∀ z, CompleteSpace (Fiber z)]
  Core : Type w
  [coreGroup : AddCommGroup Core]
  [coreModule : Module ℂ Core]
  emb (z : Z) : Core →ₗ[ℂ] Fiber z
  continuous_norm (c : Core) : Continuous fun z => ‖emb z c‖

attribute [instance] BanachField.norm BanachField.space BanachField.complete
  BanachField.coreGroup BanachField.coreModule

namespace BanachField

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] (F : BanachField.{u, v, w} Z)

abbrev Bounded : Type (max u v) := lp F.Fiber ∞

omit [CompactSpace Z] in
theorem norm_apply_le (σ : F.Bounded) (z : Z) : ‖σ z‖ ≤ ‖σ‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero σ z

omit [CompactSpace Z] in
theorem norm_le_of_forall {σ : F.Bounded} {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖σ z‖ ≤ C) : ‖σ‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

omit [CompactSpace Z] in
theorem norm_sub_apply_le (σ τ : F.Bounded) (z : Z) : ‖σ z - τ z‖ ≤ ‖σ - τ‖ := by
  have h := F.norm_apply_le (σ - τ) z
  rwa [lp.coeFn_sub, Pi.sub_apply] at h

def gen (f : C(Z, ℂ)) (c : F.Core) : F.Bounded :=
  ⟨fun z => f z • F.emb z c, by
    refine memℓp_infty ?_
    have hc : Continuous fun z => ‖f z • F.emb z c‖ := by
      simp_rw [norm_smul]
      exact (_root_.continuous_norm.comp f.continuous).mul (F.continuous_norm c)
    exact (isCompact_range hc).bddAbove⟩

@[simp] theorem gen_apply (f : C(Z, ℂ)) (c : F.Core) (z : Z) : F.gen f c z = f z • F.emb z c := rfl

def mulFun (f : C(Z, ℂ)) (σ : F.Bounded) : F.Bounded :=
  ⟨fun z => f z • σ z, memℓp_infty ⟨‖f‖ * ‖σ‖, by
    rintro _ ⟨z, rfl⟩
    change ‖f z • σ z‖ ≤ ‖f‖ * ‖σ‖
    rw [norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm z) (F.norm_apply_le σ z) (norm_nonneg _) (norm_nonneg _)⟩⟩

@[simp] theorem mulFun_apply (f : C(Z, ℂ)) (σ : F.Bounded) (z : Z) : F.mulFun f σ z = f z • σ z := rfl

theorem norm_mulFun_le (f : C(Z, ℂ)) (σ : F.Bounded) : ‖F.mulFun f σ‖ ≤ ‖f‖ * ‖σ‖ :=
  F.norm_le_of_forall (by positivity) fun z => by
    rw [mulFun_apply, norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm z) (F.norm_apply_le σ z) (norm_nonneg _) (norm_nonneg _)

def mulCLM : C(Z, ℂ) →L[ℂ] F.Bounded →L[ℂ] F.Bounded :=
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := F.mulFun f
          map_add' := fun σ τ => lp.ext <| funext fun z => by
            simp only [mulFun_apply, lp.coeFn_add, Pi.add_apply, smul_add]
          map_smul' := fun a σ => lp.ext <| funext fun z => by
            simp only [mulFun_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
            exact smul_comm _ _ _ }
      map_add' := fun f g => LinearMap.ext fun σ => lp.ext <| funext fun z => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mulFun_apply, lp.coeFn_add,
          Pi.add_apply, ContinuousMap.add_apply, add_smul]
      map_smul' := fun a f => LinearMap.ext fun σ => lp.ext <| funext fun z => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, mulFun_apply, lp.coeFn_smul,
          Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul] }
    1 fun f σ => by rw [one_mul]; exact F.norm_mulFun_le f σ

@[simp] theorem mulCLM_apply (f : C(Z, ℂ)) (σ : F.Bounded) : F.mulCLM f σ = F.mulFun f σ := rfl

def sections : Submodule ℂ F.Bounded :=
  (Submodule.span ℂ (Set.range fun p : C(Z, ℂ) × F.Core => F.gen p.1 p.2)).topologicalClosure

theorem isClosed_sections : IsClosed (F.sections : Set F.Bounded) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace F.sections := F.isClosed_sections.completeSpace_coe

theorem gen_mem (f : C(Z, ℂ)) (c : F.Core) : F.gen f c ∈ F.sections :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(f, c), rfl⟩)

theorem sections_le {N : Submodule ℂ F.Bounded} (hN : IsClosed (N : Set F.Bounded))
    (h : ∀ f c, F.gen f c ∈ N) : F.sections ≤ N :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by rintro _ ⟨⟨f, c⟩, rfl⟩; exact h f c)) hN

theorem mulFun_gen (f g : C(Z, ℂ)) (c : F.Core) : F.mulFun f (F.gen g c) = F.gen (f * g) c :=
  lp.ext <| funext fun z => by
    simp only [mulFun_apply, gen_apply, ContinuousMap.mul_apply, mul_smul]

theorem mulFun_mem (f : C(Z, ℂ)) {σ : F.Bounded} (hσ : σ ∈ F.sections) :
    F.mulFun f σ ∈ F.sections := by
  have h : F.sections ≤ F.sections.comap (F.mulCLM f : F.Bounded →ₗ[ℂ] F.Bounded) :=
    F.sections_le (F.isClosed_sections.preimage (F.mulCLM f).continuous) fun g c => by
      change F.mulFun f (F.gen g c) ∈ F.sections
      rw [mulFun_gen]
      exact F.gen_mem _ _
  exact h hσ

def approx : Submodule ℂ F.Bounded where
  carrier := {σ | ∀ z₀ : Z, ∀ ε > 0, ∃ c : F.Core, ∀ᶠ z in 𝓝 z₀, ‖σ z - F.emb z c‖ < ε}
  add_mem' := by
    intro σ τ hσ hτ z₀ ε hε
    obtain ⟨c, hc⟩ := hσ z₀ (ε / 2) (half_pos hε)
    obtain ⟨d, hd⟩ := hτ z₀ (ε / 2) (half_pos hε)
    refine ⟨c + d, (hc.and hd).mono fun z h => ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, map_add]
    calc ‖σ z + τ z - (F.emb z c + F.emb z d)‖
        = ‖(σ z - F.emb z c) + (τ z - F.emb z d)‖ := by congr 1; abel
      _ ≤ ‖σ z - F.emb z c‖ + ‖τ z - F.emb z d‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h.1 h.2
      _ = ε := add_halves ε
  zero_mem' := fun z₀ ε hε => ⟨0, Eventually.of_forall fun z => by
    simp only [lp.coeFn_zero, Pi.zero_apply, map_zero, sub_zero, norm_zero]
    exact hε⟩
  smul_mem' := by
    intro a σ hσ z₀ ε hε
    have hpos : 0 < ‖a‖ + 1 := by positivity
    obtain ⟨c, hc⟩ := hσ z₀ (ε / (‖a‖ + 1)) (div_pos hε hpos)
    refine ⟨a • c, hc.mono fun z h => ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, map_smul, ← smul_sub, norm_smul]
    calc ‖a‖ * ‖σ z - F.emb z c‖ ≤ ‖a‖ * (ε / (‖a‖ + 1)) :=
          mul_le_mul_of_nonneg_left h.le (norm_nonneg a)
      _ < (‖a‖ + 1) * (ε / (‖a‖ + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hpos)
      _ = ε := by field_simp

omit [CompactSpace Z] in
theorem mem_approx {σ : F.Bounded} :
    σ ∈ F.approx ↔ ∀ z₀ : Z, ∀ ε > 0, ∃ c : F.Core, ∀ᶠ z in 𝓝 z₀, ‖σ z - F.emb z c‖ < ε :=
  Iff.rfl

omit [CompactSpace Z] in
theorem isClosed_approx : IsClosed (F.approx : Set F.Bounded) := by
  refine isClosed_of_closure_subset fun σ hσ => F.mem_approx.mpr fun z₀ ε hε => ?_
  obtain ⟨τ, hτ, hdist⟩ := Metric.mem_closure_iff.mp hσ (ε / 2) (half_pos hε)
  obtain ⟨c, hc⟩ := F.mem_approx.mp hτ z₀ (ε / 2) (half_pos hε)
  refine ⟨c, hc.mono fun z h => ?_⟩
  have h1 : ‖σ z - τ z‖ < ε / 2 := by
    have := F.norm_sub_apply_le σ τ z
    rw [dist_eq_norm] at hdist
    linarith
  calc ‖σ z - F.emb z c‖ ≤ ‖σ z - τ z‖ + ‖τ z - F.emb z c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h
    _ = ε := add_halves ε

theorem gen_mem_approx (f : C(Z, ℂ)) (c : F.Core) : F.gen f c ∈ F.approx := by
  refine F.mem_approx.mpr fun z₀ ε hε => ⟨f z₀ • c, ?_⟩
  have hcont : Continuous fun z => ‖f z - f z₀‖ * ‖F.emb z c‖ :=
    ((f.continuous.sub continuous_const).norm).mul (F.continuous_norm c)
  have h0 : ‖f z₀ - f z₀‖ * ‖F.emb z₀ c‖ < ε := by simpa using hε
  refine ((hcont.tendsto z₀).eventually (gt_mem_nhds h0)).mono fun z hz => ?_
  rw [gen_apply, map_smul, ← sub_smul, norm_smul]
  exact hz

theorem sections_le_approx : F.sections ≤ F.approx :=
  F.sections_le F.isClosed_approx F.gen_mem_approx

theorem continuous_norm_of_mem {σ : F.Bounded} (hσ : σ ∈ F.sections) :
    Continuous fun z => ‖σ z‖ := by
  refine continuous_iff_continuousAt.mpr fun z₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c, hc⟩ := F.mem_approx.mp (F.sections_le_approx hσ) z₀ (ε / 3) (by positivity)
  have hn := Metric.tendsto_nhds.mp ((F.continuous_norm c).tendsto z₀) (ε / 3) (by positivity)
  have hz₀ : ‖σ z₀ - F.emb z₀ c‖ < ε / 3 := hc.self_of_nhds
  refine (hc.and hn).mono fun z h => ?_
  rw [Real.dist_eq] at h ⊢
  have a1 := abs_norm_sub_norm_le (σ z) (F.emb z c)
  have a2 := abs_norm_sub_norm_le (σ z₀) (F.emb z₀ c)
  have a3 := h.2
  calc |‖σ z‖ - ‖σ z₀‖|
      ≤ |‖σ z‖ - ‖F.emb z c‖| + |‖F.emb z c‖ - ‖F.emb z₀ c‖| + |‖F.emb z₀ c‖ - ‖σ z₀‖| := by
        have e1 := abs_sub_le (‖σ z‖) (‖F.emb z c‖) (‖σ z₀‖)
        have e2 := abs_sub_le (‖F.emb z c‖) (‖F.emb z₀ c‖) (‖σ z₀‖)
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (‖F.emb z₀ c‖)]
        have := h.1
        linarith
    _ = ε := by ring

end BanachField

end Bost.Lafforgue
