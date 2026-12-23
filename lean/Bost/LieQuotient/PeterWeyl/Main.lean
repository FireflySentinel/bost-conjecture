module

public import Bost.LieQuotient.PeterWeyl.NSS
public import Bost.LieQuotient.PeterWeyl.Convolution
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace Bost.LieQuotient

namespace PeterWeyl

theorem exists_eigenvector_not_fixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    (hTs : (T : E →ₗ[ℝ] E).IsSymmetric) (S : E →L[ℝ] E) {w : E} (hw : S (T w) ≠ T w) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ v ∈ Module.End.eigenspace (T : E →ₗ[ℝ] E) c, S v ≠ v := by
  by_contra! H
  set D := ⨆ c, Module.End.eigenspace (T : E →ₗ[ℝ] E) c
  have hD : D.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTs,
      Submodule.bot_orthogonal_eq_top]
  have hle : D ≤ LinearMap.ker ((S.comp T - T : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    refine iSup_le fun c v hv => ?_
    have hTv : T v = c • v := Module.End.mem_eigenspace_iff.1 hv
    rw [LinearMap.mem_ker]
    change S (T v) - T v = 0
    by_cases hc : c = 0
    · rw [hTv, hc, zero_smul, map_zero, sub_zero]
    · rw [hTv, H c hc (c • v) (Submodule.smul_mem _ c hv), sub_self]
  have hcl := Submodule.topologicalClosure_minimal D hle
    (ContinuousLinearMap.isClosed_ker (S.comp T - T))
  rw [hD, top_le_iff] at hcl
  have hwk : w ∈ LinearMap.ker ((S.comp T - T : E →L[ℝ] E) : E →ₗ[ℝ] E) := hcl ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hwk
  exact hw (sub_eq_zero.1 hwk)

universe v

variable {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K]
  [BorelSpace K]

noncomputable def actCLM (μ : Measure K) [μ.IsMulLeftInvariant] (c : Kᵈᵐᵃ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ where
  toFun := (c • ·)
  map_add' := smul_add c
  map_smul' := fun r u => smul_comm c r u
  cont := continuous_const_smul c

theorem mul_smul_Lp (μ : Measure K) [μ.IsMulLeftInvariant] (a b : Kᵈᵐᵃ) (v : Lp ℝ 2 μ) :
    (a * b) • v = a • b • v :=
  @mul_smul Kᵈᵐᵃ (Lp ℝ 2 μ) Monoid.toSemigroup MulAction.toSemigroupAction a b v

theorem exists_monoidHom [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (μ : Measure K) [μ.IsHaarMeasure] [μ.Regular] (U : Set K) (hU : U ∈ 𝓝 (1 : K)) :
    ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (φ : K →* (F →L[ℝ] F)),
      Continuous φ ∧ (φ.ker : Set K) ⊆ U := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨V, hVo, hV1, hVU⟩ := exists_open_nhds_one_mul_subset hU
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl
    (isClosed_singleton (x := (1 : K))) (Set.disjoint_singleton_right.2 fun h => h hV1)
  let ψ : C(K, ℝ) := ⟨fun z => f z * f z⁻¹, by fun_prop⟩
  have hψs : ∀ z, ψ z⁻¹ = ψ z := fun z => by simp [ψ, mul_comm]
  have hψ1 : ψ 1 ≠ 0 := by simp [ψ, hf1 (Set.mem_singleton 1)]
  have hψV : ∀ z, ψ z ≠ 0 → z ∈ V := by
    intro z hz
    by_contra hzV
    exact hz (by simp [ψ, hf0 hzV])
  set T := convOp μ ψ
  have hTc : IsCompactOperator T := isCompactOperator_convOp μ ψ
  have hTs := convOp_isSymmetric μ ψ hψs
  let ES : ℝ → Submodule ℝ (Lp ℝ 2 μ) := fun c =>
    Module.End.eigenspace (T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) c
  have hinv : ∀ (c : ℝ) (h : K) v, v ∈ ES c → DomMulAct.mk h • v ∈ ES c := by
    intro c h v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change T (DomMulAct.mk h • v) = c • DomMulAct.mk h • v
    rw [convOp_smul, show T v = c • v from hv, smul_comm]
  let ι := {p : ℝ × Lp ℝ 2 μ // p.1 ≠ 0 ∧ p.2 ∈ ES p.1}
  have hsep : ∀ h ∈ (V * V)ᶜ, ∃ p : ι, DomMulAct.mk h • p.1.2 ≠ p.1.2 := by
    intro h hh
    have hne := smul_convOp_ne μ ψ hψs hψ1 (h := h) fun y hy1 hy2 =>
      hh (by simpa using Set.mul_mem_mul (hψV y hy1) (hψV _ hy2))
    obtain ⟨c, hc, v, hv, hmv⟩ :=
      exists_eigenvector_not_fixed hTc hTs (actCLM μ (DomMulAct.mk h)) hne
    exact ⟨⟨(c, v), hc, hv⟩, hmv⟩
  have hC : IsCompact ((V * V)ᶜ : Set K) := (hVo.mul_left.isClosed_compl).isCompact
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun p : ι => {h : K | DomMulAct.mk h • p.1.2 ≠ p.1.2})
    (fun p => isOpen_ne_fun (DomMulAct.continuous_mk.smul continuous_const) continuous_const)
    (fun h hh => by
      obtain ⟨p, hp⟩ := hsep h hh
      exact Set.mem_iUnion.2 ⟨p, hp⟩)
  have : ∀ p : ι, FiniteDimensional ℝ (ES p.1.1) := fun p =>
    ContinuousLinearMap.finite_dimensional_eigenspace hTc _ p.2.1
  let E : Submodule ℝ (Lp ℝ 2 μ) := t.sup fun p => ES p.1.1
  have hEinv : ∀ (h : K) v, v ∈ E → DomMulAct.mk h • v ∈ E := by
    intro h v hv
    have hle : E ≤ E.comap (actCLM μ (DomMulAct.mk h) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) := by
      refine Finset.sup_le fun p hp w hw => ?_
      exact Finset.le_sup (f := fun p : ι => ES p.1.1) hp (hinv _ h w hw)
    exact hle hv
  let ρ : K → (E →L[ℝ] E) := fun h =>
    ((actCLM μ (DomMulAct.mk h⁻¹)).comp E.subtypeL).codRestrict E fun v => hEinv h⁻¹ v v.2
  let φ : K →* (E →L[ℝ] E) :=
    { toFun := ρ
      map_one' := by
        ext v
        simp [ρ, actCLM]
      map_mul' := fun a b => by
        ext v
        simp [ρ, actCLM, mul_inv_rev, DomMulAct.mk_mul, mul_smul_Lp] }
  refine ⟨E, inferInstance, inferInstance, φ, ?_, ?_⟩
  · refine continuous_clm_apply.2 fun v => ?_
    refine continuous_induced_rng.2 ?_
    exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const
  · intro h hh
    by_contra hU'
    have hhC : h ∈ (V * V)ᶜ := fun hVV => hU' (hVU hVV)
    obtain ⟨p, hp, hmove⟩ := Set.mem_iUnion₂.1 (ht hhC)
    have hvE : p.1.2 ∈ E := Finset.le_sup (f := fun p : ι => ES p.1.1) hp p.2.2
    have hfix : DomMulAct.mk h⁻¹ • p.1.2 = p.1.2 := by
      have := congrArg (fun F : E →L[ℝ] E => ((F ⟨p.1.2, hvE⟩ : E) : Lp ℝ 2 μ))
        (MonoidHom.mem_ker.1 hh)
      simpa [φ, ρ, actCLM] using this
    apply hmove
    conv_lhs => rw [← hfix, ← mul_smul_Lp, ← DomMulAct.mk_mul, inv_mul_cancel, DomMulAct.mk_one,
      one_smul]

end PeterWeyl

universe u

theorem compact_exists_normal_noSmallSubgroups (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (U : Set K) (hU : U ∈ 𝓝 (1 : K)) :
    ∃ N : Subgroup K, ∃ _ : N.Normal, IsClosed (N : Set K) ∧ (N : Set K) ⊆ U ∧
      NoSmallSubgroups (K ⧸ N) := by
  borelize K
  have h0 := PeterWeyl.exists_monoidHom
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) U hU
  obtain ⟨F, _, _, φ, hφc, hφU⟩ := h0
  have h1 : IsClosed (φ.ker : Set K) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hφc
  exact ⟨φ.ker, inferInstance, h1, hφU, PeterWeyl.noSmallSubgroups_quotient_ker φ hφc⟩

end Bost.LieQuotient
