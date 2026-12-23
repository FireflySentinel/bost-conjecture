module

public import Bost.Analytic.C0OpenClosed
public import Bost.Analytic.SplitCoefficientK

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open Set Filter Topology WithLp Bost.Analytic

namespace Bost.LocallyCompact.CellBoundary

variable {𝕜 : Type} {A X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T2Space X]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {U : Set X} (hU : IsOpen U)

def evaluateInterior (x : X) : C₀(U,A) →ₙₐ[𝕜] A where
  toFun f := extendZeroC0 hU f x
  map_zero' := by by_cases hx : x ∈ U <;> simp [hx]
  map_add' _ _ := by by_cases hx : x ∈ U <;> simp [hx]
  map_mul' _ _ := by by_cases hx : x ∈ U <;> simp [hx]
  map_smul' _ _ := by by_cases hx : x ∈ U <;> simp [hx]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem norm_evaluateInterior_le (x : X) (f : C₀(U,A)) : ‖evaluateInterior (𝕜 := 𝕜) hU x f‖ ≤ ‖f‖ := by
  change ‖extendZeroC0 hU f x‖ ≤ ‖f‖
  by_cases hx : x ∈ U
  · rw [extendZeroC0_apply_of_mem _ _ _ hx]
    exact f.toBCF.norm_coe_le_norm _
  · rw [extendZeroC0_apply_of_notMem _ _ _ hx,norm_zero]
    exact norm_nonneg _

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_evaluateInterior : Continuous (fun q : X × C₀(U,A) => evaluateInterior (𝕜 := 𝕜) hU q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ q : X × C₀(U,A) in 𝓝 p, dist q.2 p.2 < ε / 2 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt _ (half_pos hε)
  have h₂ : ∀ᶠ q : X × C₀(U,A) in 𝓝 p,
      dist (evaluateInterior (𝕜 := 𝕜) hU q.1 p.2) (evaluateInterior (𝕜 := 𝕜) hU p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.mp (((extendZeroC0 hU p.2).continuous).comp continuous_fst).continuousAt _ (half_pos hε)
  filter_upwards [h₁,h₂] with q hq₁ hq₂
  apply (dist_triangle _ (evaluateInterior (𝕜 := 𝕜) hU q.1 p.2) _).trans_lt
  have h : dist (evaluateInterior (𝕜 := 𝕜) hU q.1 q.2) (evaluateInterior (𝕜 := 𝕜) hU q.1 p.2) ≤
      dist q.2 p.2 := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact norm_evaluateInterior_le hU q.1 (q.2-p.2)
  linarith

def evaluateUnitizedInterior (x : X) : BanachUnitization 𝕜 (C₀(U,A)) →ₐ[𝕜] BanachUnitization 𝕜 A :=
  unitizedComparison (evaluateInterior hU x)

theorem continuous_evaluateUnitizedInterior :
    Continuous (fun q : X × BanachUnitization 𝕜 (C₀(U,A)) => evaluateUnitizedInterior hU q.1 q.2) := by
  let f : X → C₀(U,A) →ₙₐ[𝕜] A := evaluateInterior hU
  have hf : Continuous (fun q : X × C₀(U,A) => f q.1 q.2) := continuous_evaluateInterior hU
  have hg := continuous_unitizedComparison_family (𝕜 := 𝕜) f hf
  exact hg

theorem evaluateUnitizedInterior_of_notMem (x : X) (hx : x ∉ U)
    (f : BanachUnitization 𝕜 (C₀(U,A))) :
    evaluateUnitizedInterior hU x f = toLp 1 (⟨(ofLp f).fst,0⟩ : Unitization 𝕜 A) := by
  apply ofLp_injective 1
  change ofLp (unitizedComparison (evaluateInterior hU x) f) = _
  rw [unitizedComparison_apply]
  exact Unitization.ext rfl (extendZeroC0_apply_of_notMem hU (ofLp f).snd x hx)

theorem evaluateUnitizedInterior_injective [Nonempty X] :
    Function.Injective (fun f : BanachUnitization 𝕜 (C₀(U,A)) => fun x => evaluateUnitizedInterior hU x f) := by
  intro f g h
  apply ofLp_injective 1
  have hf (x : X) :
      (⟨(ofLp f).fst,evaluateInterior (𝕜 := 𝕜) hU x (ofLp f).snd⟩ : Unitization 𝕜 A) =
      ⟨(ofLp g).fst,evaluateInterior (𝕜 := 𝕜) hU x (ofLp g).snd⟩ := by
    have he := congrArg (fun z : BanachUnitization 𝕜 A => ofLp z) (congrFun h x)
    change ofLp (unitizedComparison (evaluateInterior hU x) f) =
      ofLp (unitizedComparison (evaluateInterior hU x) g) at he
    simpa only [unitizedComparison_apply] using he
  refine Unitization.ext (congrArg (fun z : Unitization 𝕜 A => z.fst) (hf (Classical.arbitrary X))) ?_
  ext x
  have he := congrArg (fun z : Unitization 𝕜 A => z.snd) (hf x.val)
  exact (extendZeroC0_apply_of_mem hU _ _ x.property).symm.trans
    (he.trans (extendZeroC0_apply_of_mem hU _ _ x.property))

section Compact

variable [CompactSpace X]

def restrictInterior (f : C(X,A)) (hf : ∀ x ∉ U, f x = 0) : C₀(U,A) :=
  restrictSupportedC0 ⟨f,by simp [cocompact_eq_bot]⟩ hf

omit [T2Space X] in
theorem continuous_restrictInterior :
    Continuous (fun f : {f : C(X,A) // ∀ x ∉ U, f x = 0} => restrictInterior f.val f.property) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul]
  change dist (restrictInterior f.val f.property) (restrictInterior g.val g.property) ≤ dist f.val g.val
  rw [dist_eq_norm,dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (f.val-g.val))).mpr
  intro x
  change ‖f.val x.val - g.val x.val‖ ≤ ‖f.val-g.val‖
  exact (f.val-g.val).norm_coe_le_norm x.val

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem evaluateInterior_restrictInterior (f : C(X,A)) (hf : ∀ x ∉ U, f x = 0) (x : X) :
    evaluateInterior (𝕜 := 𝕜) hU x (restrictInterior f hf) = f x :=
  congrArg (fun z : C₀(X,A) => z x) (extendZeroC0_restrictSupportedC0 hU ⟨f,by simp [cocompact_eq_bot]⟩ hf)

def unitizedSection (r : 𝕜) (f : C(X,A)) (hf : ∀ x ∉ U, f x = 0) : BanachUnitization 𝕜 (C₀(U,A)) :=
  toLp 1 (⟨r,restrictInterior f hf⟩ : Unitization 𝕜 (C₀(U,A)))

omit [T2Space X] in
theorem continuous_unitizedSection :
    Continuous (fun z : 𝕜 × {f : C(X,A) // ∀ x ∉ U, f x = 0} => unitizedSection z.1 z.2.val z.2.property) := by
  apply (unitCoords (𝕜 := 𝕜) (C₀(U,A))).isEmbedding.continuous_iff.mpr
  change Continuous (fun z : 𝕜 × {f : C(X,A) // ∀ x ∉ U, f x = 0} =>
    (z.1,restrictInterior z.2.val z.2.property))
  exact continuous_fst.prodMk (continuous_restrictInterior.comp continuous_snd)

theorem evaluateUnitizedInterior_unitizedSection (r : 𝕜) (f : C(X,A)) (hf : ∀ x ∉ U, f x = 0) (x : X) :
    evaluateUnitizedInterior hU x (unitizedSection r f hf) = toLp 1 (⟨r,f x⟩ : Unitization 𝕜 A) := by
  apply ofLp_injective 1
  change ofLp (unitizedComparison (evaluateInterior hU x) (unitizedSection r f hf)) = _
  rw [unitizedComparison_apply]
  exact Unitization.ext rfl (evaluateInterior_restrictInterior hU f hf x)

end Compact

end Bost.LocallyCompact.CellBoundary
