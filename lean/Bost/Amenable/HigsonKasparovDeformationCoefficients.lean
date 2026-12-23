module

public import Bost.Analytic.C0CoefficientTensor
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Filter Topology Set Metric Bost.Analytic OAI.WeakPureInfiniteness
open scoped ZeroAtInfty BoundedContinuousFunction TensorProduct

namespace Bost.Amenable.HigsonKasparov.Deformation

section Coefficients

variable {X A B : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

def mapDeformationC0 (f : A →⋆ₙₐ[ℂ] B) : C₀(X,A) →⋆ₙₐ[ℂ] C₀(X,B) where
  toFun s := ⟨⟨fun x => f (s x),(nonUnitalStarHom_continuous f).comp s.continuous⟩,by
    have h := (nonUnitalStarHom_continuous f).tendsto 0
    rw [map_zero] at h
    exact h.comp s.zero_at_infty'⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero f
  map_add' s t := ZeroAtInftyContinuousMap.ext fun x => map_add f (s x) (t x)
  map_mul' s t := ZeroAtInftyContinuousMap.ext fun x => map_mul f (s x) (t x)
  map_smul' c s := ZeroAtInftyContinuousMap.ext fun x => map_smul f c (s x)
  map_star' s := ZeroAtInftyContinuousMap.ext fun x => map_star f (s x)

theorem mapDeformationC0_apply (f : A →⋆ₙₐ[ℂ] B) (s : C₀(X,A)) (x : X) :
    mapDeformationC0 f s x=f (s x) := rfl

theorem mapDeformationC0_surjective [T2Space X] [LocallyCompactSpace X]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Surjective f) :
    Function.Surjective (mapDeformationC0 (X:=X) f) := by
  let F := mapDeformationC0 (X:=X) f
  have hr : c0CoefficientTensor.range ≤ (LinearMap.ofClass F).range := by
    rintro u ⟨a,rfl⟩
    induction a using TensorProduct.inductionOn with
    | tmul s b =>
        obtain ⟨a,ha⟩ := hf b
        refine ⟨scalarCoefficientSection s a,?_⟩
        rw [c0CoefficientTensor_tmul]
        exact ZeroAtInftyContinuousMap.ext fun x => by
          change f (s x • a)=s x • b
          rw [map_smul,ha]
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  intro b
  exact (nonUnitalStarHom_isClosed_range F).closure_subset
    ((denseRange_c0CoefficientTensor.mono (show Set.range c0CoefficientTensor ⊆ Set.range F from hr)) b)

private theorem norm_map_point_le (f : A →⋆ₙₐ[ℂ] B) (a b : A) :
    ‖f a‖ ≤ ‖f b‖+dist a b := by
  have h : ‖f a-f b‖ ≤ ‖a-b‖ := by
    rw [← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le f (a-b)
  rw [dist_eq_norm]
  exact (norm_le_norm_add_norm_sub' _ _).trans (by linarith)

theorem tendsto_norm_mapDeformationC0 {T C : Type*} [NonUnitalCStarAlgebra C]
    {l : Filter T} (f : T → A →⋆ₙₐ[ℂ] B) (q : A →⋆ₙₐ[ℂ] C)
    (h : ∀ a, Tendsto (fun t => ‖f t a‖) l (𝓝 ‖q a‖)) (s : C₀(X,A)) :
    Tendsto (fun t => ‖mapDeformationC0 (f t) s‖) l (𝓝 ‖mapDeformationC0 q s‖) := by
  let z := ‖mapDeformationC0 q s‖
  apply tendsto_order.2
  constructor
  · intro c hc
    by_cases hnonneg : 0 ≤ c
    · have hy : ∃ x, c < ‖q (s x)‖ := by
        by_contra! hy
        exact hc.not_ge ((BoundedContinuousFunction.norm_le hnonneg).mpr hy)
      obtain ⟨x,hx⟩ := hy
      filter_upwards [(h (s x)).eventually (lt_mem_nhds hx)] with t ht
      exact ht.trans_le ((mapDeformationC0 (f t) s).toBCF.norm_coe_le_norm x)
    · exact Eventually.of_forall fun _ => (lt_of_not_ge hnonneg).trans_le (norm_nonneg _)
  · intro c hc
    let ε := (c-z)/3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have huz : z+2*ε<c := by dsimp only [ε]; linarith
    have hn : ∀ᶠ x in cocompact X, ‖s x‖ < ε :=
      s.zero_at_infty'.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))
    obtain ⟨K,hK,hKε⟩ := mem_cocompact.mp hn
    obtain ⟨V,hV,hfin,hcover⟩ := (hK.image s.continuous).finite_cover_balls hε
    have he (a : V) : ‖q a.val‖ < z+ε := by
      obtain ⟨x,_,hx⟩ := hV a.property
      rw [← hx]
      exact lt_of_le_of_lt ((mapDeformationC0 q s).toBCF.norm_coe_le_norm x)
        (show ‖mapDeformationC0 q s‖<z+ε by dsimp only [z]; linarith)
    have hnear : ∀ᶠ t in l, ∀ a : V, ‖f t a.val‖ < z+ε := by
      let : Finite V := hfin.to_subtype
      exact eventually_all.2 fun a => (h a.val).eventually (gt_mem_nhds (he a))
    filter_upwards [hnear] with t ht
    refine ((BoundedContinuousFunction.norm_le (by dsimp only [z]; positivity)).mpr
      (fun x => ?_)).trans_lt huz
    change ‖f t (s x)‖ ≤ z+2*ε
    by_cases hx : x ∈ K
    · obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hcover ⟨x,hx,rfl⟩)
      have hdist : dist (s x) a < ε := hx
      exact (norm_map_point_le (f t) (s x) a).trans (by
        linarith [ht ⟨a,ha⟩])
    · exact (NonUnitalStarAlgHom.norm_apply_le (f t) (s x)).trans
        (le_trans (hKε hx).le (by dsimp only [z]; linarith [norm_nonneg (mapDeformationC0 q s)]))

end Coefficients


end Bost.Amenable.HigsonKasparov.Deformation
