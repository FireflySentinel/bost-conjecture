module

public import Bost.Analytic.DenseHilbertModuleEvaluation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

noncomputable section

namespace Bost.Analytic.HilbertModule

variable {B P : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace ℂ B] [StarModule ℂ B]
    (M N : HilbertModule ℂ B) (u : P → M.V) (v : P → N.V)
    (hu : Dense (Submodule.span ℂ (Set.range u) : Set M.V))
    (hv : Dense (Submodule.span ℂ (Set.range v) : Set N.V))
    (h : ∀ i j, N.inner (v i) (v j)=M.inner (u i) (u j))

local notation "U" => Finsupp.linearCombination ℂ u
local notation "V" => Finsupp.linearCombination ℂ v

omit [StarModule ℂ B] in
include hu in
theorem denseRange_combinationLeft : DenseRange (U) := by
  have he : Set.range (U) = (Submodule.span ℂ (Set.range u) : Set M.V) :=
    congrArg (fun P : Submodule ℂ M.V => (P : Set M.V)) (Finsupp.range_linearCombination ℂ (v := u))
  change Dense (Set.range (U))
  rw [he]
  exact hu

omit [StarModule ℂ B] in
include hv in
theorem denseRange_combinationRight : DenseRange (V) := by
  have he : Set.range (V) = (Submodule.span ℂ (Set.range v) : Set N.V) :=
    congrArg (fun P : Submodule ℂ N.V => (P : Set N.V)) (Finsupp.range_linearCombination ℂ (v := v))
  change Dense (Set.range (V))
  rw [he]
  exact hv

include h in
private theorem combination_inner (a b : P →₀ ℂ) :
    N.inner ((V) a) ((V) b)=M.inner ((U) a) ((U) b) := by
  have h₀ (i : P) : N.inner (v i) ((V) b)=M.inner (u i) ((U) b) := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero,N.inner_zero_right,M.inner_zero_right]
    | add b d hb hd => rw [map_add,map_add,N.inner_add,M.inner_add,hb,hd]
    | single j r =>
      rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,N.inner_smul,M.inner_smul,h i j]
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,N.inner_zero_left,M.inner_zero_left]
  | add a d ha hd => rw [map_add,map_add,N.inner_add_left,M.inner_add_left,ha,hd]
  | single i r =>
    rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,N.inner_smul_left,M.inner_smul_left,h₀]

include h in
theorem norm_combination_eq (a : P →₀ ℂ) :
    ‖(V) a‖=‖(U) a‖ := by
  have hn : ‖(V) a‖^2=‖(U) a‖^2 := by
    rw [← N.inner_norm,← M.inner_norm,combination_inner M N u v h]
  exact le_antisymm (le_of_sq_le_sq hn.le (norm_nonneg _)) (le_of_sq_le_sq hn.ge (norm_nonneg _))

def spanEquivalenceMap : M.V →L[ℂ] N.V := LinearMap.extendOfNorm (V) (U)

include hu h in
theorem spanEquivalenceMap_apply (a : P →₀ ℂ) :
    spanEquivalenceMap M N u v ((U) a)=(V) a :=
  LinearMap.extendOfNorm_eq (denseRange_combinationLeft M u hu)
    ⟨1,fun x => by rw [one_mul,norm_combination_eq M N u v h]⟩ a

include hu hv h in
def equivalenceOfSpanningFamily : M.V ≃ₗᵢ[ℂ] N.V := by
  let F := spanEquivalenceMap M N u v
  let L : M.V →ₗᵢ[ℂ] N.V :=
    { toLinearMap := F.toLinearMap
      norm_map' := isClosed_property (denseRange_combinationLeft M u hu)
        (isClosed_eq F.continuous.norm continuous_norm) fun a => by
          change ‖F ((U) a)‖=‖(U) a‖
          rw [spanEquivalenceMap_apply M N u v hu h,norm_combination_eq M N u v h] }
  have hL : DenseRange L := (denseRange_combinationRight N v hv).mono fun y hy => by
    obtain ⟨a,rfl⟩ := hy
    exact ⟨(U) a,spanEquivalenceMap_apply M N u v hu h a⟩
  refine LinearIsometryEquiv.ofSurjective L (fun y => ?_)
  have hy := hL y
  rw [L.isometry.isClosedEmbedding.isClosed_range.closure_eq] at hy
  exact hy

theorem equivalenceOfSpanningFamily_onCombination (a : P →₀ ℂ) :
    equivalenceOfSpanningFamily M N u v hu hv h ((U) a)=(V) a :=
  spanEquivalenceMap_apply M N u v hu h a

@[simp] theorem equivalenceOfSpanningFamily_apply (p : P) :
    equivalenceOfSpanningFamily M N u v hu hv h (u p)=v p := by
  simpa only [Finsupp.linearCombination_single,one_smul] using
    equivalenceOfSpanningFamily_onCombination M N u v hu hv h (Finsupp.single p (1 : ℂ))

theorem equivalenceOfSpanningFamily_inner (x y : M.V) :
    N.inner (equivalenceOfSpanningFamily M N u v hu hv h x)
      (equivalenceOfSpanningFamily M N u v hu hv h y)=M.inner x y := by
  let e := equivalenceOfSpanningFamily M N u v hu hv h
  have hL : Continuous fun z : M.V × M.V => N.inner (e z.1) (e z.2) :=
    N.continuous_pairing.comp ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))
  exact (denseRange_combinationLeft M u hu).induction_on₂ (isClosed_eq hL M.continuous_pairing)
    (fun a b => by
      change N.inner (e ((U) a)) (e ((U) b))=M.inner ((U) a) ((U) b)
      rw [equivalenceOfSpanningFamily_onCombination,equivalenceOfSpanningFamily_onCombination]
      exact combination_inner M N u v h a b) x y

theorem equivalenceOfSpanningFamily_right (x : M.V) (b : B) :
    equivalenceOfSpanningFamily M N u v hu hv h (M.right b x)=
      N.right b (equivalenceOfSpanningFamily M N u v hu hv h x) :=
  let e := equivalenceOfSpanningFamily M N u v hu hv h
  HilbertModule.rightLinear_of_dense_inner e.toLinearIsometry.toContinuousLinearMap e.surjective.denseRange
    (q := id) (fun _ _ => rfl) (equivalenceOfSpanningFamily_inner M N u v hu hv h) x b

omit [StarModule ℂ B] in
theorem isometryEquiv_conj_mem_compact (e : M.V ≃ₗᵢ[ℂ] N.V)
    (hR : ∀ x b, e (M.right b x)=N.right b (e x))
    (hI : ∀ x y, N.inner (e x) (e y)=M.inner x y) {S : M.V →L[ℂ] M.V}
    (hS : S ∈ M.compactOperators) :
    e.toLinearIsometry.toContinuousLinearMap.comp
      (S.comp e.symm.toLinearIsometry.toContinuousLinearMap) ∈ N.compactOperators := by
  let g := e.toLinearIsometry.toContinuousLinearMap
  let j := e.symm.toLinearIsometry.toContinuousLinearMap
  let L := ((ContinuousLinearMap.compL ℂ N.V M.V N.V) g).comp
    ((ContinuousLinearMap.compL ℂ N.V M.V M.V).flip j)
  refine M.mapsTo_compact N L (fun x y => ?_) hS
  have he : L (M.rankOne x y)=N.rankOne (e x) (e y) := by
    apply ContinuousLinearMap.ext
    intro z
    change e (M.right (M.inner y (e.symm z)) x)=N.right (N.inner (e y) z) (e x)
    rw [hR,← hI y (e.symm z),e.apply_symm_apply]
  rw [he]
  exact N.rankOne_mem_compact _ _

end Bost.Analytic.HilbertModule
