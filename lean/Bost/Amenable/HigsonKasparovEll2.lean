module

public import Bost.Amenable.HigsonKasparovStinespring
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

noncomputable section
open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.Lifting

open Bost.Analytic Bost.KK.External

universe u w

variable {D : Type u} [NonUnitalCStarAlgebra D] (M : HilbertModule.{0, u, w} ℂ D)

local instance ellOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance ellStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _

def ellPair (x : ℕ →₀ M.V) : (ℕ →₀ M.V) →ₗ[ℂ] D :=
  Finsupp.lsum ℂ fun n => M.innerLinear (x n)

theorem ellPair_sum (x y : ℕ →₀ M.V) (s : Finset ℕ) (h : y.support ⊆ s) :
    ellPair M x y = ∑ n ∈ s, M.inner (x n) (y n) :=
  Finsupp.sum_of_support_subset y h _ fun n _ => map_zero (M.innerLinear (x n))

theorem ellPair_star (x y : ℕ →₀ M.V) : star (ellPair M x y) = ellPair M y x := by
  rw [ellPair_sum M x y (x.support ∪ y.support) Finset.subset_union_right,
    ellPair_sum M y x (x.support ∪ y.support) Finset.subset_union_left, star_sum]
  exact Finset.sum_congr rfl fun n _ => M.inner_star _ _

theorem inner_self_nonnegative (z : M.V) : 0 ≤ M.inner z z :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr (M.inner_positive z)

def ellRight : D →ₗ[ℂ] (ℕ →₀ M.V) →ₗ[ℂ] (ℕ →₀ M.V) where
  toFun b := Finsupp.mapRange.linearMap (M.right b).toLinearMap
  map_add' a b := by
    refine LinearMap.ext fun x => Finsupp.ext fun n => ?_
    change M.right (a + b) (x n) = M.right a (x n) + M.right b (x n)
    rw [map_add]
    rfl
  map_smul' r b := by
    refine LinearMap.ext fun x => Finsupp.ext fun n => ?_
    change M.right (r • b) (x n) = r • M.right b (x n)
    rw [map_smul]
    rfl

def ellData : PreHilbert.{w} D where
  X := ℕ →₀ M.V
  pair := ellPair M
  pair_star := ellPair_star M
  pair_nonneg x := by
    rw [ellPair_sum M x x x.support (subset_refl _)]
    exact Finset.sum_nonneg fun n _ => inner_self_nonnegative M (x n)
  right := ellRight M
  pair_right x y b := by
    have h : (ellRight M b y).support ⊆ y.support :=
      Finsupp.support_mapRange (hf := map_zero (M.right b))
    rw [ellPair_sum M x _ y.support h, ellPair_sum M x y y.support (subset_refl _),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => M.inner_right _ _ _

abbrev ell : HilbertModule.{0, u, w} ℂ D := (ellData M).toModule

def ellEmbed : (ℕ →₀ M.V) →ₗ[ℂ] (ell M).V := (ellData M).embed

theorem ellEmbed_inner (x y : ℕ →₀ M.V) :
    (ell M).inner (ellEmbed M x) (ellEmbed M y) = ellPair M x y :=
  (ellData M).inner_embed x y

theorem ellEmbed_norm_sq (x : ℕ →₀ M.V) : ‖ellEmbed M x‖ ^ 2 = ‖ellPair M x x‖ :=
  (ellData M).norm_embed_sq x

theorem ell_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {S T : (ell M).V →L[ℂ] W} (h : ∀ x, S (ellEmbed M x) = T (ellEmbed M x)) : S = T :=
  ContinuousLinearMap.ext fun m => congrFun ((ellData M).clm_ext S.continuous T.continuous h) m

theorem ellEmbed_single_inner (n : ℕ) (z : M.V) (y : ℕ →₀ M.V) :
    (ell M).inner (ellEmbed M (Finsupp.single n z)) (ellEmbed M y) = M.inner z (y n) := by
  rw [ellEmbed_inner, ellPair_sum M _ y (insert n y.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single_of_mem n (Finset.mem_insert_self _ _)]
  · rw [Finsupp.single_eq_same]
  · intro m _ hm
    rw [Finsupp.single_eq_of_ne hm]
    exact inner_zero_left_of M (y m)
where
  inner_zero_left_of (M : HilbertModule.{0, u, w} ℂ D) (w : M.V) : M.inner 0 w = 0 := by
    rw [← M.inner_star, show M.inner w 0 = 0 from map_zero (M.innerLinear w), star_zero]

def ellSingle (n : ℕ) : M.V →L[ℂ] (ell M).V :=
  LinearMap.mkContinuous ((ellEmbed M).comp (Finsupp.lsingle n)) 1 fun z => by
    rw [one_mul]
    refine le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg z) two_ne_zero).mp ?_)
    change ‖ellEmbed M (Finsupp.single n z)‖ ^ 2 = ‖z‖ ^ 2
    rw [← (ell M).inner_norm, ellEmbed_single_inner, Finsupp.single_eq_same, M.inner_norm]

theorem ellSingle_apply (n : ℕ) (z : M.V) : ellSingle M n z = ellEmbed M (Finsupp.single n z) :=
  rfl

theorem norm_coordinate_le (n : ℕ) (x : ℕ →₀ M.V) : ‖x n‖ ≤ 1 * ‖ellEmbed M x‖ := by
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [ellEmbed_norm_sq, ← M.inner_norm]
  refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (inner_self_nonnegative M _)
  rw [ellPair_sum M x x (insert n x.support) (Finset.subset_insert _ _)]
  exact Finset.single_le_sum (fun m _ => inner_self_nonnegative M (x m))
    (Finset.mem_insert_self _ _)

theorem exists_ellCoordinate (n : ℕ) : ∃ S : (ell M).V →L[ℂ] M.V,
    ∀ x, S (ellEmbed M x) = x n :=
  ProperExtension.exists_extension_embed (ellData M)
    (Finsupp.lapply n : (ℕ →₀ M.V) →ₗ[ℂ] M.V) 1 (norm_coordinate_le M n)

def ellCoordinate (n : ℕ) : (ell M).V →L[ℂ] M.V := (exists_ellCoordinate M n).choose

theorem ellCoordinate_embed (n : ℕ) (x : ℕ →₀ M.V) : ellCoordinate M n (ellEmbed M x) = x n :=
  (exists_ellCoordinate M n).choose_spec x

theorem ellSingle_inner (n : ℕ) (z : M.V) (w : (ell M).V) :
    (ell M).inner (ellSingle M n z) w = M.inner z (ellCoordinate M n w) := by
  have h : (ell M).innerLinear (ellSingle M n z) =
      (M.innerLinear z).comp (ellCoordinate M n).toLinearMap := by
    have hc : Continuous fun w => (ell M).inner (ellSingle M n z) w :=
      ((ell M).innerCLM (ellSingle M n z)).continuous
    have hc' : Continuous fun w => M.inner z (ellCoordinate M n w) :=
      (M.innerCLM z).continuous.comp (ellCoordinate M n).continuous
    refine LinearMap.ext fun w => congrFun ((ellData M).clm_ext hc hc' fun x => ?_) w
    change (ell M).inner (ellEmbed M (Finsupp.single n z)) (ellEmbed M x) =
      M.inner z (ellCoordinate M n (ellEmbed M x))
    exact (ellEmbed_single_inner M n z x).trans
      (congrArg (M.inner z) (ellCoordinate_embed M n x).symm)
  exact LinearMap.congr_fun h w

theorem ellCoordinate_single (n m : ℕ) (z : M.V) :
    ellCoordinate M n (ellSingle M m z) = if m = n then z else 0 := by
  rw [ellSingle_apply, ellCoordinate_embed]
  split_ifs with h
  · rw [h, Finsupp.single_eq_same]
  · exact Finsupp.single_eq_of_ne (Ne.symm h)

end Bost.Amenable.HigsonKasparov.Lifting
