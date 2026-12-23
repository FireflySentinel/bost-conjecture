module

public import Bost.Amenable.HigsonKasparovHomotopyOperator
public import Bost.Analytic.HilbertModuleCompact

@[expose] public section

noncomputable section
open Filter Topology
open scoped CStarAlgebra ComplexOrder unitInterval

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Lifting

universe u v w w'

theorem compact_sandwich {B : Type u} [NonUnitalCStarAlgebra B]
    (M : HilbertModule.{0, u, w} ℂ B) (N : HilbertModule.{0, u, w'} ℂ B)
    (S T : M.V →L[ℂ] N.V) (S' T' : N.V →L[ℂ] M.V)
    (hS : ∀ x y, N.inner (S x) y = M.inner x (S' y))
    (hT : ∀ x y, N.inner (T x) y = M.inner x (T' y))
    {R : M.V →L[ℂ] M.V} (hR : R ∈ M.compactOperators) :
    S.comp (R.comp T') ∈ N.compactOperators := by
  have hext (p q : N.V) (h : ∀ z, N.inner z p = N.inner z q) : p = q := by
    refine sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_))
    rw [← N.inner_norm, N.inner_sub_right, h, sub_self, norm_zero]
  have hflip (z : N.V) (x : M.V) (V : M.V →L[ℂ] N.V) (V' : N.V →L[ℂ] M.V)
      (h : ∀ x y, N.inner (V x) y = M.inner x (V' y)) : N.inner z (V x) = M.inner (V' z) x := by
    rw [← N.inner_star, h, M.inner_star]
  have hlinear (x : M.V) (b : B) : S (M.right b x) = N.right b (S x) := by
    refine hext _ _ fun z => ?_
    rw [hflip z _ S S' hS, N.inner_right, M.inner_right, hflip z _ S S' hS]
  let L : (M.V →L[ℂ] M.V) →L[ℂ] (N.V →L[ℂ] N.V) :=
    (ContinuousLinearMap.compL ℂ N.V M.V N.V S).comp
      ((ContinuousLinearMap.compL ℂ N.V M.V M.V).flip T')
  have hs : Submodule.span ℂ (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2) ≤
      N.compactOperators.comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have h : S.comp ((M.rankOne x y).comp T') = N.rankOne (S x) (T y) := by
      refine ContinuousLinearMap.ext fun z => ?_
      change S (M.right (M.inner y (T' z)) x) = N.right (N.inner (T y) z) (S x)
      rw [hlinear, hT]
    change S.comp ((M.rankOne x y).comp T') ∈ N.compactOperators
    rw [h]
    exact N.rankOne_mem_compact _ _
  exact closure_minimal hs (N.isClosed_compactOperators.preimage L.continuous) hR

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P)

local notation "A" => P.obj.alg.carrier
local notation "U" => Unitization ℂ P.obj.alg.carrier
local notation "V" => E.hilbert.V
local notation "M" => stinespring F hD
local notation "H" => ell E.hilbert

local instance homotopyCompactOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance homotopyCompactStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def unitProduct (x : U) (a : A) : A := (x * (a : U)).snd

def productUnit (a : A) (x : U) : A := ((a : U) * x).snd

theorem unitProduct_spec {Z : Type*} [NonUnitalCStarAlgebra Z] (x : Unitization ℂ Z) (a : Z) :
    ((x * (a : Unitization ℂ Z)).snd : Unitization ℂ Z) = x * (a : Unitization ℂ Z) := by
  refine Unitization.ext ?_ rfl
  rw [Unitization.fst_inr, Unitization.fst_mul, Unitization.fst_inr, mul_zero]

theorem productUnit_spec {Z : Type*} [NonUnitalCStarAlgebra Z] (x : Unitization ℂ Z) (a : Z) :
    (((a : Unitization ℂ Z) * x).snd : Unitization ℂ Z) = (a : Unitization ℂ Z) * x := by
  refine Unitization.ext ?_ rfl
  rw [Unitization.fst_inr, Unitization.fst_mul, Unitization.fst_inr, zero_mul]

omit [IsTopologicalGroup G] in
theorem unitized_mul_rep (x : U) (a : A) :
    unitizedRep F hD x * rep F hD a = rep F hD (unitProduct x a) := by
  rw [← unitizedRep_inr, ← unitizedRep_inr, ← map_mul, unitProduct, unitProduct_spec]

omit [IsTopologicalGroup G] in
theorem rep_mul_unitized (a : A) (x : U) :
    rep F hD a * unitizedRep F hD x = rep F hD (productUnit a x) := by
  rw [← unitizedRep_inr, ← unitizedRep_inr, ← map_mul, productUnit, productUnit_spec]

def cut (N : ℕ) : (H).V →L[ℂ] (H).V :=
  ∑ n ∈ Finset.range N, (ellSingle E.hilbert n).comp (ellCoordinate E.hilbert n)

omit [IsTopologicalGroup G] in
theorem ellCoordinate_column (t : I) (a : A) (y : (M).V) (m : ℕ) :
    ellCoordinate E.hilbert m (homotopyColumn F hD d t a y) =
      homotopyTerm F hD d t a m y := by
  have h : Tendsto (fun N => ellCoordinate E.hilbert m (homotopySum F hD d t a N y)) atTop
      (𝓝 (ellCoordinate E.hilbert m (homotopyColumn F hD d t a y))) :=
    ((ellCoordinate E.hilbert m).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℂ (H).V y).continuous.tendsto _).comp
        (tendsto_homotopyColumn F hD d t a))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop m] with N hN
  symm
  rw [homotopySum_apply, _root_.map_sum,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hN)]
  · rw [ellCoordinate_single, ite_eq_left rfl]
  · intro n _ hn
    rw [ellCoordinate_single, ite_eq_right hn]

omit [IsTopologicalGroup G] in
theorem cut_column (t : I) (a : A) (N : ℕ) :
    (cut (E := E) N).comp (homotopyColumn F hD d t a) = homotopySum F hD d t a N := by
  refine ContinuousLinearMap.ext fun y => ?_
  change cut (E := E) N (homotopyColumn F hD d t a y) = homotopySum F hD d t a N y
  rw [cut, _root_.sum_apply, homotopySum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ellSingle E.hilbert n (ellCoordinate E.hilbert n (homotopyColumn F hD d t a y)) = _
  rw [ellCoordinate_column]

omit [IsTopologicalGroup G] in
theorem cut_inner (N : ℕ) (x y : (H).V) :
    (H).inner (cut (E := E) N x) y = (H).inner x (cut (E := E) N y) := by
  have h (p q : (H).V) : (H).inner (cut (E := E) N p) q =
      ∑ n ∈ Finset.range N, E.hilbert.inner (ellCoordinate E.hilbert n p)
        (ellCoordinate E.hilbert n q) := by
    rw [← (H).inner_star, cut, _root_.sum_apply]
    have h1 := _root_.map_sum ((H).innerLinear q)
      (fun n => ellSingle E.hilbert n (ellCoordinate E.hilbert n p)) (Finset.range N)
    change star ((H).innerLinear q (∑ n ∈ Finset.range N,
      ellSingle E.hilbert n (ellCoordinate E.hilbert n p))) = _
    rw [h1, star_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    change star ((H).inner q (ellSingle E.hilbert n (ellCoordinate E.hilbert n p))) = _
    rw [(H).inner_star, ellSingle_inner]
  rw [h, ← (H).inner_star (cut (E := E) N y) x, h, star_sum]
  exact Finset.sum_congr rfl fun n _ => (E.hilbert.inner_star _ _).symm

def cutAdjointable (N : ℕ) : (H).adjointable :=
  ⟨cut (E := E) N, cut (E := E) N, cut_inner N⟩

omit [IsTopologicalGroup G] in
theorem tendsto_cut_path (t : I) (a : A) :
    Tendsto (fun N => (cut (E := E) N).comp (pathOperator F hD d t a)) atTop
      (𝓝 (pathOperator F hD d t a)) := by
  have h := ((ContinuousLinearMap.compL ℂ (H).V (M).V (H).V).flip
    (rowOperator F hD d t)).continuous.tendsto _ |>.comp (tendsto_homotopyColumn F hD d t a)
  refine h.congr fun N => ?_
  change (homotopySum F hD d t a N).comp (rowOperator F hD d t) = _
  rw [← cut_column]
  rfl

omit [IsTopologicalGroup G] in
theorem tendsto_path_cut (t : I) (a : A) :
    Tendsto (fun N => (pathOperator F hD d t a).comp (cut (E := E) N)) atTop
      (𝓝 (pathOperator F hD d t a)) := by
  have h1 : Tendsto (fun N => cutAdjointable (E := E) N * pathAdjointable F hD d t (star a)) atTop
      (𝓝 (pathAdjointable F hD d t (star a))) :=
    tendsto_subtype_rng.mpr (tendsto_cut_path F hD d t (star a))
  have h2 := h1.star
  rw [pathAdjointable_star, star_star] at h2
  refine (tendsto_subtype_rng.mp h2).congr fun N => ?_
  have h3 : star (cutAdjointable (E := E) N) = cutAdjointable (E := E) N :=
    Subtype.ext (((H).isAdjoint_star (cutAdjointable (E := E) N)).unique (cut_inner N))
  have h4 : star (cutAdjointable (E := E) N * pathAdjointable F hD d t (star a)) =
      pathAdjointable F hD d t a * cutAdjointable (E := E) N := by
    rw [star_mul, pathAdjointable_star, star_star, h3]
  exact congrArg Subtype.val h4

end Bost.Amenable.HigsonKasparov.ProperExtension
