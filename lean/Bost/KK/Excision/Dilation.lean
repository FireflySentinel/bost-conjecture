module

public import Bost.KK.Excision.Positive
public import Bost.KK.External.PreHilbert

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap Bost.Analytic
open scoped CStarAlgebra ComplexOrder

namespace Bost.KK.Excision.Core

universe u

variable {J A Q : Type u} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] (E : Core J A Q) [PartialOrder J] [StarOrderedRing J]

local instance unitizationOrder : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
local instance unitizationStarOrder : StarOrderedRing (Unitization ℂ Q) :=
  CStarAlgebra.spectralOrderedRing _

def pairS (f : Unitization ℂ Q →₀ J) : (Unitization ℂ Q →₀ J) →ₗ[ℂ] J :=
  f.sum fun z k => Finsupp.lsum ℂ fun w =>
    (LinearMap.mul ℂ J (star k)).comp (E.mult (star z * w)).toLinearMap

omit [PartialOrder J] [StarOrderedRing J] in
theorem pairS_apply (f g : Unitization ℂ Q →₀ J) :
    E.pairS f g = f.sum fun z k => g.sum fun w n => star k * E.mult (star z * w) n := by
  simp only [pairS, Finsupp.sum, LinearMap.sum_apply, Finsupp.lsum_apply, LinearMap.comp_apply,
    LinearMap.mul_apply', ContinuousLinearMap.coe_coe]

omit [PartialOrder J] [StarOrderedRing J] in
theorem pairS_map (h h' : Unitization ℂ Q → Unitization ℂ Q) (f g : Unitization ℂ Q →₀ J) :
    E.pairS (f.mapDomain h) (g.mapDomain h') =
      f.sum fun z k => g.sum fun w n => star k * E.mult (star (h z) * h' w) n := by
  rw [pairS_apply, Finsupp.sum_mapDomain_index]
  · refine Finset.sum_congr rfl fun z _ => ?_
    refine Finsupp.sum_mapDomain_index (fun _ => by rw [map_zero, mul_zero]) fun _ _ _ => ?_
    rw [map_add, mul_add]
  · exact fun _ => Finset.sum_eq_zero fun _ _ => by simp only [star_zero, zero_mul]
  · intro _ k k'
    simp only [star_add, add_mul, Finsupp.sum_add]

omit [PartialOrder J] [StarOrderedRing J] in
theorem pairS_single (z w : Unitization ℂ Q) (k n : J) :
    E.pairS (Finsupp.single z k) (Finsupp.single w n) = star k * E.mult (star z * w) n := by
  rw [pairS_apply, Finsupp.sum_single_index, Finsupp.sum_single_index]
  · rw [map_zero, mul_zero]
  · exact Finset.sum_eq_zero fun _ _ => by simp only [star_zero, zero_mul]

omit [PartialOrder J] [StarOrderedRing J] in
theorem star_pairS (f g : Unitization ℂ Q →₀ J) : star (E.pairS f g) = E.pairS g f := by
  rw [pairS_apply, pairS_apply]
  simp only [Finsupp.sum, star_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_)
  rw [star_mul, star_star, E.star_mult, StarMul.star_mul, star_star]

def pair (x : J × (Unitization ℂ Q →₀ J)) : J × (Unitization ℂ Q →₀ J) →ₗ[ℂ] J :=
  (LinearMap.mul ℂ J (star x.1)).comp (LinearMap.fst ℂ _ _) +
    (E.pairS x.2).comp (LinearMap.snd ℂ _ _)

omit [PartialOrder J] [StarOrderedRing J] in
theorem pair_apply (x y : J × (Unitization ℂ Q →₀ J)) :
    E.pair x y = star x.1 * y.1 + E.pairS x.2 y.2 := rfl

theorem pairS_nonneg (f : Unitization ℂ Q →₀ J) : 0 ≤ E.pairS f f := by
  have h := E.mult_positive (fun a : f.support => (a : Unitization ℂ Q)) (fun a => f a)
  rw [pairS_apply]
  unfold Finsupp.sum
  rw [← Finset.sum_coe_sort f.support]
  refine h.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  exact Finset.sum_coe_sort f.support fun w => star (f a) * E.mult (star (a : Unitization ℂ Q) * w) (f w)

def preData : Bost.KK.External.PreHilbert.{u} J where
  X := J × (Unitization ℂ Q →₀ J)
  pair := E.pair
  pair_star x y := by
    rw [pair_apply, pair_apply, star_add, star_pairS, star_mul, star_star]
  pair_nonneg x := add_nonneg (star_mul_self_nonneg x.1) (E.pairS_nonneg x.2)
  right :=
    { toFun := fun b => LinearMap.prodMap ((LinearMap.mul ℂ J).flip b)
        (Finsupp.mapRange.linearMap ((LinearMap.mul ℂ J).flip b))
      map_add' := fun b c => by
        refine LinearMap.ext fun x => Prod.ext (mul_add x.1 b c) (Finsupp.ext fun z => ?_)
        exact mul_add (x.2 z) b c
      map_smul' := fun r b => by
        refine LinearMap.ext fun x => Prod.ext (mul_smul_comm r x.1 b) (Finsupp.ext fun z => ?_)
        exact mul_smul_comm r (x.2 z) b }
  pair_right x y b := by
    change star x.1 * (y.1 * b) +
        E.pairS x.2 (Finsupp.mapRange.linearMap ((LinearMap.mul ℂ J).flip b) y.2) =
      (star x.1 * y.1 + E.pairS x.2 y.2) * b
    have h (g : Unitization ℂ Q →₀ J) :
        E.pairS x.2 (Finsupp.mapRange.linearMap ((LinearMap.mul ℂ J).flip b) g) =
          E.pairS x.2 g * b := by
      induction g using Finsupp.induction_linear with
      | zero => simp only [map_zero, zero_mul]
      | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_mul]
      | single z k =>
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, pairS_apply, pairS_apply,
          Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
        · change star (x.2 w) * E.mult (star w * z) (k * b) =
            star (x.2 w) * E.mult (star w * z) k * b
          rw [mult_right, mul_assoc]
        all_goals simp only [map_zero, mul_zero]
    rw [h, add_mul, mul_assoc]

abbrev module : HilbertModule ℂ J := E.preData.toModule

def state (x : J × (Unitization ℂ Q →₀ J)) : E.module.V := E.preData.embed x

theorem state_inner (x y : J × (Unitization ℂ Q →₀ J)) :
    E.module.inner (E.state x) (E.state y) = E.pair x y := E.preData.inner_embed x y

theorem state_add (x y : J × (Unitization ℂ Q →₀ J)) :
    E.state (x + y) = E.state x + E.state y := map_add E.preData.embed x y

theorem state_smul (c : ℂ) (x : J × (Unitization ℂ Q →₀ J)) :
    E.state (c • x) = c • E.state x := map_smul E.preData.embed c x

theorem state_right (b : J) (x : J × (Unitization ℂ Q →₀ J)) :
    E.module.right b (E.state x) =
      E.state (x.1 * b, Finsupp.mapRange.linearMap ((LinearMap.mul ℂ J).flip b) x.2) :=
  E.preData.right_embed b x

theorem state_closed {C : E.module.V → Prop} (hC : IsClosed {v | C v}) (h : ∀ x, C (E.state x))
    (v : E.module.V) : C v :=
  isClosed_property E.preData.denseRange_embed hC h v

theorem state_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {S T : E.module.V →L[ℂ] W} (h : ∀ x, S (E.state x) = T (E.state x)) : S = T :=
  E.preData.ext_embed h

theorem state_norm_sq (x : J × (Unitization ℂ Q →₀ J)) :
    ‖E.state x‖ ^ 2 = ‖E.pair x x‖ := E.preData.norm_embed_sq x

theorem eq_of_inner_state (v w : E.module.V)
    (h : ∀ x, E.module.inner v (E.state x) = E.module.inner w (E.state x)) : v = w := by
  have h' (z : E.module.V) : E.module.inner v z = E.module.inner w z :=
    E.state_closed (C := fun z => E.module.inner v z = E.module.inner w z)
      (isClosed_eq (E.module.innerCLM v).continuous (E.module.innerCLM w).continuous) h z
  have h0 : E.module.inner (v - w) (v - w) = 0 := by
    have hs (z : E.module.V) : E.module.inner (v - w) z = 0 := by
      rw [← E.module.inner_star, show E.module.inner z (v - w) =
          E.module.inner z v - E.module.inner z w from map_sub (E.module.innerCLM z) v w,
        star_sub, E.module.inner_star, E.module.inner_star, h', sub_self]
    exact hs _
  have hn := E.module.inner_norm (v - w)
  rw [h0, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn.symm))

def incJ : J →L[ℂ] E.module.V :=
  (E.preData.embed.comp (LinearMap.inl ℂ J (Unitization ℂ Q →₀ J))).mkContinuous 1 fun j => by
    have h : ‖E.state (j, 0)‖ ^ 2 = ‖j‖ ^ 2 := by
      rw [state_norm_sq, pair_apply, map_zero, add_zero, CStarRing.norm_star_mul_self, pow_two]
    rw [one_mul]
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h).le

theorem incJ_apply (j : J) : E.incJ j = E.state (j, 0) := rfl

def incH : J →L[ℂ] E.module.V :=
  (E.preData.embed.comp ((LinearMap.inr ℂ J (Unitization ℂ Q →₀ J)).comp
    (Finsupp.lsingle 1))).mkContinuous 1 fun j => by
    have h : ‖E.state (0, Finsupp.single 1 j)‖ ^ 2 = ‖j‖ ^ 2 := by
      rw [state_norm_sq, pair_apply, star_zero, zero_mul, zero_add, pairS_single, star_one, one_mul,
        mult_one, CStarRing.norm_star_mul_self, pow_two]
    rw [one_mul]
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h).le

theorem incH_apply (j : J) : E.incH j = E.state (0, Finsupp.single 1 j) := rfl

def compH : (Unitization ℂ Q →₀ J) →ₗ[ℂ] J :=
  Finsupp.lsum ℂ fun w => (E.mult w).toLinearMap

omit [PartialOrder J] [StarOrderedRing J] in
theorem pairS_single_one (k : J) (f : Unitization ℂ Q →₀ J) :
    E.pairS (Finsupp.single 1 k) f = star k * E.compH f := by
  rw [pairS_apply, Finsupp.sum_single_index]
  · rw [compH, Finsupp.lsum_apply]
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [star_one, _root_.one_mul, ContinuousLinearMap.coe_coe]
  · exact Finset.sum_eq_zero fun _ _ => by simp only [star_zero, zero_mul]

theorem norm_fst_le (x : J × (Unitization ℂ Q →₀ J)) : ‖x.1‖ ≤ 1 * ‖E.state x‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [state_norm_sq, pow_two, ← CStarRing.norm_star_mul_self]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (le_add_of_nonneg_right (E.pairS_nonneg x.2)) (star_mul_self_nonneg x.1)

theorem norm_compH_le (x : J × (Unitization ℂ Q →₀ J)) : ‖E.compH x.2‖ ≤ 1 * ‖E.state x‖ := by
  rw [one_mul]
  have h : E.module.inner (E.incH (E.compH x.2)) (E.state x) =
      star (E.compH x.2) * E.compH x.2 := by
    rw [incH_apply, state_inner, pair_apply, star_zero, zero_mul, zero_add, pairS_single_one]
  have hb := E.module.inner_bound (E.incH (E.compH x.2)) (E.state x)
  rw [h, CStarRing.norm_star_mul_self] at hb
  have hi : ‖E.incH (E.compH x.2)‖ ≤ ‖E.compH x.2‖ :=
    (E.incH.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans_eq (one_mul _)
  rcases (norm_nonneg (E.compH x.2)).eq_or_lt' with h0 | h0
  · rw [h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (hb.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) h0

def adjJ : E.module.V →L[ℂ] J :=
  (LinearMap.fst ℂ J (Unitization ℂ Q →₀ J)).extendOfNorm E.preData.embed

def adjH : E.module.V →L[ℂ] J :=
  (E.compH.comp (LinearMap.snd ℂ J (Unitization ℂ Q →₀ J))).extendOfNorm E.preData.embed

theorem adjJ_state (x : J × (Unitization ℂ Q →₀ J)) : E.adjJ (E.state x) = x.1 :=
  LinearMap.extendOfNorm_eq (f := LinearMap.fst ℂ J (Unitization ℂ Q →₀ J))
    (e := E.preData.embed) E.preData.denseRange_embed ⟨1, fun y => E.norm_fst_le y⟩ x

theorem adjH_state (x : J × (Unitization ℂ Q →₀ J)) : E.adjH (E.state x) = E.compH x.2 :=
  LinearMap.extendOfNorm_eq (f := E.compH.comp (LinearMap.snd ℂ J (Unitization ℂ Q →₀ J)))
    (e := E.preData.embed) E.preData.denseRange_embed ⟨1, fun y => E.norm_compH_le y⟩ x

theorem inner_incJ (j : J) (v : E.module.V) :
    E.module.inner (E.incJ j) v = star j * E.adjJ v := by
  refine E.state_closed (C := fun v => E.module.inner (E.incJ j) v = star j * E.adjJ v)
    (isClosed_eq (E.module.innerCLM _).continuous (continuous_const.mul E.adjJ.continuous))
    (fun x => ?_) v
  rw [incJ_apply, state_inner, pair_apply, adjJ_state, pairS_apply, Finsupp.sum_zero_index,
    add_zero]

theorem inner_incH (j : J) (v : E.module.V) :
    E.module.inner (E.incH j) v = star j * E.adjH v := by
  refine E.state_closed (C := fun v => E.module.inner (E.incH j) v = star j * E.adjH v)
    (isClosed_eq (E.module.innerCLM _).continuous (continuous_const.mul E.adjH.continuous))
    (fun x => ?_) v
  rw [incH_apply, state_inner, pair_apply, adjH_state, star_zero, zero_mul, zero_add,
    pairS_single_one]

theorem adjJ_incJ (j : J) : E.adjJ (E.incJ j) = j := by rw [incJ_apply, adjJ_state]

theorem adjH_incJ (j : J) : E.adjH (E.incJ j) = 0 := by
  rw [incJ_apply, adjH_state, map_zero]

theorem adjJ_incH (j : J) : E.adjJ (E.incH j) = 0 := by rw [incH_apply, adjJ_state]

theorem adjH_incH (j : J) : E.adjH (E.incH j) = j := by
  rw [incH_apply, adjH_state, compH, Finsupp.lsum_single, ContinuousLinearMap.coe_coe, mult_one]

theorem right_incJ (b j : J) : E.module.right b (E.incJ j) = E.incJ (j * b) := by
  rw [incJ_apply, state_right, incJ_apply, map_zero]

theorem right_incH (b j : J) : E.module.right b (E.incH j) = E.incH (j * b) := by
  rw [incH_apply, state_right, incH_apply, zero_mul, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single]
  rfl

theorem state_snd_add (u v : Unitization ℂ Q →₀ J) :
    E.state (0, u + v) = E.state (0, u) + E.state (0, v) := by
  rw [← state_add, Prod.mk_add_mk, add_zero]

theorem state_split (j : J) (t : Unitization ℂ Q →₀ J) :
    E.state (j, t) = E.state (j, 0) + E.state (0, t) := by
  rw [← state_add, Prod.mk_add_mk, add_zero, zero_add]

def opPre (a : A) (y : Unitization ℂ Q) :
    J × (Unitization ℂ Q →₀ J) →ₗ[ℂ] J × (Unitization ℂ Q →₀ J) :=
  LinearMap.prodMap (E.act a).toLinearMap (Finsupp.lmapDomain J ℂ fun w => y * w)

omit [PartialOrder J] [StarOrderedRing J] in
theorem opPre_apply (a : A) (y : Unitization ℂ Q) (x : J × (Unitization ℂ Q →₀ J)) :
    E.opPre a y x = (E.act a x.1, x.2.mapDomain fun w => y * w) := rfl

omit [PartialOrder J] [StarOrderedRing J] in
theorem pairS_mul_left (y : Unitization ℂ Q) (f g : Unitization ℂ Q →₀ J) :
    E.pairS (f.mapDomain fun w => y * w) g = E.pairS f (g.mapDomain fun w => star y * w) := by
  have h1 := E.pairS_map (fun w => y * w) id f g
  have h2 := E.pairS_map id (fun w => star y * w) f g
  rw [Finsupp.mapDomain_id] at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [id_eq, StarMul.star_mul, _root_.mul_assoc]

omit [PartialOrder J] [StarOrderedRing J] in
theorem pair_opPre (a : A) (y : Unitization ℂ Q) (x x' : J × (Unitization ℂ Q →₀ J)) :
    E.pair (E.opPre a y x) x' = E.pair x (E.opPre (star a) (star y) x') := by
  rw [pair_apply, pair_apply, opPre_apply, opPre_apply, star_act, pairS_mul_left]

theorem pairS_mul_le (y : Unitization ℂ Q) (f : Unitization ℂ Q →₀ J) :
    E.pairS (f.mapDomain fun w => y * w) (f.mapDomain fun w => y * w) ≤
      (‖y‖ ^ 2 : ℝ) • E.pairS f f := by
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := y)))
  have hf (u : Unitization ℂ Q) :
      E.pairS (f.mapDomain fun w => u * w) (f.mapDomain fun w => u * w) =
        f.sum fun z k => f.sum fun w n => star k * E.mult (star z * (star u * u) * w) n := by
    rw [pairS_map]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [StarMul.star_mul, mul_assoc]
  have h : E.pairS (f.mapDomain fun w => r * w) (f.mapDomain fun w => r * w) =
      (‖y‖ ^ 2 : ℝ) • E.pairS f f -
        E.pairS (f.mapDomain fun w => y * w) (f.mapDomain fun w => y * w) := by
    rw [hf, hf, ← hr, pairS_apply]
    simp only [Finsupp.sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    rw [mul_sub, sub_mul, map_sub, sub_apply, mul_sub, IsScalarTower.algebraMap_apply ℝ ℂ
      (Unitization ℂ Q), ← Algebra.commutes, mul_assoc, ← Algebra.smul_def, map_smul,
      smul_apply, mul_smul_comm, Complex.coe_algebraMap, Complex.coe_smul]
  exact sub_nonneg.mp (h ▸ E.pairS_nonneg _)

theorem act_star_mul_le (a : A) (j : J) :
    star (E.act a j) * E.act a j ≤ (‖a‖ ^ 2 : ℝ) • (star j * j) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  rw [← sub_nonneg]
  apply Bost.Amenable.HigsonKasparov.Lifting.nonneg_of_map_nonneg E.i E.injective
  rw [map_sub, sub_nonneg, map_mul, map_star, ← Complex.coe_smul, map_smul, Complex.coe_smul,
    map_mul, map_star, i_act,
    StarMul.star_mul, mul_assoc, ← mul_assoc (star a), ← mul_assoc]
  refine (CStarAlgebra.star_left_conjugate_le_norm_smul (a := E.i j) (b := star a * a)
    (IsSelfAdjoint.star_mul_self a)).trans_eq ?_
  rw [CStarRing.norm_star_mul_self, pow_two]

theorem pair_opPre_le (a : A) (y : Unitization ℂ Q) (x : J × (Unitization ℂ Q →₀ J)) :
    ‖E.pair (E.opPre a y x) (E.opPre a y x)‖ ≤ (max ‖a‖ ‖y‖) ^ 2 * ‖E.pair x x‖ := by
  have h0 : 0 ≤ E.pair (E.opPre a y x) (E.opPre a y x) := E.preData.pair_nonneg _
  have h : E.pair (E.opPre a y x) (E.opPre a y x) ≤ ((max ‖a‖ ‖y‖) ^ 2 : ℝ) • E.pair x x := by
    rw [pair_apply, pair_apply, opPre_apply, smul_add]
    refine add_le_add ((E.act_star_mul_le a x.1).trans ?_) ((E.pairS_mul_le y x.2).trans ?_)
    · exact smul_le_smul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (star_mul_self_nonneg _)
    · exact smul_le_smul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (E.pairS_nonneg _)
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h h0).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]

def op (a : A) (y : Unitization ℂ Q) : E.module.V →L[ℂ] E.module.V :=
  E.preData.extend E.preData (E.opPre a y) (max ‖a‖ ‖y‖) (le_max_of_le_left (norm_nonneg _))
    (E.pair_opPre_le a y)

theorem op_state (a : A) (y : Unitization ℂ Q) (x : J × (Unitization ℂ Q →₀ J)) :
    E.op a y (E.state x) = E.state (E.opPre a y x) :=
  E.preData.extend_embed E.preData _ _ _ _ x

theorem norm_op_le (a : A) (y : Unitization ℂ Q) : ‖E.op a y‖ ≤ max ‖a‖ ‖y‖ :=
  E.preData.norm_extend_le E.preData _ _ _ _

theorem op_adjoint (a : A) (y : Unitization ℂ Q) :
    E.module.IsAdjoint (E.op a y) (E.op (star a) (star y)) :=
  E.preData.inner_extend_adjoint E.preData _ _ _ _ _ _ _ _ (E.pair_opPre a y)

theorem state_single_add (z w : Unitization ℂ Q) (k : J) :
    E.state (0, Finsupp.single (z + w) k) =
      E.state (0, Finsupp.single z k) + E.state (0, Finsupp.single w k) := by
  refine E.eq_of_inner_state _ _ fun x => ?_
  have h (a b : E.module.V) (c : E.module.V) :
      E.module.inner (a + b) c = E.module.inner a c + E.module.inner b c := by
    rw [← E.module.inner_star, E.module.inner_add, star_add, E.module.inner_star,
      E.module.inner_star]
  simp only [h, state_inner, pair_apply, star_zero, zero_mul, zero_add, pairS_apply]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp only [Finsupp.sum, ← Finset.sum_add_distrib, star_add, add_mul, map_add, add_apply,
      mul_add]
  all_goals exact Finset.sum_eq_zero fun _ _ => by simp only [star_zero, zero_mul]

theorem state_single_smul (c : ℂ) (z : Unitization ℂ Q) (k : J) :
    E.state (0, Finsupp.single (c • z) k) = c • E.state (0, Finsupp.single z k) := by
  refine E.eq_of_inner_state _ _ fun x => ?_
  have h (a b : E.module.V) : E.module.inner (c • a) b = star c • E.module.inner a b := by
    rw [← E.module.inner_star, E.module.inner_smul, star_smul, E.module.inner_star]
  simp only [h, state_inner, pair_apply, star_zero, zero_mul, zero_add, pairS_apply]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp only [Finsupp.sum, Finset.smul_sum, star_smul, smul_mul_assoc, map_smul, smul_apply,
      mul_smul_comm]
  all_goals exact Finset.sum_eq_zero fun _ _ => by simp only [star_zero, zero_mul]

theorem state_single_add_right (z : Unitization ℂ Q) (k n : J) :
    E.state (0, Finsupp.single z (k + n)) =
      E.state (0, Finsupp.single z k) + E.state (0, Finsupp.single z n) := by
  rw [← state_add, Prod.mk_add_mk, add_zero, Finsupp.single_add]

theorem state_single_smul_right (c : ℂ) (z : Unitization ℂ Q) (k : J) :
    E.state (0, Finsupp.single z (c • k)) = c • E.state (0, Finsupp.single z k) := by
  rw [← state_smul, Prod.smul_mk, smul_zero, Finsupp.smul_single]

theorem norm_state_single_le (z : Unitization ℂ Q) (k : J) :
    ‖E.state (0, Finsupp.single z k)‖ ≤ ‖z‖ * ‖k‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hm : (Finsupp.single (1 : Unitization ℂ Q) k).mapDomain (fun w => z * w) =
      Finsupp.single z k := by rw [Finsupp.mapDomain_single, _root_.mul_one]
  have h := E.pairS_mul_le z (Finsupp.single 1 k)
  rw [hm] at h
  rw [state_norm_sq, pair_apply, star_zero, zero_mul, zero_add, mul_pow]
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h (E.pairS_nonneg _)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), pairS_single, star_one, _root_.one_mul,
    mult_one, CStarRing.norm_star_mul_self, pow_two ‖k‖]

def single : Unitization ℂ Q →L[ℂ] J →L[ℂ] E.module.V :=
  (LinearMap.mk₂ ℂ (fun z k => E.state (0, Finsupp.single z k))
    (fun z w k => E.state_single_add z w k) (fun c z k => E.state_single_smul c z k)
    (fun z k n => E.state_single_add_right z k n)
    (fun c z k => E.state_single_smul_right c z k)).mkContinuous₂ 1 fun z k => by
      rw [_root_.one_mul]
      exact E.norm_state_single_le z k

theorem single_apply (z : Unitization ℂ Q) (k : J) :
    E.single z k = E.state (0, Finsupp.single z k) := rfl

theorem state_mem_span (x : J × (Unitization ℂ Q →₀ J)) :
    E.state x = E.incJ x.1 + x.2.sum fun z k => E.single z k := by
  obtain ⟨j, f⟩ := x
  have h : E.state (0, f) = f.sum fun z k => E.single z k := by
    induction f using Finsupp.induction_linear with
    | zero => rw [Finsupp.sum_zero_index]; exact map_zero E.preData.embed
    | add f g hf hg =>
      rw [Finsupp.sum_add_index' (fun z => map_zero (E.single z)) fun z => map_add (E.single z),
        ← hf, ← hg, state_snd_add]
    | single z k =>
      change _ = (Finsupp.single z k).sum fun w n => E.single w n
      rw [Finsupp.sum_single_index]
      exacts [rfl, map_zero _]
  change E.state (j, f) = E.incJ j + f.sum fun z k => E.single z k
  rw [← h, incJ_apply, ← state_add, Prod.mk_add_mk, add_zero, zero_add]

theorem separableSpace [TopologicalSpace.SeparableSpace J]
    [TopologicalSpace.SeparableSpace Q] : TopologicalSpace.SeparableSpace E.module.V := by
  have : TopologicalSpace.SeparableSpace (Unitization ℂ Q) :=
    (Unitization.uniformEquivProd (𝕜 := ℂ) (A := Q)).symm.surjective.denseRange.separableSpace
      (Unitization.uniformEquivProd (𝕜 := ℂ) (A := Q)).symm.continuous
  let S : Set E.module.V := Set.range E.incJ ∪
    Set.range fun z : Unitization ℂ Q × J => E.single z.1 z.2
  have hS : TopologicalSpace.IsSeparable S :=
    (TopologicalSpace.isSeparable_range E.incJ.continuous).union
      (TopologicalSpace.isSeparable_range
        ((E.single.continuous.comp continuous_fst).clm_apply continuous_snd))
  refine TopologicalSpace.isSeparable_univ_iff.mp
    ((hS.span (R := ℂ)).closure.mono fun v _ => ?_)
  refine E.state_closed (C := fun v => v ∈ closure (Submodule.span ℂ S : Set E.module.V))
    isClosed_closure (fun x => subset_closure ?_) v
  rw [state_mem_span]
  refine add_mem (Submodule.subset_span (Or.inl ⟨_, rfl⟩)) (sum_mem fun z _ => ?_)
  exact Submodule.subset_span (Or.inr ⟨(z, x.2 z), rfl⟩)

theorem state_zero_mul (f : Unitization ℂ Q →₀ J) :
    E.state (0, f.mapDomain fun w => (0 : Unitization ℂ Q) * w) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero]; exact map_zero E.preData.embed
  | add f g hf hg => rw [Finsupp.mapDomain_add, state_snd_add, hf, hg, add_zero]
  | single z k =>
    rw [Finsupp.mapDomain_single, MulZeroClass.zero_mul, ← single_apply, map_zero, zero_apply]

def rep : A × Q →⋆ₙₐ[ℂ] E.module.adjointable where
  toFun c := ⟨E.op c.1 c.2, E.op (star c.1) (star (c.2 : Unitization ℂ Q)), E.op_adjoint _ _⟩
  map_zero' := Subtype.ext <| E.state_ext fun x => by
    change E.op 0 ((0 : Q) : Unitization ℂ Q) (E.state x) = 0
    rw [Unitization.inr_zero, op_state, opPre_apply, map_zero, zero_apply]
    exact E.state_zero_mul x.2
  map_add' c d := Subtype.ext <| E.state_ext fun x => by
    change E.op (c.1 + d.1) ((c.2 + d.2 : Q) : Unitization ℂ Q) (E.state x) =
      E.op c.1 c.2 (E.state x) + E.op d.1 d.2 (E.state x)
    rw [op_state, op_state, op_state, Unitization.inr_add, opPre_apply, opPre_apply,
      opPre_apply, ← state_add, Prod.mk_add_mk, map_add, add_apply]
    have h (f : Unitization ℂ Q →₀ J) (y y' : Unitization ℂ Q) (j : J) :
        E.state (j, f.mapDomain fun w => (y + y') * w) =
          E.state (j, (f.mapDomain fun w => y * w) + f.mapDomain fun w => y' * w) := by
      have h0 : E.state (0, f.mapDomain fun w => (y + y') * w) =
          E.state (0, (f.mapDomain fun w => y * w) + f.mapDomain fun w => y' * w) := by
        induction f using Finsupp.induction_linear with
        | zero => simp only [Finsupp.mapDomain_zero, add_zero]
        | add f g hf hg =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, state_snd_add,
            hf, hg, ← state_snd_add]
          exact congrArg (fun t => E.state (0, t)) (by abel)
        | single z k =>
          rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
            _root_.add_mul, state_single_add, state_snd_add]
      rw [state_split, h0, ← state_split]
    exact h _ _ _ _
  map_smul' r c := Subtype.ext <| E.state_ext fun x => by
    change E.op (r • c.1) ((r • c.2 : Q) : Unitization ℂ Q) (E.state x) =
      r • E.op c.1 c.2 (E.state x)
    rw [op_state, op_state, Unitization.inr_smul, opPre_apply, opPre_apply, ← state_smul,
      Prod.smul_mk, map_smul, smul_apply]
    have h0 (f : Unitization ℂ Q →₀ J) (y : Unitization ℂ Q) :
        E.state (0, f.mapDomain fun w => (r • y) * w) =
          E.state (0, r • f.mapDomain fun w => y * w) := by
      induction f using Finsupp.induction_linear with
      | zero => simp only [Finsupp.mapDomain_zero, smul_zero]
      | add f g hf hg =>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, smul_add, state_snd_add, state_snd_add,
          hf, hg]
      | single z k =>
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.smul_single,
          smul_mul_assoc, state_single_smul, state_single_smul_right]
    rw [state_split, h0, ← state_split]
  map_mul' c d := Subtype.ext <| E.state_ext fun x => by
    change E.op (c.1 * d.1) ((c.2 * d.2 : Q) : Unitization ℂ Q) (E.state x) =
      E.op c.1 c.2 (E.op d.1 d.2 (E.state x))
    rw [op_state, op_state, op_state, Unitization.inr_mul, opPre_apply, opPre_apply,
      opPre_apply, act_mul, ← Finsupp.mapDomain_comp]
    simp only [Function.comp_def, _root_.mul_assoc]
  map_star' c := Subtype.ext <| by
    change E.op (star c.1) ((star c.2 : Q) : Unitization ℂ Q) = _
    rw [Unitization.inr_star]
    exact ((E.module.isAdjoint_star ⟨E.op c.1 c.2, _, E.op_adjoint _ _⟩).unique
      (E.op_adjoint c.1 c.2)).symm

theorem rep_state (c : A × Q) (x : J × (Unitization ℂ Q →₀ J)) :
    (E.rep c).val (E.state x) = E.state (E.opPre c.1 c.2 x) := E.op_state _ _ x

theorem norm_rep_le (c : A × Q) : ‖(E.rep c).val‖ ≤ ‖c‖ :=
  (E.norm_op_le _ _).trans (max_le_max le_rfl (Unitization.norm_inr (𝕜 := ℂ) c.2).le)

theorem rep_incJ (c : A × Q) (j : J) : (E.rep c).val (E.incJ j) = E.incJ (E.act c.1 j) := by
  rw [incJ_apply, rep_state, opPre_apply, Finsupp.mapDomain_zero, incJ_apply]

theorem rep_incH (c : A × Q) (j : J) :
    (E.rep c).val (E.incH j) = E.single (c.2 : Unitization ℂ Q) j := by
  rw [incH_apply, rep_state, opPre_apply, map_zero, Finsupp.mapDomain_single, _root_.mul_one,
    single_apply]

theorem rep_ideal (j : J) :
    (E.rep (E.i j, 0)).val = E.incJ.comp ((ContinuousLinearMap.mul ℂ J j).comp E.adjJ) := by
  refine E.state_ext fun x => ?_
  change (E.rep (E.i j, 0)).val (E.state x) = E.incJ (j * E.adjJ (E.state x))
  rw [rep_state, adjJ_state, opPre_apply, Unitization.inr_zero, act_incl, incJ_apply,
    state_split, state_zero_mul, add_zero]

end Bost.KK.Excision.Core
