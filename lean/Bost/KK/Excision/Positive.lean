module

public import Bost.Amenable.CompletelyPositiveLifting
public import Bost.Amenable.Asymptotic.UnitizationAction

@[expose] public noncomputable section

open Filter Topology CategoryTheory ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder ComplexStarModule

namespace Bost.KK.Excision

theorem tendsto_conj_approximateUnit {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (m : D) :
    Tendsto (fun e => e * m * e) (CStarAlgebra.approximateUnit D) (𝓝 m) := by
  have hu := CStarAlgebra.increasingApproximateUnit D
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto_mul_left m)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto_mul_right m)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using h1.add h2))
  filter_upwards [hu.eventually_norm] with e he
  have h : e * m * e - m = e * (m * e - m) + (e * m - m) := by
    rw [mul_sub, mul_assoc]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (one_mul _).le)

structure Core (J A Q : Type*) [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] where
  i : J →⋆ₙₐ[ℂ] A
  p : A →⋆ₙₐ[ℂ] Q
  lift : Q →L[ℂ] A
  injective : Function.Injective i
  exact : ∀ x, p x = 0 ↔ ∃ a, i a = x
  proj_lift : ∀ y, p (lift y) = y
  norm_lift : ∀ y, ‖lift y‖ ≤ ‖y‖
  positive : ∀ (n : ℕ) (y : Fin n → Q) (x : Fin n → A),
    ∃ z, ∑ a, ∑ b, star (x a) * lift (star (y a) * y b) * x b = star z * z

namespace Core

variable {J A Q : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] (E : Core J A Q)

theorem proj_incl (j : J) : E.p (E.i j) = 0 := (E.exact _).mpr ⟨j, rfl⟩

section Order

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder Q] [StarOrderedRing Q]

theorem lift_nonneg {q : Q} (hq : 0 ≤ q) : 0 ≤ E.lift q := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq
  have h (x : A) : 0 ≤ star x * E.lift (star y * y) * x := by
    obtain ⟨z, hz⟩ := E.positive 1 (fun _ => y) (fun _ => x)
    simp only [Finset.univ_unique, Finset.sum_singleton] at hz
    rw [hz]
    exact star_mul_self_nonneg z
  have hu := CStarAlgebra.increasingApproximateUnit A
  refine ge_of_tendsto (tendsto_conj_approximateUnit (E.lift (star y * y))) ?_
  filter_upwards [hu.eventually_star_eq] with e he
  simpa only [he] using h e

end Order

theorem lift_selfAdjoint {q : Q} (hq : IsSelfAdjoint q) : IsSelfAdjoint (E.lift q) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder Q := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing _
  rw [← CFC.posPart_sub_negPart q hq, map_sub]
  exact (IsSelfAdjoint.of_nonneg (E.lift_nonneg (CFC.posPart_nonneg q))).sub
    (IsSelfAdjoint.of_nonneg (E.lift_nonneg (CFC.negPart_nonneg q)))

theorem lift_star (q : Q) : E.lift (star q) = star (E.lift q) := by
  have hr := E.lift_selfAdjoint (ℜ q).property
  have hi := E.lift_selfAdjoint (ℑ q).property
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart q]
  conv_rhs => rw [← realPart_add_I_smul_imaginaryPart q]
  rw [star_add, star_smul, (ℜ q).property.star_eq, (ℑ q).property.star_eq, map_add, map_add,
    map_smul, map_smul, star_add, star_smul, hr.star_eq, hi.star_eq]

theorem i_norm (j : J) : ‖E.i j‖ = ‖j‖ := NonUnitalStarAlgHom.norm_map E.i E.injective j

def down (x : A) (hx : E.p x = 0) : J :=
  ((E.exact x).mp hx).choose

theorem i_down (x : A) (hx : E.p x = 0) : E.i (E.down x hx) = x :=
  ((E.exact x).mp hx).choose_spec

def actFun (a : A) (j : J) : J :=
  E.down (a * E.i j) (by rw [map_mul, E.proj_incl, mul_zero])

theorem i_actFun (a : A) (j : J) :
    E.i (E.actFun a j) = a * E.i j := E.i_down _ _

def act : A →L[ℂ] J →L[ℂ] J :=
  (LinearMap.mk₂ ℂ E.actFun
    (fun a b j => E.injective (by simp only [map_add, i_actFun, add_mul]))
    (fun c a j => E.injective (by simp only [map_smul, i_actFun, smul_mul_assoc]))
    (fun a j k => E.injective (by simp only [map_add, i_actFun, mul_add]))
    (fun c a j => E.injective (by simp only [map_smul, i_actFun, mul_smul_comm]))).mkContinuous₂ 1
    fun a j => by
      change ‖E.actFun a j‖ ≤ 1 * ‖a‖ * ‖j‖
      rw [one_mul, ← E.i_norm, i_actFun, ← E.i_norm j]
      exact norm_mul_le _ _

theorem i_act (a : A) (j : J) : E.i (E.act a j) = a * E.i j :=
  E.i_actFun a j

theorem act_mul (a b : A) (j : J) :
    E.act (a * b) j = E.act a (E.act b j) :=
  E.injective (by simp only [i_act, mul_assoc])

theorem act_right (a : A) (j k : J) : E.act a (j * k) = E.act a j * k :=
  E.injective (by simp only [i_act, map_mul, mul_assoc])

theorem star_act (a : A) (j k : J) :
    star (E.act a j) * k = star j * E.act (star a) k :=
  E.injective (by simp only [i_act, map_mul, map_star, star_mul, mul_assoc])

theorem act_incl (j k : J) : E.act (E.i j) k = j * k :=
  E.injective (by simp only [i_act, map_mul])

def mult : Unitization ℂ Q →ₗ[ℂ] (J →L[ℂ] J) where
  toFun z := z.fst • ContinuousLinearMap.id ℂ J + E.act (E.lift z.snd)
  map_add' z w := by
    simp only [Unitization.fst_add, Unitization.snd_add, map_add, add_smul]
    abel
  map_smul' c z := by
    simp only [Unitization.fst_smul, Unitization.snd_smul, map_smul, RingHom.id_apply,
      smul_add, smul_assoc]

theorem mult_apply (z : Unitization ℂ Q) (j : J) :
    E.mult z j = z.fst • j + E.act (E.lift z.snd) j := rfl

theorem mult_one (j : J) : E.mult 1 j = j := by
  rw [mult_apply, Unitization.fst_one, Unitization.snd_one, map_zero, map_zero, one_smul,
    zero_apply, add_zero]

theorem mult_inr (q : Q) (j : J) :
    E.mult q j = E.act (E.lift q) j := by
  rw [mult_apply, Unitization.fst_inr, Unitization.snd_inr, zero_smul, zero_add]

theorem mult_right (z : Unitization ℂ Q) (j k : J) :
    E.mult z (j * k) = E.mult z j * k := by
  rw [mult_apply, mult_apply, act_right, add_mul, smul_mul_assoc]

theorem star_mult (z : Unitization ℂ Q) (j k : J) :
    star (E.mult z j) * k = star j * E.mult (star z) k := by
  rw [mult_apply, mult_apply, star_add, star_smul, add_mul, mul_add, star_act,
    Unitization.fst_star, Unitization.snd_star, lift_star, smul_mul_assoc, mul_smul_comm]

theorem mult_positive [PartialOrder J] [StarOrderedRing J] {ι : Type*} [Fintype ι] (z : ι → Unitization ℂ Q)
    (k : ι → J) :
    0 ≤ ∑ a, ∑ b, star (k a) * E.mult (star (z a) * z b) (k b) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder Q := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing _
  apply Bost.Amenable.HigsonKasparov.Lifting.nonneg_of_map_nonneg E.i E.injective
  let n (a b : ι) : Q := (star (z a) * z b).snd
  let l (a : ι) : ℂ := (z a).fst
  let m (a : ι) : A := E.i (k a)
  let c : A := ∑ b, l b • m b
  have hsum2 (x : A) : star c * x * c =
      ∑ a, ∑ b, (star (l a) * l b) • (star (m a) * x * m b) := by
    simp only [c, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hc : star c * c = ∑ a, ∑ b, (star (l a) * l b) • (star (m a) * m b) := by
    simp only [c, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hT : E.i (∑ a, ∑ b, star (k a) * E.mult (star (z a) * z b) (k b)) =
      star c * c + ∑ a, ∑ b, star (m a) * E.lift (n a b) * m b := by
    rw [hc, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_star, mult_apply, map_add, map_smul, i_act, mul_add, mul_smul_comm,
      ← mul_assoc, Unitization.fst_mul, Unitization.fst_star]
  rw [hT]
  have hu := CStarAlgebra.increasingApproximateUnit Q
  let err (e : Q) : A :=
    ∑ a, ∑ b, star (m a) * E.lift (n a b - e * n a b * e) * m b
  have herr : Tendsto err (CStarAlgebra.approximateUnit Q) (𝓝 0) := by
    have h (a b : ι) : Tendsto (fun e => star (m a) * E.lift (n a b - e * n a b * e) * m b)
        (CStarAlgebra.approximateUnit Q) (𝓝 0) := by
      have h1 : Tendsto (fun e => n a b - e * n a b * e)
          (CStarAlgebra.approximateUnit Q) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := n a b)).sub (tendsto_conj_approximateUnit (n a b))
      have h2 := (E.lift.continuous.tendsto 0).comp h1
      rw [map_zero] at h2
      simpa using (h2.const_mul (star (m a))).mul_const (m b)
    have h2 := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) =>
      tendsto_finsetSum Finset.univ fun b (_ : b ∈ Finset.univ) => h a b
    simp only [Finset.sum_const_zero] at h2
    exact h2
  refine le_of_tendsto herr ?_
  filter_upwards [hu.eventually_star_eq, hu.eventually_norm] with e hs hn
  let Y (a : ι) : Q := l a • e + (z a).snd * e
  have hY (a b : ι) : star (Y a) * Y b = (star (l a) * l b) • (e * e) + e * n a b * e := by
    have hn' : n a b = star (l a) • (z b).snd + l b • star (z a).snd + star (z a).snd * (z b).snd := by
      simp only [n, l, Unitization.snd_mul, Unitization.fst_star, Unitization.snd_star]
    simp only [Y, hn', star_add, star_smul, star_mul, hs, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc, smul_add]
    rw [mul_comm (l b) (star (l a))]
    abel
  have hS : 0 ≤ ∑ a, ∑ b, star (m a) * E.lift (star (Y a) * Y b) * m b := by
    let f := (Fintype.equivFin ι).symm
    obtain ⟨w, hw⟩ := E.positive _ (fun a => Y (f a)) (fun a => m (f a))
    have he : (∑ a, ∑ b, star (m (f a)) * E.lift (star (Y (f a)) * Y (f b)) * m (f b)) =
        ∑ a, ∑ b, star (m a) * E.lift (star (Y a) * Y b) * m b :=
      Fintype.sum_equiv f _ _ fun a => Fintype.sum_equiv f _ _ fun b => rfl
    rw [← he, hw]
    exact star_mul_self_nonneg w
  have hee : 0 ≤ e * e := by simpa only [hs] using star_mul_self_nonneg e
  have hsa : 0 ≤ E.lift (e * e) := E.lift_nonneg hee
  have hle : star c * E.lift (e * e) * c ≤ star c * c := by
    refine (CStarAlgebra.star_left_conjugate_le_norm_smul (a := c) (b := E.lift (e * e))
      (IsSelfAdjoint.of_nonneg hsa)).trans ?_
    have h1 : ‖E.lift (e * e)‖ ≤ 1 :=
      (E.norm_lift _).trans ((norm_mul_le _ _).trans ((mul_le_mul hn hn (norm_nonneg _) zero_le_one).trans (one_mul _).le))
    calc ‖E.lift (e * e)‖ • (star c * c) ≤ (1 : ℝ) • (star c * c) :=
          smul_le_smul_of_nonneg_right h1 (star_mul_self_nonneg c)
      _ = star c * c := one_smul _ _
  have hsum : (∑ a, ∑ b, star (m a) * E.lift (star (Y a) * Y b) * m b) =
      star c * E.lift (e * e) * c + ∑ a, ∑ b, star (m a) * E.lift (e * n a b * e) * m b := by
    have h1 := hsum2 (E.lift (e * e))
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hY, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have he : err e = (∑ a, ∑ b, star (m a) * E.lift (n a b) * m b) -
      ∑ a, ∑ b, star (m a) * E.lift (e * n a b * e) * m b := by
    simp only [err, map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [← sub_nonneg]
  have hfin : star c * c + (∑ a, ∑ b, star (m a) * E.lift (n a b) * m b) - err e =
      (∑ a, ∑ b, star (m a) * E.lift (star (Y a) * Y b) * m b) +
        (star c * c - star c * E.lift (e * e) * c) := by
    rw [he, hsum]
    abel
  rw [hfin]
  exact add_nonneg hS (sub_nonneg.mpr hle)

end Core

end Bost.KK.Excision
