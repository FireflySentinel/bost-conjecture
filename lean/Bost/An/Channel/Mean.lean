import Bost.An.Channel.Pair

/-! # Linear scores and integration of finite families of labels -/
open MeasureTheory
noncomputable section
namespace Bost.An.Ch
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N ε : ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

structure Family (H : Type) [Group H] where
  U : Finset H
  P : ℝ → H →₀ ℝ
  supp : ∀ u, (P u).support ⊆ U
  prob : ∀ u, IsProb (P u)
  meas : ∀ h, Measurable fun u => P u h

namespace Family
variable (F : Family H)

theorem eval {G : (H →₀ ℝ) → ℝ} (hg : Sm G) : Measurable fun t => G (F.P t) := by
  have hm : Measurable (fun t => fun h : F.U => F.P t h) := Measurable.of_eval (fun h : F.U => F.meas h)
  have hh := (hg F.U).continuous.measurable.comp hm
  simpa only [Function.comp_def,emb_restrict (F.supp _)] using hh

theorem coord (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : H) :
    Integrable (fun t => F.P t h) μ := by
  refine (integrable_const (1:ℝ)).mono' (F.meas h).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg ((F.prob t).1 h)]
  by_cases he : F.P t h = 0
  · simp [he]
  exact (Finset.single_le_sum (f := fun g => F.P t g) (fun g _ => (F.prob t).1 g)
    (Finsupp.mem_support_iff.mpr he)).trans (F.prob t).2.le

theorem scoreMean (L : WordLen H) (a : ℝ) (x : H) {Q : H →₀ ℝ}
    (hq : ∀ h, Q h = ∫ t, F.P t h ∂μ) :
    Integrable (fun t => score L a (F.P t) x) μ ∧
      ∫ t, score L a (F.P t) x ∂μ = score L a Q x := by
  have hs : Q.support ⊆ F.U := by
    intro h hh
    by_contra he
    exact (Finsupp.mem_support_iff.mp hh) (by
      rw [hq]
      simp [show ∀ t, F.P t h = 0 from fun t => Classical.byContradiction fun h' =>
        he (F.supp t (Finsupp.mem_support_iff.mpr h'))])
  let G := fun h => tent a (L.len (h⁻¹*x))
  have he (t) : score L a (F.P t) x = ∑ h ∈ F.U, F.P t h * G h := lin_eq_sum G (F.supp t)
  have hi (h) (_ : h ∈ F.U) := (F.coord μ h).mul_const (G h)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,score_eq,lin_eq_sum _ hs]
  simp_rw [integral_mul_const,hq]
  rfl

theorem phiInt (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : WordLen H) (hr : 1 ≤ r) :
    Integrable (fun t => phi L r (F.P t)) μ := by
  let : Countable H := countable_of_wordLen L
  have hm : Measurable fun t => qmax L r (F.P t) :=
    Measurable.iSup (fun y => F.eval (Sm_score (L := L) (r := r) y))
  refine (integrable_const (1:ℝ)).mono' (measurable_const.max (hm.sub measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (phi_nonneg _)]
  exact phi_le_one (by exact_mod_cast hr) (F.prob _)

end Family
namespace Summary
variable (S : Summary L r r' N ε m) (F : Family H)

theorem bounded (P : H →₀ ℝ) (l : Lab L r m) : S.Y P l ≤ 1 := by
  classical
  rcases l with ⟨x,_|w⟩
  · simpa [Y] using S.amass P {x}
  · have hd : S.D P x ≤ 1 := by simpa using S.dmass P {x}
    exact (mul_le_mul_of_nonneg_right hd (S.wpos P x w).le).trans (by
      rw [one_mul]
      exact (Finset.single_le_sum (f := fun q => S.W x q P) (fun q _ => (S.wpos P x q).le)
        (Finset.mem_univ w)).trans (S.wsum P x).le)

theorem intY (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : Lab L r m) :
    Integrable (fun t => S.Y (F.P t) l) μ := by
  refine (integrable_const (1:ℝ)).mono' (F.eval (S.sm l)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (S.nn _ _)]
  exact S.bounded _ _

theorem intPair (μ : Measure ℝ) [IsProbabilityMeasure μ] (U : Finset H)
    (ht : ∀ t, ∀ x ∉ U, S.A (F.P t) x = 0 ∧ S.D (F.P t) x = 0) :
    Integrable (fun t => pair S.K (S.Y (F.P t)) (S.Y (F.P t))) μ := by
  simp_rw [S.pair_eq (S.outside (ht _)),pred,Finset.mul_sum]
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun w _ => ?_
  exact ((S.intY F μ (z,some w)).const_mul (S.testK x z w)).bdd_mul
    (F.eval (S.sm (x,none))).aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (S.nn _ _)]; exact S.bounded _ _)

def meanY (μ : Measure ℝ) (l : Lab L r m) := ∫ t, S.Y (F.P t) l ∂μ

theorem predMean (μ : Measure ℝ) [IsProbabilityMeasure μ] (U : Finset H) (x : H) :
    Integrable (fun t => S.pred U (S.Y (F.P t)) x) μ ∧
      ∫ t, S.pred U (S.Y (F.P t)) x ∂μ = S.pred U (S.meanY F μ) x := by
  have hi (z : H) (w : Tests.Word L r m) := (S.intY F μ (z,some w)).const_mul (S.testK x z w)
  have hh (z : H) (_ : z ∈ U) := integrable_finsetSum Finset.univ (fun w _ => hi z w)
  refine ⟨integrable_finsetSum _ hh,?_⟩
  unfold pred
  rw [integral_finsetSum _ hh]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ (fun w _ => hi z w)]
  simp [integral_const_mul,meanY]

end Summary
end Bost.An.Ch
