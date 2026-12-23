module

public import Bost.Analytic.KasparovCompactIdeal
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)


local notation "D" => M.adjointable
local notation "J" => M.compactIdeal

local instance monotoneCompactOrder : PartialOrder D := CStarAlgebra.spectralOrder D
local instance monotoneCompactStarOrderedRing : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D

private theorem sqrtOneSub_sub_one_mem {e : D} (he : e ∈ J) (he₁ : e ≤ 1) :
    CFC.sqrt (1-e) - 1 ∈ J := by
  let s := CFC.sqrt (1-e)
  have hs₀ : 0 ≤ s := CFC.sqrt_nonneg _
  have hs₂ : s*s = 1-e := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr he₁)
  have hpos : IsStrictlyPositive (1+s) :=
    IsStrictlyPositive.of_le isStrictlyPositive_one (le_add_of_nonneg_right hs₀)
  obtain ⟨u,hu⟩ := hpos.isUnit
  have hₘ : (u : D) * (s-1) = -e := by
    rw [hu]
    calc
      _ = s*s-1 := by noncomm_ring
      _ = _ := by rw [hs₂]; abel
  have h : (↑u⁻¹ : D) * ((u : D) * (s-1)) ∈ J :=
    (M.compactIdeal).mul_mem_left _ _ (hₘ.symm ▸ (M.compactIdeal).neg_mem he)
  exact (by simpa only [← mul_assoc, Units.inv_mul, one_mul] using h)

private theorem norm_mul_le_of_bound {x y : D} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem quasicentral_commutator_identity (a b s v : D) (hV : 1-v=s*(1-a)*s) :
    b*v-v*b = -(((b*s-s*b)*(1-a))*s - (s*(b*a-a*b))*s + s*((1-a)*(b*s-s*b))) := by
  have he : b*v-v*b= -(b*(1-v)-(1-v)*b) := by noncomm_ring
  rw [he,hV]
  noncomm_ring

theorem exists_quasicentralCompactContraction_above (e : D) (he : e.val ∈ M.compactOperators)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (F W : Finset D)
    (hW : ∀ w ∈ W, w.val ∈ M.compactOperators) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : D, v.val ∈ M.compactOperators ∧ e ≤ v ∧ v ≤ 1 ∧
      (∀ w ∈ W, ‖w-v*w‖ ≤ ε) ∧ (∀ a ∈ F, ‖a*v-v*a‖ < ε) := by
  classical
  let s := CFC.sqrt (1-e)
  let δ := ε/4
  let k (a : D) := a*s-s*a
  have heJ : e ∈ J := (M.mem_compactIdeal e).mpr he
  have hs : 0 ≤ s := CFC.sqrt_nonneg _
  have h₁ : ‖(1 : D)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hs₁ : ‖s‖ ≤ 1 := by
    rw [CFC.norm_sqrt _ (sub_nonneg.mpr he₁)]
    exact Real.sqrt_le_one.mpr ((CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_self _ he₀)
      (sub_nonneg.mpr he₁)).trans h₁)
  have hs₂ : s*s = 1-e := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr he₁)
  have hsJ : s-1 ∈ J := M.sqrtOneSub_sub_one_mem heJ he₁
  have hk (a : D) : k a ∈ J := by
    have ht : k a = a*(s-1)-(s-1)*a := by unfold k; noncomm_ring
    exact ht.symm ▸ (M.compactIdeal).sub_mem ((M.compactIdeal).mul_mem_left _ _ hsJ) ((M.compactIdeal).mul_mem_right _ _ hsJ)
  let W' := W.image (s * ·) ∪ F.image k ∪ F.image (star ∘ k)
  have hW' : ∀ w ∈ W', w.val ∈ M.compactOperators := by
    intro w hw
    apply (M.mem_compactIdeal w).mp
    rcases Finset.mem_union.mp hw with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
        exact (M.compactIdeal).mul_mem_left _ _ ((M.mem_compactIdeal d).mpr (hW d hd))
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
        exact hk d
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      exact M.compactClosedStarIdeal.star_mem (hk d)
  obtain ⟨a,ha,ha₀,ha₁,hApprox,hComm⟩ := M.exists_quasicentralCompactContraction F W' hW'
    (show 0 < δ by unfold δ; positivity)
  let v := e+s*a*s
  have hV : 1-v = s*(1-a)*s := by
    change 1-(e+s*a*s) = _
    rw [show s*(1-a)*s = s*s-s*a*s by noncomm_ring, hs₂]
    abel
  have hvJ : v ∈ J :=
    (M.compactIdeal).add_mem heJ ((M.compactIdeal).mul_mem_right _ _ ((M.compactIdeal).mul_mem_left _ _ ((M.mem_compactIdeal a).mpr ha)))
  have hApproxLeft (x : D) (hx : x ∈ W') : ‖(1-a)*x‖ ≤ δ := by
    rw [sub_mul, one_mul]
    exact hApprox x hx
  refine ⟨v, (M.mem_compactIdeal v).mp hvJ, le_add_of_nonneg_right (conjugate_nonneg_of_nonneg ha₀ hs),
    sub_nonneg.mp (hV.symm ▸ conjugate_nonneg_of_nonneg (sub_nonneg.mpr ha₁) hs), ?_, ?_⟩
  · intro w hw
    have h : s*w ∈ W' := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
    rw [show w-v*w = (1-v)*w by noncomm_ring, hV, mul_assoc, mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hApproxLeft _ h) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hs₁ (div_nonneg hε.le (by norm_num))).trans (by linarith)))
  · intro b hb
    have h₁ : k b ∈ W' := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
    have h₂ : star (k b) ∈ W' := Finset.mem_union_right _ (Finset.mem_image_of_mem (star ∘ k) hb)
    have hleft : ‖(1-a)*k b‖ ≤ δ := hApproxLeft _ h₁
    have hright : ‖k b*(1-a)‖ ≤ δ := by
      rw [← norm_star, star_mul, star_sub, star_one, (IsSelfAdjoint.of_nonneg ha₀).star_eq]
      exact hApproxLeft _ h₂
    have hB : b*v-v*b = -((k b*(1-a))*s - (s*(b*a-a*b))*s + s*((1-a)*k b)) :=
      M.quasicentral_commutator_identity a b s v hV
    rw [hB,norm_neg]
    have h₃ : ‖(k b*(1-a))*s‖ ≤ δ :=
      (M.norm_mul_le_of_bound hright hs₁).trans_eq (mul_one _)
    have h₄ : ‖(s*(b*a-a*b))*s‖ ≤ δ := by
      have h := M.norm_mul_le_of_bound hs₁ (hComm b hb).le
      rw [one_mul] at h
      exact (M.norm_mul_le_of_bound h hs₁).trans_eq (mul_one _)
    have h₅ : ‖s*((1-a)*k b)‖ ≤ δ :=
      (M.norm_mul_le_of_bound hs₁ hleft).trans_eq (one_mul _)
    have hδ : δ + δ + δ < ε := by unfold δ; linarith
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h₃ h₄)) h₅)).trans_lt hδ

theorem exists_monotoneQuasicentralCompactSequenceOn (F W : ℕ → Finset D) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hW : ∀ n x, x ∈ W n → x.val ∈ M.compactOperators) :
    ∃ u : ℕ → D, u 0 = 0 ∧ Monotone u ∧
      (∀ n, (u n).val ∈ M.compactOperators ∧ 0 ≤ u n ∧ u n ≤ 1) ∧
      (∀ n x, x ∈ W n → ‖x-u (n+1)*x‖ ≤ δ n) ∧
      (∀ n x, x ∈ F n → ‖x*u (n+1)-u (n+1)*x‖ < δ n) := by
  classical
  let V := {x : D // x.val ∈ M.compactOperators ∧ 0 ≤ x ∧ x ≤ 1}
  have hNext (n : ℕ) (x : V) :
      ∃ y : V, x.val ≤ y.val ∧
        (∀ z ∈ W n, ‖z-y.val*z‖ ≤ δ n) ∧ (∀ z ∈ F n, ‖z*y.val-y.val*z‖ < δ n) := by
    obtain ⟨y,hy,h₀,h₁,h₂,h₃⟩ :=
      M.exists_quasicentralCompactContraction_above x.val x.property.1 x.property.2.1 x.property.2.2
        (F n) (W n) (hW n) (hδ n)
    exact ⟨⟨y,hy,x.property.2.1.trans h₀,h₁⟩, h₀,h₂,h₃⟩
  let next (n : ℕ) (x : V) := (hNext n x).choose
  let uV : ℕ → V := Nat.rec ⟨0, M.compactOperators.zero_mem, le_rfl, zero_le_one⟩ next
  let u (n : ℕ) := (uV n).val
  have hStep (n : ℕ) := (hNext n (uV n)).choose_spec
  exact ⟨u,rfl,monotone_nat_of_le_succ (fun n => (hStep n).1), fun n => (uV n).property,
    fun n => (hStep n).2.1, fun n => (hStep n).2.2⟩

theorem exists_monotoneQuasicentralCompactSequence (a w : ℕ → D)
    (hw : ∀ n, (w n).val ∈ M.compactOperators) :
    ∃ u : ℕ → D, u 0 = 0 ∧ Monotone u ∧
      (∀ n, (u n).val ∈ M.compactOperators ∧ 0 ≤ u n ∧ u n ≤ 1) ∧
      (∀ n j, j ≤ n → ‖w j-u (n+1)*w j‖ ≤ 1/(n+1)) ∧
      (∀ n j, j ≤ n → ‖a j*u (n+1)-u (n+1)*a j‖ < 1/(n+1)) := by
  classical
  let F (n : ℕ) := (Finset.range (n+1)).image a
  let W (n : ℕ) := (Finset.range (n+1)).image w
  let δ (n : ℕ) : ℝ := 1/(n+1)
  have hW (n) : ∀ x ∈ W n, x.val ∈ M.compactOperators := by
    rintro _ hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hw j
  obtain ⟨u,hz,hM,hu,hApprox,hComm⟩ :=
    M.exists_monotoneQuasicentralCompactSequenceOn F W δ (fun n => by unfold δ; positivity) hW
  refine ⟨u,hz,hM,hu,?_⟩
  exact ⟨fun n j hj => hApprox n _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩),
    fun n j hj => hComm n _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)⟩

end Bost.Analytic.HilbertModule
