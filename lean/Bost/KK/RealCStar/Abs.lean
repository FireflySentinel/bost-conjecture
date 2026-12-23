module

public import Bost.KK.RealCStar.Basic

@[expose] public section

noncomputable section
open Filter Topology

namespace Bost.KK.RealCStar

section Unital

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [CStarRing R]
  [StarModule ℝ R] [CompleteSpace R] [NormOneClass R] [Nontrivial R]

theorem Pos.conj_commute (hR : SpecReal R) {a : R} (ha : Pos a) {d : R} (hd : IsSelfAdjoint d)
    (hda : Commute d a) : Pos (d * a * d) := by
  obtain ⟨s, hs, hss, hcomm⟩ := ha.sqrt hR
  have hds := hcomm d hda
  have hsa : IsSelfAdjoint (d * s) := by
    rw [IsSelfAdjoint, star_mul, hs.1.star_eq, hd.star_eq, hds.eq]
  have he : d * a * d = (d * s) * (d * s) := by
    rw [← hss, ← mul_assoc, mul_assoc (d * s) s d, hds.symm.eq]
  rw [he]
  exact pos_mul_self hR hsa

theorem Pos.eq_of_sq_eq_of_commute (hR : SpecReal R) {a b : R} (ha : Pos a) (hb : Pos b)
    (hcomm : Commute a b) (hsq : a * a = b * b) : a = b := by
  let d := a - b
  have hd : IsSelfAdjoint d := ha.1.sub hb.1
  have h₀ : d * (a + b) = 0 := by dsimp [d]; rw [sub_mul, mul_add, mul_add, hsq, hcomm.eq]; abel
  have h₁ : d * a * d + d * b * d = 0 := by
    rw [← add_mul, ← mul_add, h₀, zero_mul]
  have hda : Commute d a := (Commute.refl a).sub_left hcomm.symm
  have hdb : Commute d b := hcomm.sub_left (Commute.refl b)
  have ha' := ha.conj_commute hR hd hda
  have hb' := hb.conj_commute hR hd hdb
  have hnorm : ‖d * a * d‖ ≤ 0 := by
    have h := ha'.norm_le hR (by
      have : -(d * a * d) = d * b * d := (eq_neg_of_add_eq_zero_right h₁).symm
      rw [zero_sub, this]
      exact hb' : Pos ((0 : R) - d * a * d))
    simpa using h
  have h₂ : d * a * d = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  have h₃ : d * b * d = 0 := by simpa [h₂] using h₁
  have h₄ : d * d * d = 0 := by
    change d * (a - b) * d = 0
    rw [mul_sub d a b, sub_mul (d*a) (d*b) d, h₂, h₃, sub_self]
  have h₅ : (d * d) * (d * d) = 0 := by rw [← mul_assoc, h₄, zero_mul]
  have h₆ : ‖d * d‖ * ‖d * d‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, (isSelfAdjoint_mul_self hd).star_eq, h₅, norm_zero]
  have h₇ : d * d = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp h₆)
  have h₈ : ‖d‖ * ‖d‖ = 0 := by rw [← CStarRing.norm_star_mul_self, hd.star_eq, h₇, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp h₈))

theorem Pos.eq_of_sq_eq (hR : SpecReal R) {a b : R} (ha : Pos a) (hb : Pos b)
    (hsq : a * a = b * b) : a = b := by
  obtain ⟨s, hs, hss, hcomm⟩ := (pos_mul_self hR ha.1).sqrt hR
  have h₁ : Commute a s := hcomm a ((Commute.refl a).mul_right (Commute.refl a))
  have h₂ : Commute b s := hcomm b (by rw [hsq]; exact (Commute.refl b).mul_right (Commute.refl b))
  exact (ha.eq_of_sq_eq_of_commute hR hs h₁ hss.symm).trans
    (hb.eq_of_sq_eq_of_commute hR hs h₂ (hsq.symm.trans hss.symm)).symm

theorem pos_add_self_of_pos_sq (hR : SpecReal R) {a s : R} (ha : IsSelfAdjoint a) (hs : Pos s) (hsa : Commute s a)
    (hss : s * s = a * a) : Pos (s + a) := by
  apply pos_of_isUnit (hs.1.add ha)
  intro c hc
  have h : (algebraMap ℝ R c + (s + a)) * (algebraMap ℝ R c + (s - a)) =
      algebraMap ℝ R c * (algebraMap ℝ R c + s + s) := by
    simp only [mul_add, add_mul, mul_sub, hss]
    rw [hsa.eq, (Algebra.commute_algebraMap_left c s).eq, (Algebra.commute_algebraMap_left c a).eq]
    abel
  have hpos : Pos (s + s) := hs.add hR hs
  have h' : IsUnit (algebraMap ℝ R c + s + s) := by rw [add_assoc]; exact hpos.isUnit_algebraMap_add hc
  have hu : IsUnit (algebraMap ℝ R c) := (isUnit_iff_ne_zero.mpr hc.ne').map _
  have hcomm : Commute (algebraMap ℝ R c + (s + a)) (algebraMap ℝ R c + (s - a)) := by
    apply Commute.add_left
    · exact Algebra.commute_algebraMap_left _ _
    · apply Commute.add_right
      · exact (Algebra.commute_algebraMap_left _ _).symm
      · exact ((Commute.refl s).sub_right hsa).add_left (hsa.symm.sub_right (Commute.refl a))
  exact (hcomm.isUnit_mul_iff.mp (h.symm ▸ hu.mul h')).1

theorem Pos.sqrt_formula (hR : SpecReal R) {a s : R} (ha : Pos a) (hs : Pos s)
    (hss : s * s = a) {c : ℝ} (hc : 0 < c) (hn : ‖a‖ ≤ c) :
    s = Real.sqrt c • (1 - sqrtLim (c⁻¹ • (algebraMap ℝ R c - a))) := by
  let x := c⁻¹ • (algebraMap ℝ R c - a)
  have hx : ‖x‖ ≤ 1 := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact ha.norm_sub_le hR hn
  have hxs : IsSelfAdjoint x :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all c)).sub ha.1)
  have h1x : 1 - x = c⁻¹ • a := by
    dsimp [x]
    rw [smul_sub, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc.ne', map_one, sub_sub_cancel]
  let t := Real.sqrt c • (1 - sqrtLim x)
  have htsa : IsSelfAdjoint t :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((IsSelfAdjoint.one R).sub (isSelfAdjoint_sqrtLim hx hxs))
  have hpos : Pos t := by
    apply pos_of_norm_sub_le htsa (c := Real.sqrt c)
    dsimp [t]
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, sub_sub_cancel, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg c)]
    exact (mul_le_mul_of_nonneg_left (norm_sqrtLim_le hx) (Real.sqrt_nonneg c)).trans_eq (mul_one _)
  have htt : t * t = a := by
    dsimp [t]
    rw [smul_mul_smul_comm, one_sub_sqrtLim_mul_self hx, h1x, Real.mul_self_sqrt hc.le, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  exact hs.eq_of_sq_eq hR hpos (hss.trans htt.symm)

theorem Pos.sqrt_sub_mem (hR : SpecReal R) (K : Submodule ℝ R) (hK : IsClosed (K : Set R))
    (hleft : ∀ r k : R, k ∈ K → r * k ∈ K)
    (hright : ∀ r k : R, k ∈ K → k * r ∈ K)
    {a b : R} (ha : Pos a) (hb : Pos b) (hab : a * a - b * b ∈ K) : a - b ∈ K := by
  let c := ‖a * a‖ + ‖b * b‖ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hca : ‖a * a‖ ≤ c := by dsimp [c]; linarith [norm_nonneg (b*b)]
  have hcb : ‖b * b‖ ≤ c := by dsimp [c]; linarith [norm_nonneg (a*a)]
  let x := c⁻¹ • (algebraMap ℝ R c - a*a)
  let y := c⁻¹ • (algebraMap ℝ R c - b*b)
  have hx : ‖x‖ ≤ 1 := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact (pos_mul_self hR ha.1).norm_sub_le hR hca
  have hy : ‖y‖ ≤ 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact (pos_mul_self hR hb.1).norm_sub_le hR hcb
  have hxy : x - y ∈ K := by
    dsimp [x,y]
    rw [← smul_sub, sub_sub_sub_cancel_left]
    exact K.smul_mem _ (by simpa only [neg_sub] using K.neg_mem hab)
  have hseq : ∀ n, sqrtSeq x n - sqrtSeq y n ∈ K := by
    intro n
    induction n with
    | zero => simp [sqrtSeq]
    | succ n hn =>
      rw [sqrtSeq, sqrtSeq, ← smul_sub]
      apply K.smul_mem
      have he : x + sqrtSeq x n * sqrtSeq x n - (y + sqrtSeq y n * sqrtSeq y n) =
          (x-y) + sqrtSeq x n * (sqrtSeq x n-sqrtSeq y n) +
            (sqrtSeq x n-sqrtSeq y n) * sqrtSeq y n := by noncomm_ring
      rw [he]
      exact K.add_mem (K.add_mem hxy (hleft _ _ hn)) (hright _ _ hn)
  have hlim : sqrtLim x - sqrtLim y ∈ K := hK.mem_of_tendsto
    ((tendsto_sqrtSeq hx).sub (tendsto_sqrtSeq hy)) (Eventually.of_forall hseq)
  have ea : a = Real.sqrt c • (1 - sqrtLim x) := (pos_mul_self hR ha.1).sqrt_formula hR ha rfl hc hca
  have eb : b = Real.sqrt c • (1 - sqrtLim y) := (pos_mul_self hR hb.1).sqrt_formula hR hb rfl hc hcb
  rw [ea, eb, ← smul_sub, sub_sub_sub_cancel_left]
  exact K.smul_mem _ (by simpa only [neg_sub] using K.neg_mem hlim)

end Unital

section Nonunital

open Bost.Statement

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

theorem exists_pos_abs_of_real (hA : IsCStar ℝ A) {a : A} (ha : IsSelfAdjoint a) :
    ∃ s : A, IsPos s ∧ s*s = a*a ∧ Commute s a ∧ IsPos (s + a) := by
  let U := Unitization ℝ A
  have hR := specReal_unitization hA
  let a' : U := a
  have ha' : IsSelfAdjoint a' := isSelfAdjoint_inr ha
  obtain ⟨s, hs, hss, hcomm⟩ := (pos_mul_self hR ha').sqrt hR
  have hfst : s.fst = 0 := by
    have h := congrArg (fun x : U => x.fst) hss
    change s.fst * s.fst = 0 * 0 at h
    exact mul_self_eq_zero.mp (by simpa only [zero_mul] using h)
  have hs' : s = (s.snd : U) := by ext <;> simp [hfst]
  have hc : Commute s a' := (hcomm a' ((Commute.refl a').mul_right (Commute.refl a'))).symm
  refine ⟨s.snd, ?_, ?_, ?_, ?_⟩
  · rw [isPos_iff_pos hA, ← hs']
    exact hs
  · apply Unitization.inr_injective (R := ℝ)
    rw [Unitization.inr_mul, Unitization.inr_mul, ← hs']
    exact hss
  · apply Unitization.inr_injective (R := ℝ)
    rw [Unitization.inr_mul, Unitization.inr_mul, ← hs']
    exact hc.eq
  · rw [isPos_iff_pos hA, Unitization.inr_add, ← hs']
    exact pos_add_self_of_pos_sq hR ha' hs hc hss

theorem IsPos.sqrt_sub_mem_of_real (hA : IsCStar ℝ A) (K : Submodule ℝ A) (hK : IsClosed (K : Set A))
    (hleft : ∀ r k : A, k ∈ K → r*k ∈ K) (hright : ∀ r k : A, k ∈ K → k*r ∈ K)
    {a b : A} (ha : IsPos a) (hb : IsPos b) (hab : a*a-b*b ∈ K) : a-b ∈ K := by
  let U := Unitization ℝ A
  let L : Submodule ℝ U :=
    { carrier := {x | x.fst = 0 ∧ x.snd ∈ K}
      add_mem' := by
        intro x y hx hy
        change x.fst = 0 ∧ x.snd ∈ K at hx
        change y.fst = 0 ∧ y.snd ∈ K at hy
        exact ⟨by rw [Unitization.fst_add, hx.1, hy.1, add_zero], K.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨rfl, K.zero_mem⟩
      smul_mem' := by
        intro c x hx
        change x.fst = 0 ∧ x.snd ∈ K at hx
        exact ⟨by change c * x.fst = 0; rw [hx.1,mul_zero], K.smul_mem c hx.2⟩ }
  have hL : IsClosed (L : Set U) :=
    (isClosed_eq Unitization.continuous_fst continuous_const).inter (hK.preimage Unitization.continuous_snd)
  have hl (r k : U) (hk : k ∈ L) : r*k ∈ L := by
    change k.fst = 0 ∧ k.snd ∈ K at hk
    refine ⟨by change r.fst * k.fst = 0; rw [hk.1, mul_zero], ?_⟩
    change r.fst • k.snd + k.fst • r.snd + r.snd * k.snd ∈ K
    rw [hk.1, zero_smul, add_zero]
    exact K.add_mem (K.smul_mem _ hk.2) (hleft _ _ hk.2)
  have hr (r k : U) (hk : k ∈ L) : k*r ∈ L := by
    change k.fst = 0 ∧ k.snd ∈ K at hk
    refine ⟨by change k.fst * r.fst = 0; rw [hk.1, zero_mul], ?_⟩
    change k.fst • r.snd + r.fst • k.snd + k.snd * r.snd ∈ K
    rw [hk.1, zero_smul, zero_add]
    exact K.add_mem (K.smul_mem _ hk.2) (hright _ _ hk.2)
  have hab' : (a : U)*(a : U)-(b : U)*(b : U) ∈ L := by
    rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub]
    exact ⟨rfl, hab⟩
  have h := ((isPos_iff_pos hA).mp ha).sqrt_sub_mem (specReal_unitization hA)
    L hL hl hr ((isPos_iff_pos hA).mp hb) hab'
  rw [← Unitization.inr_sub] at h
  exact h.2

end Nonunital

section Field

open Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]

theorem exists_pos_abs (hA : IsCStar 𝕜 A) {a : A} (ha : IsSelfAdjoint a) :
    ∃ s : A, IsPos s ∧ s*s = a*a ∧ Commute s a ∧ IsPos (s + a) := by
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
  have : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ A A := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ A A := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ A := starModule_real (𝕜 := 𝕜)
  exact exists_pos_abs_of_real (isCStar_real hA) ha

theorem IsPos.sqrt_sub_mem (hA : IsCStar 𝕜 A) (K : Submodule 𝕜 A) (hK : IsClosed (K : Set A))
    (hleft : ∀ r k : A, k ∈ K → r*k ∈ K) (hright : ∀ r k : A, k ∈ K → k*r ∈ K)
    {a b : A} (ha : IsPos a) (hb : IsPos b) (hab : a*a-b*b ∈ K) : a-b ∈ K := by
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
  have : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ A A := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ A A := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ A := starModule_real (𝕜 := 𝕜)
  exact ha.sqrt_sub_mem_of_real (isCStar_real hA) (K.restrictScalars ℝ) hK hleft hright hb hab

end Field

end Bost.KK.RealCStar
