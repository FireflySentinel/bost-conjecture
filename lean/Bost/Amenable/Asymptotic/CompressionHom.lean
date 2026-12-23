module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

variable {Q : Type*} [CStarAlgebra Q]

theorem exists_compressionHom (m p : Q) (hm : IsSelfAdjoint m) (hmp : Commute m p)
    (hp : m * (p * p - p) = 0) (hps : m * (star p - p) = 0) :
    ∃ ψ : NonUnitalStarAlgebra.elemental ℂ m →⋆ₙₐ[ℂ] Q,
      ∀ a, ψ a = (a : Q) * p ∧ Commute (a : Q) p := by
  let S : NonUnitalStarSubalgebra ℂ Q :=
    { carrier := {a | Commute a p ∧ Commute a (star p) ∧ a * star p = a * p ∧ a * (p * p) = a * p}
      add_mem' := fun {a b} ha hb =>
        ⟨ha.1.add_left hb.1, ha.2.1.add_left hb.2.1, by rw [add_mul, add_mul, ha.2.2.1, hb.2.2.1],
          by rw [add_mul, add_mul, ha.2.2.2, hb.2.2.2]⟩
      zero_mem' := ⟨Commute.zero_left _, Commute.zero_left _, by rw [zero_mul, zero_mul],
        by rw [zero_mul, zero_mul]⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨ha.1.mul_left hb.1, ha.2.1.mul_left hb.2.1, by rw [mul_assoc, mul_assoc, hb.2.2.1],
          by rw [mul_assoc, mul_assoc, hb.2.2.2]⟩
      smul_mem' := fun c a ha =>
        ⟨ha.1.smul_left c, ha.2.1.smul_left c, by rw [smul_mul_assoc, smul_mul_assoc, ha.2.2.1],
          by rw [smul_mul_assoc, smul_mul_assoc, ha.2.2.2]⟩
      star_mem' := fun {a} ha => by
        have h1 : Commute (star a) p := by
          have h := ha.2.1.star_star
          rwa [star_star] at h
        have h2 : Commute (star a) (star p) := ha.1.star_star
        have h3 : star a * p = star (a * p) := by
          rw [← ha.2.2.1, star_mul, star_star, h1.eq]
        have h4 : star a * star p = star a * p := by
          rw [h3, star_mul, h2.eq]
        refine ⟨h1, h2, h4, ?_⟩
        have h5 : a * (star p * star p) = a * p := by
          rw [← mul_assoc, ha.2.2.1, ha.1.eq, mul_assoc, ha.2.2.1, ← mul_assoc, ← ha.1.eq,
            mul_assoc, ha.2.2.2]
        have h6 : star a * (p * p) = star (a * (star p * star p)) := by
          rw [star_mul, star_mul, star_star, (h1.mul_right h1).eq]
        rw [h6, h5, ← h3] }
  have hSc : IsClosed (S : Set Q) := by
    have h : (S : Set Q) = {a | a * p = p * a} ∩ {a | a * star p = star p * a} ∩
        {a | a * star p = a * p} ∩ {a | a * (p * p) = a * p} := by
      ext a
      simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
      exact Iff.rfl
    rw [h]
    exact (((isClosed_eq (continuous_mul_const _) (continuous_const_mul _)).inter
      (isClosed_eq (continuous_mul_const _) (continuous_const_mul _))).inter
      (isClosed_eq (continuous_mul_const _) (continuous_mul_const _))).inter
      (isClosed_eq (continuous_mul_const _) (continuous_mul_const _))
  have hmS : m ∈ S := by
    have h1 : Commute m (star p) := by
      have h := hmp.star_star
      rwa [hm.star_eq] at h
    refine ⟨hmp, h1, ?_, ?_⟩
    · rw [mul_sub, sub_eq_zero] at hps
      exact hps
    · rw [mul_sub, sub_eq_zero] at hp
      exact hp
  have hle : NonUnitalStarAlgebra.elemental ℂ m ≤ S :=
    NonUnitalStarAlgebra.elemental.le_of_mem hSc hmS
  refine ⟨{ toFun := fun a => (a : Q) * p
            map_smul' := fun c a => smul_mul_assoc c (a : Q) p
            map_zero' := zero_mul p
            map_add' := fun a b => add_mul (a : Q) (b : Q) p
            map_mul' := fun a b => by
              have hb := hle b.property
              change (a : Q) * (b : Q) * p = (a : Q) * p * ((b : Q) * p)
              rw [mul_assoc (a : Q) p, ← mul_assoc p, ← hb.1.eq, mul_assoc (b : Q), hb.2.2.2,
                ← mul_assoc]
            map_star' := fun a => by
              have ha := hle a.property
              change star (a : Q) * p = star ((a : Q) * p)
              have h1 : Commute (star (a : Q)) p := by
                have h := ha.2.1.star_star
                rwa [star_star] at h
              have e := congrArg star ha.2.2.1
              rw [star_mul, star_star, star_mul] at e
              rw [star_mul, ← e]
              exact h1.eq }, fun a => ?_⟩
  exact ⟨rfl, (hle a.property).1⟩

end Bost.Asymptotic
