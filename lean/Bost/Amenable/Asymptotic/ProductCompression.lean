module

public import Bost.Amenable.Asymptotic.CompressionHom
public import Bost.Amenable.Asymptotic.WindingAngle
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

@[expose] public section

noncomputable section
open Set Filter Topology Real
open scoped ComplexOrder

namespace Bost.Asymptotic

variable {Q : Type*} [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

theorem compression_facts (m p : Q) (hm : 0 ≤ m) (hmn : ‖m‖ ≤ 1) (hmp : Commute m p)
    (hp : m * (p * p - p) = 0) (hps : m * (star p - p) = 0) :
    IsSelfAdjoint (m * p) ∧ 0 ≤ m * p ∧ ‖m * p‖ ≤ 1 ∧ m * p * (m * p) = m * (m * p) ∧
      cfc productPhase m * p = cfc productPhase (m * p) := by
  have msa : IsSelfAdjoint m := .of_nonneg hm
  have : IsStarNormal m := msa.isStarNormal
  obtain ⟨ψ, hψ⟩ := exists_compressionHom m p msa hmp hp hps
  let mE : NonUnitalStarAlgebra.elemental ℂ m := ⟨m, NonUnitalStarAlgebra.elemental.self_mem ℂ m⟩
  have hψm : ψ mE = m * p := (hψ mE).1
  have hXsa : IsSelfAdjoint (m * p) := by
    rw [← hψm]
    exact (show IsSelfAdjoint mE from Subtype.ext msa).map ψ
  have hX0 : 0 ≤ m * p := by
    have hs : CFC.sqrt m ∈ NonUnitalStarAlgebra.elemental ℂ m := by
      rw [CFC.sqrt_eq_real_sqrt m hm, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
        cfc_real_eq_complex Real.sqrt msa]
      rw [← cfcₙ_eq_cfc (R := ℂ) (f := fun w : ℂ => (Real.sqrt w.re : ℂ))
        (hf0 := by simp)]
      exact cfcₙ_mem_elemental _ m
    let sE : NonUnitalStarAlgebra.elemental ℂ m := ⟨CFC.sqrt m, hs⟩
    have hss : star sE * sE = mE := Subtype.ext (by
      change star (CFC.sqrt m) * CFC.sqrt m = m
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg m)).star_eq, CFC.sqrt_mul_sqrt_self m hm])
    rw [← hψm, ← hss, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hXn1 : ‖m * p‖ ≤ 1 := by
    rw [← hψm]
    exact (NonUnitalStarAlgHom.norm_apply_le ψ mE).trans hmn
  have hXm : m * p * (m * p) = m * (m * p) := by
    have h := map_mul ψ mE mE
    rw [hψm, (hψ _).1] at h
    change m * m * p = m * p * (m * p) at h
    rw [← h, mul_assoc]
  refine ⟨hXsa, hX0, hXn1, hXm, ?_⟩
  have : IsStarNormal mE := ⟨Subtype.ext (show Commute (star m) m from
    ‹IsStarNormal m›.star_comm_self)⟩
  have hXn : IsStarNormal (ψ mE) := by
    rw [hψm]
    exact hXsa.isStarNormal
  have hψc : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le ψ x).trans_eq (one_mul _).symm
  have hκc := continuous_productPhase
  have hκ0 : productPhase 0 = 0 :=
    (productPhase_of_mem 0 le_rfl zero_le_one).trans phaseQuotient_zero
  have e1 : ψ (cfcₙ productPhase mE) = cfcₙ productPhase (ψ mE) :=
    NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) ψ productPhase mE hκc.continuousOn hκ0 hψc inferInstance
      hXn
  let ι := NonUnitalStarSubalgebraClass.subtype (NonUnitalStarAlgebra.elemental ℂ m)
  have e2 : ι (cfcₙ productPhase mE) = cfcₙ productPhase (ι mE) :=
    NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) ι productPhase mE hκc.continuousOn hκ0
      continuous_subtype_val inferInstance ‹IsStarNormal m›
  have e3 : ((cfcₙ productPhase mE : NonUnitalStarAlgebra.elemental ℂ m) : Q) =
      cfc productPhase m := by
    refine Eq.trans e2 ?_
    change cfcₙ productPhase m = cfc productPhase m
    rw [cfcₙ_eq_cfc (hf := hκc.continuousOn) (hf0 := hκ0)]
  rw [← e3, ← (hψ (cfcₙ productPhase mE)).1, e1, hψm,
    cfcₙ_eq_cfc (hf := hκc.continuousOn) (hf0 := hκ0)]

end Bost.Asymptotic
