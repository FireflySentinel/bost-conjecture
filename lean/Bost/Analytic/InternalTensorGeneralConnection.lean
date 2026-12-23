module

public import Bost.Analytic.HilbertModuleCountableFrame
public import Bost.Analytic.InternalTensorInfiniteConnection

@[expose] public section

noncomputable section
open ContinuousLinearMap TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit M
local notation "J" => c.tensorCreation hunit M
local instance generalConnectionOrder : PartialOrder (N).adjointable := CStarAlgebra.spectralOrder _
local instance generalConnectionStarOrder : StarOrderedRing (N).adjointable := CStarAlgebra.spectralOrderedRing _


theorem exists_selfAdjointConnectionWith [SeparableSpace M.V] (F : (N).adjointable)
    (hF : IsSelfAdjoint F) (hNorm : ‖F‖ ≤ 1)
    (hComm : ∀ b : B, F.val*c.representation b-c.representation b*F.val ∈ (N).compactOperators) :
    ∃ G : (T).adjointable, IsSelfAdjoint G ∧
      ∀ x, G.val.comp ((J) x) - (show (N).V →L[ℂ] (T).V from (J) x).comp F.val ∈ (N).mixedCompactOperators (T) := by
  let P : (N).adjointable := (1/2 : ℝ) • (1+F)
  let Pℂ : (N).adjointable := (1/2 : ℂ) • (1+F)
  have hComplex : P = Pℂ := (RCLike.real_smul_eq_coe_smul (K := ℂ) (1/2 : ℝ) (1+F)).trans
    (by unfold Pℂ; norm_num)
  have hAlg (a : ℝ) (ha : a ≤ 1) : algebraMap ℝ (N).adjointable a ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa only [one_smul] using smul_le_smul_of_nonneg_right ha (zero_le_one : 0 ≤ (1 : (N).adjointable))
  have h₁ : F ≤ 1 := (hF.le_algebraMap_norm_self).trans (hAlg _ hNorm)
  have h₀ : -(1 : (N).adjointable) ≤ F := by
    have h := hF.neg.le_algebraMap_norm_self
    rw [norm_neg] at h
    exact neg_le.mp (h.trans (hAlg _ hNorm))
  have hPos : 0 ≤ P := by
    unfold P
    apply smul_nonneg (by norm_num)
    simpa only [sub_neg_eq_add,add_comm] using sub_nonneg.mpr h₀
  have hPos₁ : P ≤ 1 := by
    have h₀' : 1+F ≤ 1+1 := by simpa only [add_comm F 1] using add_le_add_left h₁ 1
    have h := smul_le_smul_of_nonneg_left h₀' (show (0 : ℝ) ≤ 1/2 by norm_num)
    change P ≤ (1/2 : ℝ) • (1+1) at h
    simpa only [smul_add,← add_smul,show (1/2 : ℝ)+1/2 = 1 by norm_num,one_smul] using h
  have hPval : P.val = (1/2 : ℂ) • (1+F.val) := by rw [hComplex] <;> rfl
  have hCompact (b : B) : P.val*c.representation b-c.representation b*P.val ∈ (N).compactOperators := by
    rw [hPval,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,← smul_sub]
    have h : c.representation b + F.val*c.representation b -
        (c.representation b + c.representation b*F.val) =
        F.val*c.representation b-c.representation b*F.val := by abel
    rw [h]
    exact (N).compactOperators.smul_mem _ (hComm b)
  obtain ⟨w,hOne,hW⟩ := M.exists_countableStrongFrame
  obtain ⟨H,hH,_,hConn⟩ := c.exists_connection_of_strongFrame hunit M P hCompact w hOne hW hPos hPos₁
  let G : (T).adjointable := (2 : ℂ) • H-1
  have hG : IsSelfAdjoint G := by
    show star G = G
    unfold G
    rw [star_sub,star_one,star_smul,hH.star_eq]
    simp
  refine ⟨G,hG,fun x => ?_⟩
  let Jx : (N).V →L[ℂ] (T).V := (J) x
  have hRecovery : F.val = (2 : ℂ) • P.val-1 := by
    rw [hPval,smul_smul,show (2 : ℂ)*(1/2 : ℂ) = 1 by norm_num,one_smul]
    abel
  have h : G.val.comp Jx-Jx.comp F.val =
      (2 : ℂ) • (H.val.comp Jx-Jx.comp P.val) := by
    change (((2 : ℂ) • H.val)-1).comp Jx-Jx.comp F.val = _
    simp only [hRecovery,sub_comp,comp_sub,smul_comp,comp_smul,ContinuousLinearMap.one_def,
      id_comp,comp_id,smul_sub]
    abel
  change G.val.comp Jx-Jx.comp F.val ∈ _
  rw [h]
  exact ((N).mixedCompactOperators (T)).smul_mem _ (hConn x)

theorem exists_selfAdjointConnection [SeparableSpace M.V] (hF : IsSelfAdjoint c.operator)
    (hNorm : ‖c.operator‖ ≤ 1) :
    ∃ G : (T).adjointable, IsSelfAdjoint G ∧
      ∀ x, G.val.comp ((J) x) - (show (N).V →L[ℂ] (T).V from (J) x).comp c.operator.val ∈ (N).mixedCompactOperators (T) :=
  c.exists_selfAdjointConnectionWith hunit M c.operator hF hNorm c.compact_commutator

theorem exists_selfAdjointConnectionOfBounded [SeparableSpace M.V] (F : (N).adjointable)
    (hF : IsSelfAdjoint F)
    (hComm : ∀ b : B, F.val*c.representation b-c.representation b*F.val ∈ (N).compactOperators) :
    ∃ G : (T).adjointable, IsSelfAdjoint G ∧
      ∀ x, G.val.comp ((J) x) - (show (N).V →L[ℂ] (T).V from (J) x).comp F.val ∈ (N).mixedCompactOperators (T) := by
  let r : ℝ := 1+‖F‖
  let s : ℂ := (r : ℂ)
  have hr : 0 < r := by unfold r; positivity
  have hs : s ≠ 0 := by
    intro hz
    have hr₀ : r=0 := Complex.ofReal_eq_zero.mp hz
    exact (ne_of_gt hr) hr₀
  have hstar : star s=s := Complex.conj_ofReal _
  let F₁ := s⁻¹ • F
  have hF₁ : IsSelfAdjoint F₁ := by
    show star (s⁻¹ • F)=s⁻¹ • F
    rw [star_smul,star_inv₀,hstar,hF.star_eq]
  have hNorm : ‖F₁‖ ≤ 1 := by
    change ‖s⁻¹ • F‖ ≤ 1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_mul_eq_div]
    exact (div_le_one hr).mpr ((le_add_of_nonneg_left zero_le_one : ‖F‖ ≤ 1+‖F‖))
  have hComm' (b : B) : F₁.val*c.representation b-c.representation b*F₁.val ∈ (N).compactOperators := by
    change (s⁻¹ • F.val)*c.representation b-c.representation b*(s⁻¹ • F.val) ∈ (N).compactOperators
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact (N).compactOperators.smul_mem _ (hComm b)
  obtain ⟨Q,hQ,hConn⟩ := c.exists_selfAdjointConnectionWith hunit M F₁ hF₁ hNorm hComm'
  refine ⟨s • Q,?_,fun x => ?_⟩
  · show star (s • Q)=s • Q
    rw [star_smul,hstar,hQ.star_eq]
  · let Jx : (N).V →L[ℂ] (T).V := (J) x
    have h : (s • Q).val.comp Jx-Jx.comp F.val=s • (Q.val.comp Jx-Jx.comp F₁.val) := by
      change (s • Q.val).comp Jx-Jx.comp F.val=s • (Q.val.comp Jx-Jx.comp (s⁻¹ • F.val))
      rw [smul_comp,comp_smul,smul_sub,smul_smul,mul_inv_cancel₀ hs,one_smul]
    rw [h]
    exact (N).mixedCompactOperators (T) |>.smul_mem _ (hConn x)

end Bost.Analytic.KasparovCycle
