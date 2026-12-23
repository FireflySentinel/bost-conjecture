module

public import Bost.Amenable.HigsonKasparovProposition58Section
public import Bost.Amenable.HigsonKasparovProposition58Core
public import Bost.Amenable.HigsonKasparovProposition58Intertwine
public import Bost.Amenable.HigsonKasparovProposition58Zero

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

theorem norm_conj_sub_conj_le {E E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (R : F ≃ₗᵢ[ℂ] F)
    (S : E ≃ₗᵢ[ℂ] F) (U : E' ≃ₗᵢ[ℂ] F) (K : E ≃ₗᵢ[ℂ] E') (T : E →L[ℂ] E) (M N : E' →L[ℂ] E')
    (hW : ∀ z,R (S z)=U (K z)) (hK : ∀ z,M (K z)=K (T z)) :
    ‖R.conjStarAlgEquiv (S.conjStarAlgEquiv T)-U.conjStarAlgEquiv N‖ ≤ ‖M-N‖ := by
  have h₁ : R.conjStarAlgEquiv (S.conjStarAlgEquiv T)=U.conjStarAlgEquiv M := by
    refine ContinuousLinearMap.ext fun φ => ?_
    refine Exists.elim (U.surjective φ) fun z hz => ?_
    refine Exists.elim (K.surjective z) fun w hw => ?_
    subst hz hw
    have h₂ : R.symm (U (K w))=S w := by
      rw [← hW,LinearIsometryEquiv.symm_apply_apply]
    change R (S (T (S.symm (R.symm (U (K w))))))=U (M (U.symm (U (K w))))
    rw [h₂,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,hW,hK]
  rw [h₁,← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le U.conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom _

theorem norm_apply_sub_le_norm_sub {α V : Type*} [TopologicalSpace α] [SeminormedAddCommGroup V]
    (f g : C₀(α,V)) (s : α) : ‖f s-g s‖ ≤ ‖f-g‖ := by
  have h := (f-g).toBCF.norm_coe_le_norm s
  rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h

theorem basicSection_value {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)
    (P : FiniteAffineStage H) (x : stageCore P) (a : Time) (s : ℝ) :
    (basicSection h P x).2 a s=(stageUnitary P (positiveTime a)).conjStarAlgEquiv
      (stageSpectral h P (positiveTime a) (stagePositive P a x.val) s) := rfl

theorem exists_move {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Type*} [Group G] {h : CompactWeight H}
    {A : AffineData H G} (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) (x : stageCore P) :
    ∃ y : stageCore (finiteAffineMove A g P),
      hilbertAlgebraAction A g (basicSection h P x).1=
        (basicSection h (finiteAffineMove A g P) y).1 ∧
      ∃ b : Time → ℝ,Tendsto b zeroFilter (𝓝 0) ∧ ∀ (a : Time) (s : ℝ),
        ‖(fockRep A a g).conjStarAlgEquiv ((basicSection h P x).2 a s)-
          (basicSection h (finiteAffineMove A g P) y).2 a s‖ ≤ b a := by
  let Q := finiteAffineMove A g P
  refine Exists.elim (exists_moved_section (A:=A) g P x) fun x' h₀ => ?_
  have hz := h₀.1
  have hrel := h₀.2
  have hx' := moved_mem_stageCore (A:=A) g P x x' (hrel endTime)
  refine ⟨⟨x',hx'⟩,?_,_,tendsto_movedSpectral hA g P x',fun a s => ?_⟩
  · exact move_zero g P x ⟨x',hx'⟩ hz
  refine le_of_eq_of_le (congrArg norm (congrArg₂ (fun u v => (fockRep A a g).conjStarAlgEquiv u-v)
    (basicSection_value h P x a s) (basicSection_value h Q ⟨x',hx'⟩ a s))) ?_
  refine (norm_conj_sub_conj_le (fockRep A a g) (stageUnitary P (positiveTime a))
    (stageUnitary Q (positiveTime a)) (stageMoveUnitary A g P (positiveTime a))
    (stageSpectral h P (positiveTime a) (stagePositive P a x.val) s)
    (movedSpectral hA g P a (stagePositive Q a x') s)
    (stageSpectral h Q (positiveTime a) (stagePositive Q a x') s)
    (fun z => affineAction_stageUnitary g P (positiveTime a) z)
    (fun z => movedSpectral_intertwines hA g P x.val x' a s (hrel a) z)).trans ?_
  exact norm_apply_sub_le_norm_sub _ _ s

end Bost.Amenable.HigsonKasparov
