module

public import Bost.KK.RealCStar.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public noncomputable section
open Filter
open scoped Topology NNReal ENNReal

namespace Bost.KK.RealCStar

structure ClosedStarIdeal (D : Type*) [Ring D] [StarRing D] [TopologicalSpace D] where
  ideal : TwoSidedIdeal D
  star_mem {x : D} : x ∈ ideal → star x ∈ ideal
  isClosed : IsClosed (ideal : Set D)

namespace ClosedStarIdeal

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [CStarRing D]
  [StarModule ℝ D] [CompleteSpace D] (J : ClosedStarIdeal D)

abbrev Quotient := J.ideal.ringCon.Quotient

def quotientMap : D →ₐ[ℝ] J.Quotient := J.ideal.ringCon.mkₐ ℝ

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma quotientMap_surjective : Function.Surjective J.quotientMap :=
  J.ideal.ringCon.mkₐ_surjective (α := ℝ)

omit [NormedAlgebra ℝ D] [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma rel_star (u v : D) (h : J.ideal.ringCon u v) :
    J.ideal.ringCon (star u) (star v) := by
  rw [TwoSidedIdeal.rel_iff] at h ⊢
  simpa only [star_sub] using J.star_mem h

instance quotientStar : Star (J.Quotient) where
  star := Quotient.map' star (J.rel_star)

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma quotientMap_star (u : D) :
    J.quotientMap (star u) = star (J.quotientMap u) := rfl

instance quotientStarRing : StarRing (J.Quotient) where
  star_involutive x := by
    obtain ⟨u,rfl⟩ := J.quotientMap_surjective x
    rw [← J.quotientMap_star,← J.quotientMap_star,star_star]
  star_mul x y := by
    obtain ⟨u,rfl⟩ := J.quotientMap_surjective x
    obtain ⟨v,rfl⟩ := J.quotientMap_surjective y
    rw [← map_mul,← J.quotientMap_star,star_mul,map_mul,
      J.quotientMap_star,J.quotientMap_star]
  star_add x y := by
    obtain ⟨u,rfl⟩ := J.quotientMap_surjective x
    obtain ⟨v,rfl⟩ := J.quotientMap_surjective y
    rw [← map_add,← J.quotientMap_star,star_add,map_add,
      J.quotientMap_star,J.quotientMap_star]

instance quotientStarModule : StarModule ℝ (J.Quotient) where
  star_smul c x := by
    obtain ⟨u,rfl⟩ := J.quotientMap_surjective x
    rw [← _root_.map_smul,← J.quotientMap_star,star_smul,_root_.map_smul,J.quotientMap_star]

def quotientStarHom : D →⋆ₐ[ℝ] J.Quotient :=
  { J.quotientMap with map_star' := J.quotientMap_star }

abbrev idealSubmodule : Submodule ℝ (D) :=
  (J.quotientMap).toLinearMap.ker

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma idealSubmodule_coe :
    (J.idealSubmodule : Set (D)) =
      (J.ideal : Set (D)) := by
  ext u
  change J.quotientMap u = 0 ↔ u ∈ J.ideal
  change (J.ideal).ringCon.mk' u = (J.ideal).ringCon.mk' 0 ↔ _
  exact Quotient.eq

instance idealSubmodule_closed : IsClosed (J.idealSubmodule : Set (D)) := by
  rw [J.idealSubmodule_coe]
  exact J.isClosed

def quotientLinearEquiv :
    (D ⧸ J.idealSubmodule) ≃ₗ[ℝ] J.Quotient :=
  (J.quotientMap).toLinearMap.quotKerEquivOfSurjective (J.quotientMap_surjective)

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma quotientLinearEquiv_mk (u : D) :
    J.quotientLinearEquiv (Submodule.Quotient.mk u) = J.quotientMap u := rfl

instance quotientNormedAddCommGroup : NormedAddCommGroup (J.Quotient) :=
  NormedAddCommGroup.induced _ _ (J.quotientLinearEquiv).symm
    (J.quotientLinearEquiv).symm.injective

instance quotientNormedSpace : NormedSpace ℝ (J.Quotient) :=
  NormedSpace.induced ℝ _ _ (J.quotientLinearEquiv).symm

def quotientNormEquiv : J.Quotient ≃ₗᵢ[ℝ]
    (D ⧸ J.idealSubmodule) where
  __ := (J.quotientLinearEquiv).symm
  norm_map' _ := rfl

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma quotientMap_norm_le (u : D) :
    ‖J.quotientMap u‖ ≤ ‖u‖ := by
  change ‖(J.quotientLinearEquiv).symm (J.quotientMap u)‖ ≤ ‖u‖
  rw [← J.quotientLinearEquiv_mk, LinearEquiv.symm_apply_apply]
  exact Submodule.Quotient.norm_mk_le _ u

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma quotient_norm_lt_rep (x : J.Quotient) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : D, J.quotientMap u = x ∧ ‖u‖ < ‖x‖+ε := by
  obtain ⟨u,hu,hun⟩ := Submodule.Quotient.norm_mk_lt ((J.quotientLinearEquiv).symm x) hε
  refine ⟨u,?_,hun⟩
  apply (J.quotientLinearEquiv).symm.injective
  rw [← J.quotientLinearEquiv_mk,LinearEquiv.symm_apply_apply,hu]

instance quotientCompleteSpace : CompleteSpace (J.Quotient) :=
  (J.quotientNormEquiv).toIsometryEquiv.completeSpace_iff.mpr inferInstance

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma quotient_norm_mul_le (x y : J.Quotient) : ‖x*y‖ ≤ ‖x‖*‖y‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hc := ((Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).tendsto_iff
    Metric.nhds_basis_ball).mp (continuous_mul.tendsto (‖x‖,‖y‖)) ε hε
  simp only [Set.mem_prod,Metric.mem_ball,and_imp,Prod.forall,Prod.exists] at hc
  obtain ⟨δ,η,⟨hδ,hη⟩,h⟩ := hc
  obtain ⟨u,rfl,hu⟩ := J.quotient_norm_lt_rep x hδ
  obtain ⟨v,rfl,hv⟩ := J.quotient_norm_lt_rep y hη
  simp only [Real.dist_eq,abs_sub_lt_iff] at h
  specialize h ‖u‖ ‖v‖ ⟨by linarith,by linarith [J.quotientMap_norm_le u]⟩
    ⟨by linarith,by linarith [J.quotientMap_norm_le v]⟩
  calc
    _ = ‖J.quotientMap (u*v)‖ := by rw [map_mul]
    _ ≤ ‖u*v‖ := J.quotientMap_norm_le _
    _ ≤ ‖u‖*‖v‖ := norm_mul_le _ _
    _ ≤ _ := by linarith [h.2]

instance quotientNormedRing : NormedRing (J.Quotient) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := J.quotient_norm_mul_le

instance quotientNormedAlgebra : NormedAlgebra ℝ (J.Quotient) where
  norm_smul_le := norm_smul_le

omit [StarModule ℝ D] [CompleteSpace D] in
lemma quotient_norm_star (x : J.Quotient) : ‖star x‖ = ‖x‖ := by
  have hle (y : J.Quotient) : ‖star y‖ ≤ ‖y‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨u,rfl,hu⟩ := J.quotient_norm_lt_rep y hε
    rw [← J.quotientMap_star]
    exact (J.quotientMap_norm_le (star u)).trans (by simpa only [norm_star] using hu.le)
  exact le_antisymm (hle x) (by simpa only [star_star] using hle (star x))

instance quotientNormedStarGroup : NormedStarGroup (J.Quotient) where
  norm_star_le x := (J.quotient_norm_star x).le

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
lemma quotientStarHom_continuous : Continuous (J.quotientStarHom) := by
  exact (J.quotientMap).toLinearMap.mkContinuous 1
    (fun u => by simpa using J.quotientMap_norm_le u) |>.continuous

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
@[simp] theorem quotientStarHom_eq_zero {u : D} : J.quotientStarHom u = 0 ↔ u ∈ J.ideal := by
  change J.quotientMap u = 0 ↔ u ∈ J.ideal
  change J.ideal.ringCon.mk' u = J.ideal.ringCon.mk' 0 ↔ _
  exact Quotient.eq

variable [Nontrivial D] [Fact (∀ s : D, ∀ c : ℝ, 0 < c → IsUnit (algebraMap ℝ D c + star s*s))]

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] [Nontrivial D] in
theorem unitPositive (s : D) (c : ℝ) (hc : 0 < c) :
    IsUnit (algebraMap ℝ D c + star s*s) := (Fact.out : ∀ s : D, ∀ c : ℝ, 0 < c → IsUnit (algebraMap ℝ D c + star s*s)) s c hc

omit [CStarRing D] [CompleteSpace D] [Nontrivial D] in
theorem specReal : SpecReal D := by
  apply specReal_of Set.univ
  · intro h hh
    exact ⟨0,h,Set.mem_univ _,hh,by simp⟩
  · intro g _ s c
    exact Set.mem_univ _
  · intro g _ hg c hc
    simpa [hg.star_eq] using unitPositive g c hc

theorem exists_ideal_contraction {w : D} (hw : w ∈ J.ideal)
    {ε : ℝ} (hε : 0 < ε) : ∃ e : D, e ∈ J.ideal ∧ IsSelfAdjoint e ∧
      ‖1-e‖ ≤ 1 ∧ ‖w*(1-e)‖ < ε := by
  let H := star w*w
  let δ := ε^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hH : Pos H := pos_of_isUnit (IsSelfAdjoint.star_mul_self w) (fun c hc => unitPositive w c hc)
  have hR : SpecReal D := specReal
  obtain ⟨u,hu,hHu,hn⟩ := hH.exists_inv_approx hR hδ
  have huH : u*H = 1-δ • u := by
    have h := congrArg star hHu
    simpa only [star_mul,star_sub,star_one,star_smul,star_trivial,hH.1.star_eq,hu.star_eq] using h
  have hcomm : Commute u H := huH.trans hHu.symm
  let e := H*u
  have he : e ∈ J.ideal := J.ideal.mul_mem_right _ _ (J.ideal.mul_mem_left _ _ hw)
  have hesa : IsSelfAdjoint e := by
    rw [IsSelfAdjoint,show e = H*u from rfl,star_mul,hu.star_eq,hH.1.star_eq,hcomm.eq]
  have hposu : Pos u := by
    obtain ⟨s,hs,hss,hc⟩ := hH.sqrt hR
    have hsu := hc u hcomm
    have hsa : IsSelfAdjoint (s*u) := by rw [IsSelfAdjoint,star_mul,hu.star_eq,hs.1.star_eq,hsu.eq]
    have hsq : (s*u)*(s*u) = u*H*u := by rw [← hss,← mul_assoc u s s,hsu.eq]; noncomm_ring
    have heq : u = δ • (u*u) + u*H*u := by
      rw [mul_assoc,hHu,mul_sub,mul_one,mul_smul_comm]; abel
    rw [heq,← hsq]
    exact ((pos_mul_self hR hu).smul hR hδ.le).add hR (pos_mul_self hR hsa)
  obtain ⟨s,hs,hss,hc⟩ := hposu.sqrt hR
  have hHS : Commute H s := hc H hcomm.symm
  have hHs : Pos (H*u) := by
    obtain ⟨v,hv,hvv,hvC⟩ := hH.sqrt hR
    have hvs := hvC s hHS.symm
    have hsa : IsSelfAdjoint (v*s) := by rw [IsSelfAdjoint,star_mul,hv.1.star_eq,hs.1.star_eq,hvs.eq]
    have hsq : (v*s)*(v*s) = H*u := by
      rw [← hvv,← hss]
      calc v*s*(v*s) = v*(s*v)*s := by noncomm_ring
        _ = v*v*(s*s) := by rw [hvs.eq]; noncomm_ring
    exact hsq ▸ pos_mul_self hR hsa
  have heq : 1-e = δ • u := by dsimp [e]; rw [hHu,sub_sub_cancel]
  have hdU : Pos (δ • u) := hposu.smul hR hδ.le
  have hcomp : Pos (1-δ • u) := by rw [← hHu]; exact hHs
  have huNorm : ‖δ • u‖ ≤ 1 := by simpa using hdU.norm_le hR hcomp
  have hsqNorm : ‖w*(1-e)‖^2 ≤ δ/4 := by
    rw [heq,mul_smul_comm,norm_smul,Real.norm_of_nonneg hδ.le,mul_pow,pow_two ‖w*u‖,
      ← CStarRing.norm_star_mul_self,star_mul,hu.star_eq]
    have hEq : u*star w*(w*u) = u*H*u := by dsimp [H]; noncomm_ring
    rw [hEq]
    calc δ^2 * ‖u*H*u‖ ≤ δ^2 * (1 / (4*δ)) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = δ/4 := by field_simp
  refine ⟨e,he,hesa,heq ▸ huNorm,?_⟩
  have ht : δ/4 < ε^2 := by dsimp [δ]; nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp (hsqNorm.trans_lt ht)
lemma quotient_norm_square_le (x : J.Quotient) :
    ‖x‖*‖x‖ ≤ ‖star x*x‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u,rfl⟩ := J.quotientMap_surjective x
  obtain ⟨v,hv,hvn⟩ := J.quotient_norm_lt_rep
    (star (J.quotientMap u)*J.quotientMap u) (half_pos hε)
  let w := star u*u-v
  have hw : w ∈ J.ideal := by
    change (J.ideal).ringCon w 0
    apply Quotient.exact
    change J.quotientMap w = J.quotientMap 0
    simp only [w,map_sub,map_mul,J.quotientMap_star,hv,sub_self]
    exact (_root_.map_zero (J.quotientMap)).symm
  obtain ⟨e,he,hestar,hen,hwe⟩ := J.exists_ideal_contraction hw (half_pos hε)
  have heq : J.quotientMap e = 0 := Quotient.sound he
  have hmap : J.quotientMap (u*(1-e)) = J.quotientMap u := by
    simp [map_mul,map_sub,heq]
  have hun := J.quotientMap_norm_le (u*(1-e))
  rw [hmap] at hun
  have hidentity : star (u*(1-e))*(u*(1-e)) =
      (1-e)*v*(1-e)+(1-e)*(w*(1-e)) := by
    simp only [star_mul,star_sub,star_one,hestar.star_eq,w]
    noncomm_ring
  have hterm1 : ‖(1-e)*v*(1-e)‖ ≤ ‖v‖ := by
    calc
      _ ≤ ‖1-e‖*‖v‖*‖1-e‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1*‖v‖*1 := by gcongr
      _ = ‖v‖ := by ring
  have hterm2 : ‖(1-e)*(w*(1-e))‖ < ε/2 := by
    calc
      _ ≤ ‖1-e‖*‖w*(1-e)‖ := norm_mul_le _ _
      _ ≤ 1*‖w*(1-e)‖ := by gcongr
      _ < ε/2 := by simpa using hwe
  calc
    _ ≤ ‖u*(1-e)‖*‖u*(1-e)‖ := mul_self_le_mul_self (norm_nonneg _) hun
    _ = ‖star (u*(1-e))*(u*(1-e))‖ := (CStarRing.norm_star_mul_self (x := u*(1-e))).symm
    _ ≤ ‖(1-e)*v*(1-e)‖+‖(1-e)*(w*(1-e))‖ := by rw [hidentity]; exact norm_add_le _ _
    _ ≤ ‖star (J.quotientMap u)*J.quotientMap u‖+ε := by linarith

instance quotientCStarRing : CStarRing J.Quotient where
  norm_mul_self_le := J.quotient_norm_square_le

omit [CStarRing D] [StarModule ℝ D] [CompleteSpace D] in
omit [Nontrivial D] in
theorem quotientUnitPositive (s : J.Quotient) (c : ℝ) (hc : 0 < c) :
    IsUnit (algebraMap ℝ J.Quotient c + star s*s) := by
  obtain ⟨s,rfl⟩ := J.quotientMap_surjective s
  simpa only [map_add,map_mul,J.quotientMap_star,AlgHomClass.commutes] using
    (unitPositive s c hc).map J.quotientMap

end ClosedStarIdeal

end Bost.KK.RealCStar
