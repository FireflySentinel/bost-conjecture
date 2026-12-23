module

public import Bost.KK.RealCStar.API
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [CStarRing D]
  [StarModule ℝ D] [CompleteSpace D] [Nontrivial D] [NormOneClass D]
  (hR : SpecReal D)


include hR in
theorem exists_positiveParts {H : D} (hH : IsSelfAdjoint H) :
    ∃ R S : D, Pos R ∧ Pos S ∧ H = S-R ∧ R*S=0 ∧
      ∀ a : D, Commute a H → Commute a R ∧ Commute a S := by
  obtain ⟨u,hu,huu,hcomm⟩ := (pos_mul_self hR hH).sqrt hR
  have huH := hcomm H ((Commute.refl H).mul_right (Commute.refl H))
  let R := (1/2 : ℝ) • (u-H)
  let S := (1/2 : ℝ) • (u+H)
  have hRs : IsSelfAdjoint R := IsSelfAdjoint.smul (IsSelfAdjoint.all (1/2 : ℝ)) (hu.1.sub hH)
  have hSs : IsSelfAdjoint S := IsSelfAdjoint.smul (IsSelfAdjoint.all (1/2 : ℝ)) (hu.1.add hH)
  have hsum : R+S = u := by
    dsimp [R,S]
    rw [← smul_add]
    have he : u-H+(u+H) = (2 : ℝ) • u := by rw [two_smul]; abel
    rw [he,smul_smul]; norm_num
  have hsub : S-R = H := by
    dsimp [S,R]
    rw [← smul_sub]
    have he : u+H-(u-H) = (2 : ℝ) • H := by rw [two_smul]; abel
    rw [he,smul_smul]; norm_num
  have hzero : R*S=0 := by
    dsimp [R,S]
    rw [smul_mul_smul_comm, sub_mul,mul_add,mul_add,huH.eq,huu]
    abel_nf
    simp
  have hzero' : S*R=0 := by
    simpa only [star_mul,hRs.star_eq,hSs.star_eq,star_zero] using congrArg star hzero
  have hU (r : ℝ) (hr : 0 < r) : IsUnit ((algebraMap ℝ D r+R)*(algebraMap ℝ D r+S)) := by
    have he : (algebraMap ℝ D r+R)*(algebraMap ℝ D r+S) =
        algebraMap ℝ D r*(algebraMap ℝ D r+u) := by
      simp only [add_mul,mul_add,hzero,add_zero]
      rw [← Algebra.commutes r R,← hsum]
      noncomm_ring
    rw [he]
    exact (IsUnit.map (algebraMap ℝ D) (isUnit_iff_ne_zero.mpr hr.ne')).mul (hu.isUnit_algebraMap_add hr)
  have hRScomm (r : ℝ) : Commute (algebraMap ℝ D r+R) (algebraMap ℝ D r+S) :=
    ((Algebra.commute_algebraMap_left r _).add_left (Algebra.commute_algebraMap_right r R)).add_right
      ((Algebra.commute_algebraMap_left r S).add_left (show Commute R S from hzero.trans hzero'.symm))
  have hRunit (r : ℝ) (hr : 0 < r) : IsUnit (algebraMap ℝ D r+R) :=
    ((hRScomm r).isUnit_mul_iff.mp (hU r hr)).1
  have hSunit (r : ℝ) (hr : 0 < r) : IsUnit (algebraMap ℝ D r+S) :=
    ((hRScomm r).isUnit_mul_iff.mp (hU r hr)).2
  refine ⟨R,S,pos_of_isUnit hRs hRunit,pos_of_isUnit hSs hSunit,hsub.symm,hzero,?_⟩
  intro a ha
  have hau := hcomm a (ha.mul_right ha)
  exact ⟨(hau.sub_right ha).smul_right _, (hau.add_right ha).smul_right _⟩

include hR in
theorem negativePart_annihilates {A : Type*} (π : A → D) {H R S : D}
    (hRpos : Pos R) (hSpos : Pos S) (hRS : H = S-R) (hzero : R*S=0)
    (hcomm : ∀ a, Commute (π a) R)
    (hpos : ∀ a, Pos (star (π a)*H*π a))
    (hStarMul : ∀ x : D, Pos (star x*x)) : ∀ a, R*π a=0 := by
  have hRH : H*R = -(R*R) := by
    rw [hRS,sub_mul,show S*R=0 from by simpa only [star_mul,hRpos.1.star_eq,hSpos.1.star_eq,star_zero] using congrArg star hzero,zero_sub]
  obtain ⟨u,hu,huu,hCu⟩ := hRpos.sqrt hR
  have hRu : Commute R u := hCu R (Commute.refl R)
  intro a
  have hRπ : R*π a=0 := by
    obtain ⟨v,hv,hvv,-⟩ := (hpos a).sqrt hR
    have h := hcomm a
    let W := u*R*π a
    have hrπ : Commute R (π a) := h.symm
    have hrπstar : Commute R (star (π a)) := by
      have he := congrArg star hrπ.eq
      rw [star_mul,star_mul,hRpos.1.star_eq] at he
      exact he.symm
    have hn : Pos (-(star W*W)) := by
      have he : star (v*R)*(v*R) = -(star W*W) := by
        have h₁ : star (v*R)*(v*R) = R*(star (π a)*H*π a)*R := by
          rw [star_mul,hv.1.star_eq,hRpos.1.star_eq,← mul_assoc,mul_assoc R v v,hvv]
        have h₂ : R*(star (π a)*H*π a)*R = star (π a)*(R*(H*R))*π a := by
          calc _ = (R*star (π a))*H*(π a*R) := by noncomm_ring
            _ = _ := by rw [hrπstar.eq,hrπ.symm.eq]; noncomm_ring
        have h₃ : star W*W = star (π a)*(R*(R*R))*π a := by
          dsimp [W]
          rw [star_mul,star_mul,hRpos.1.star_eq,hu.1.star_eq]
          calc _ = star (π a)*(R*(u*u)*R)*π a := by noncomm_ring
            _ = _ := by rw [huu]; noncomm_ring
        rw [h₁,h₂,hRH,h₃]; noncomm_ring
      rw [← he]
      exact hStarMul _
    have hnn : Pos (0 - star W*W) := by simpa only [zero_sub] using hn
    have hw : ‖star W*W‖ ≤ 0 := by simpa only [norm_zero] using (hStarMul W).norm_le hR hnn
    have hw0 : W=0 := by rw [CStarRing.norm_star_mul_self] at hw; exact norm_eq_zero.mp (by nlinarith [norm_nonneg W])
    have hsq : R*R*π a=0 := by
      have hh := congrArg (fun z => u*z) hw0
      dsimp only [W] at hh
      rw [show u*(u*R*π a) = (u*u)*R*π a by noncomm_ring, huu, mul_zero] at hh
      exact hh
    have hn' : ‖star (R*π a)*(R*π a)‖=0 := by rw [star_mul,hRpos.1.star_eq,← mul_assoc,mul_assoc (star (π a)) R R,
      mul_assoc (star (π a)) (R*R) (π a),hsq,mul_zero,norm_zero]
    rw [CStarRing.norm_star_mul_self] at hn'
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn')
  exact hRπ

end Bost.KK.RealCStar
