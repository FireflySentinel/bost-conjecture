module

public import Bost.LocallyCompact.RelativeIndex

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

variable {A : Type*} [NormedRing A]

theorem compress_commutator (p R S : A) (hp : p*p=p) :
    (p*R*p)*(p*S*p)-(p*S*p)*(p*R*p) =
      p*(R*S-S*R)*p - (p*R*(1-p))*S*p + (p*S*(1-p))*R*p := by
  rw [show (p*R*p)*(p*S*p) = p*R*(p*p)*S*p by noncomm_ring,
      show (p*S*p)*(p*R*p) = p*S*(p*p)*R*p by noncomm_ring, hp]
  noncomm_ring

theorem compress_square_relation (p R S : A) (hp : p*p=p) :
    (p*S*p)^2 - ((p*R*p)^2-(p*R*p)^3) =
      p*(S^2-(R^2-R^3))*p -
      (p*S*(1-p))*S*p + (p*R*(1-p))*R*p -
      (p*R*(1-p))*R^2*p - (p*R*p)*(R*(1-p))*R*p := by
  have h2 (a : A) : (p*a*p)^2 = p*a*p*a*p := by
    rw [pow_two,show (p*a*p)*(p*a*p) = p*a*(p*p)*a*p by noncomm_ring, hp]
  have h3 (a : A) : (p*a*p)^3 = p*a*p*a*p*a*p := by
    rw [pow_succ,h2,show p*a*p*a*p*(p*a*p) = p*a*p*a*(p*p)*a*p by noncomm_ring,hp]
  rw [h2,h2,h3]
  noncomm_ring

theorem norm_compress_commutator (p R S : A) (hp : p*p=p) (hn : ‖p‖ ≤ 1) :
    ‖(p*R*p)*(p*S*p)-(p*S*p)*(p*R*p)‖ ≤
      ‖R*S-S*R‖ + ‖p*R*(1-p)‖*‖S‖ + ‖p*S*(1-p)‖*‖R‖ := by
  have hR : ‖p*R*(1-p)*S*p‖ ≤ ‖p*R*(1-p)‖*‖S‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn) |>.trans (norm_mul_le _ _)
  have hS : ‖p*S*(1-p)*R*p‖ ≤ ‖p*S*(1-p)‖*‖R‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn) |>.trans (norm_mul_le _ _)
  have hRS : ‖p*(R*S-S*R)*p‖ ≤ ‖R*S-S*R‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn) |>.trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn))
  rw [compress_commutator p R S hp]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hRS hR)) hS)

theorem norm_compress_square_relation (p R S : A) (hp : p*p=p) (hn : ‖p‖ ≤ 1) :
    ‖(p*S*p)^2 - ((p*R*p)^2-(p*R*p)^3)‖ ≤
      ‖S^2-(R^2-R^3)‖ + ‖p*S*(1-p)‖*‖S‖ +
        ‖p*R*(1-p)‖*(‖R‖+2*‖R‖^2) := by
  have hpR (a : A) : ‖a*p‖ ≤ ‖a‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn)
  have hpL (a : A) : ‖p*a‖ ≤ ‖a‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  have hnorm (a b : A) : ‖a*b*p‖ ≤ ‖a‖*‖b‖ :=
    (hpR _).trans (norm_mul_le _ _)
  have ha : ‖p*(S^2-(R^2-R^3))*p‖ ≤ ‖S^2-(R^2-R^3)‖ := (hpR _).trans (hpL _)
  have hb : ‖p*S*(1-p)*S*p‖ ≤ ‖p*S*(1-p)‖*‖S‖ := hnorm _ _
  have hc : ‖p*R*(1-p)*R*p‖ ≤ ‖p*R*(1-p)‖*‖R‖ := hnorm _ _
  have hd : ‖p*R*(1-p)*R^2*p‖ ≤ ‖p*R*(1-p)‖*‖R‖^2 := by
    refine (hnorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa only [pow_two] using norm_mul_le R R
  have he : ‖p*R*p*(R*(1-p))*R*p‖ ≤ ‖p*R*(1-p)‖*‖R‖^2 := by
    rw [show p*R*p*(R*(1-p))*R*p = p*R*(p*R*(1-p))*R*p by noncomm_ring]
    calc
      _ ≤ (‖p*R‖*‖p*R*(1-p)‖)*‖R‖ := (hnorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖R‖*‖p*R*(1-p)‖)*‖R‖ := by gcongr; exact hpL R
      _ = _ := by ring
  rw [compress_square_relation p R S hp]
  refine (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hc)) hd)) he) |>.trans_eq ?_
  ring

end Bost.LocallyCompact
