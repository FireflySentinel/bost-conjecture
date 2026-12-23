module

public import Bost.Projection.Grading

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

variable {D : Type*} [NormedRing D]

def evenResidual (Q : D) : D := 1 - Q^2

def oddResidual (Q : D) : D := Q * evenResidual Q

theorem residual_commute (Q : D) :
    Commute (evenResidual Q) (oddResidual Q) := by
  dsimp [Commute, SemiconjBy, evenResidual, oddResidual]
  noncomm_ring

theorem oddResidual_sq (Q : D) : oddResidual Q ^ 2 = evenResidual Q ^ 2 - evenResidual Q ^ 3 := by
  unfold oddResidual evenResidual
  noncomm_ring

def relativeIndex (e f R S : D) : D := e * (R^2 + (1+R)*S) + f * (S + (1-R^2))

theorem relativeIndex_defect {c : Proj.Scale} {e f R S : D}
    (g : Proj.Grading c e f) (h : Proj.Graded e f R S) :
    let d := R*S-S*R
    let q := S^2-(R^2-R^3)
    let L := R*d+d*R
    relativeIndex e f R S ^ 2 - relativeIndex e f R S =
      e*((1+R)*(q+L)) + f*((1+R)*q - d*S - L) := by
  let A := R^2
  let B := (1+R)*S
  have hAe : A*e = e*A := (h.ex.pow_right 2).eq.symm
  have hAf : A*f = f*A := (h.fx.pow_right 2).eq.symm
  have hBe : B*e = f*B := by
    dsimp [B]
    have H := (Commute.one_right f).add_right h.fx
    rw [mul_assoc, ← h.fy, ← mul_assoc, ← H.eq, mul_assoc]
  have hBf : B*f = e*B := by
    dsimp [B]
    have H := (Commute.one_right e).add_right h.ex
    rw [mul_assoc, ← h.ey, ← mul_assoc, ← H.eq, mul_assoc]
  have hAe' : (1-A)*e = e*(1-A) := by rw [sub_mul, one_mul, hAe, mul_sub, mul_one]
  have hAf' : (1-A)*f = f*(1-A) := by rw [sub_mul, one_mul, hAf, mul_sub, mul_one]
  have hh : relativeIndex e f R S ^ 2 =
      e*(A*(A+B)+B*(S+(1-A))) + f*(S*(A+B)+(1-A)*(S+(1-A))) := by
    change (e*(A+B)+f*(S+(1-A)))^2 = _
    rw [pow_two, add_mul, Proj.graded_row g.ee g.ef hAe hAf hBe hBf]
    congr 1
    let U := A+B
    let V := S+(1-A)
    change f*(S+(1-A))*(e*U+f*V) = f*(S*U+(1-A)*V)
    calc
      _ = f*((1-A)+S)*(f*V+e*U) := by rw [add_comm S (1-A), add_comm (e*U) (f*V)]
      _ = f*((1-A)*V+S*U) := Proj.graded_row g.ff g.fe hAf' hAe' h.ey.symm h.fy.symm _ _
      _ = _ := congrArg (f*·) (add_comm _ _)
  rw [hh]
  dsimp [relativeIndex, A, B]
  noncomm_ring

theorem relativeIndex_idempotent {c : Proj.Scale} {e f R S : D}
    (g : Proj.Grading c e f) (h : Proj.Graded e f R S)
    (hc : Commute R S) (hs : S^2 = R^2-R^3) :
    relativeIndex e f R S * relativeIndex e f R S = relativeIndex e f R S := by
  have hm := relativeIndex_defect g h
  simp only [hc.eq, sub_self, hs, mul_zero, zero_mul, add_zero, pow_two] at hm
  exact sub_eq_zero.mp hm

theorem norm_relativeIndex_defect {c : Proj.Scale} {e f R S : D}
    (g : Proj.Grading c e f) (h : Proj.Graded e f R S) :
    let d := R*S-S*R
    let q := S^2-(R^2-R^3)
    ‖relativeIndex e f R S ^ 2 - relativeIndex e f R S‖ ≤
      ‖e‖ * (‖1+R‖ * (‖q‖ + 2 * ‖R‖ * ‖d‖)) +
        ‖f‖ * (‖1+R‖ * ‖q‖ + ‖d‖ * ‖S‖ + 2 * ‖R‖ * ‖d‖) := by
  dsimp only
  rw [relativeIndex_defect g h]
  let d := R*S-S*R
  let q := S^2-(R^2-R^3)
  let L := R*d+d*R
  have hL : ‖L‖ ≤ 2 * ‖R‖ * ‖d‖ := calc
    _ ≤ ‖R*d‖ + ‖d*R‖ := norm_add_le _ _
    _ ≤ ‖R‖*‖d‖ + ‖d‖*‖R‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring
  have h₁ : ‖(1+R)*(q+L)‖ ≤ ‖1+R‖ * (‖q‖ + 2 * ‖R‖ * ‖d‖) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le q L).trans (add_le_add le_rfl hL)) (norm_nonneg _))
  have h₂ : ‖(1+R)*q - d*S - L‖ ≤ ‖1+R‖ * ‖q‖ + ‖d‖ * ‖S‖ + 2 * ‖R‖ * ‖d‖ := calc
    _ ≤ ‖(1+R)*q-d*S‖ + ‖L‖ := norm_sub_le _ _
    _ ≤ (‖(1+R)*q‖ + ‖d*S‖) + ‖L‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) hL
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))))

theorem norm_relativeIndex_sub_le (e f R S R' S' : D) :
    ‖relativeIndex e f R S-relativeIndex e f R' S'‖ ≤
      ‖e‖*((‖R‖+‖R'‖+‖S'‖)*‖R-R'‖+‖1+R‖*‖S-S'‖) +
        ‖f‖*(‖S-S'‖+(‖R‖+‖R'‖)*‖R-R'‖) := by
  let h := R-R'
  let k := S-S'
  have h₁ : R^2-(R')^2 = R*h+h*R' := by dsimp [h]; noncomm_ring
  have h₂ : (1+R)*S-(1+R')*S' = (1+R)*k+h*S' := by dsimp [h,k]; noncomm_ring
  have hw : relativeIndex e f R S-relativeIndex e f R' S' =
      e*(R*h+h*R'+((1+R)*k+h*S'))+f*(k-(R*h+h*R')) := by
    unfold relativeIndex
    rw [← h₁,← h₂]
    dsimp [k]
    noncomm_ring
  rw [hw]
  have hR : ‖R*h+h*R'‖ ≤ (‖R‖+‖R'‖)*‖h‖ := by
    apply (norm_add_le _ _).trans
    rw [add_mul,mul_comm ‖R'‖ ‖h‖]
    exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
  have hS : ‖(1+R)*k+h*S'‖ ≤ ‖1+R‖*‖k‖+‖S'‖*‖h‖ := by
    apply (norm_add_le _ _).trans
    rw [mul_comm ‖S'‖ ‖h‖]
    exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
  have hE : ‖R*h+h*R'+((1+R)*k+h*S')‖ ≤
      (‖R‖+‖R'‖+‖S'‖)*‖h‖+‖1+R‖*‖k‖ := by
    exact (norm_add_le _ _).trans ((add_le_add hR hS).trans_eq (by ring))
  have hF := (norm_sub_le k (R*h+h*R')).trans (add_le_add le_rfl hR)
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))))

theorem norm_relativeIndex_le_of_le {e f R S : D} {M : ℝ} (hM : 1 ≤ M)
    (hOne : ‖(1:D)‖ ≤ 1) (he : ‖e‖ ≤ 1) (hf : ‖f‖ ≤ 1) (hR : ‖R‖ ≤ M) (hS : ‖S‖ ≤ M) :
    ‖relativeIndex e f R S‖ ≤ 6*M^2 := by
  have hM₀ : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 1).trans hM
  have hR₂ : ‖R^2‖ ≤ M^2 := by
    rw [pow_two,pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul hR hR (norm_nonneg _) hM₀)
  have hsum : ‖1+R‖ ≤ 2*M := (norm_add_le _ _).trans (by linarith)
  have hRS : ‖(1+R)*S‖ ≤ 2*M^2 :=
    ((norm_mul_le _ _).trans (mul_le_mul hsum hS (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hdiff : ‖1-R^2‖ ≤ 2*M^2 := (norm_sub_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hM hM₀])
  unfold relativeIndex
  refine (norm_add_le _ _).trans ?_
  have hp (a b : D) (ha : ‖a‖ ≤ 1) : ‖a*b‖ ≤ ‖b‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  refine (add_le_add ((hp _ _ he).trans (norm_add_le _ _)) ((hp _ _ hf).trans (norm_add_le _ _))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hM hM₀]

theorem norm_relativeIndex_defect_le_of_le {c : Proj.Scale} {e f R S : D}
    (g : Proj.Grading c e f) (h : Proj.Graded e f R S) {M ε : ℝ} (hM : 1 ≤ M)
    (hOne : ‖(1:D)‖ ≤ 1) (he : ‖e‖ ≤ 1) (hf : ‖f‖ ≤ 1) (hR : ‖R‖ ≤ M) (hS : ‖S‖ ≤ M)
    (hd : ‖R*S-S*R‖ ≤ ε) (hq : ‖S^2-(R^2-R^3)‖ ≤ ε) :
    ‖relativeIndex e f R S ^ 2-relativeIndex e f R S‖ ≤ 11*M^2*ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hd
  have hM₀ : 0 ≤ M := by linarith
  have hsum : ‖1+R‖ ≤ 2*M := (norm_add_le _ _).trans (by linarith)
  have hRd : 2*‖R‖*‖R*S-S*R‖ ≤ 2*M*ε := by gcongr
  have hA : ‖1+R‖*(‖S^2-(R^2-R^3)‖+2*‖R‖*‖R*S-S*R‖) ≤ (2*M)*(ε+2*M*ε) := by gcongr
  have hB : ‖1+R‖*‖S^2-(R^2-R^3)‖+‖R*S-S*R‖*‖S‖+2*‖R‖*‖R*S-S*R‖ ≤ 5*M*ε := by
    refine (add_le_add (add_le_add (mul_le_mul hsum hq (norm_nonneg _) (by positivity))
      (mul_le_mul hd hS (norm_nonneg _) hε)) hRd).trans_eq ?_
    ring
  refine (norm_relativeIndex_defect g h).trans ?_
  refine (add_le_add (mul_le_mul he hA (by positivity) (by norm_num))
    (mul_le_mul hf hB (by positivity) (by norm_num))).trans ?_
  have hme : M*ε ≤ M^2*ε := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hM hM₀]) hε
  nlinarith only [hme]

theorem norm_relativeIndex_sub_le_of_le {e f R S R' S' : D} {M δ : ℝ} (hM : 1 ≤ M)
    (hOne : ‖(1:D)‖ ≤ 1) (he : ‖e‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (hR : ‖R‖ ≤ M) (hR' : ‖R'‖ ≤ M) (hS' : ‖S'‖ ≤ M)
    (hdR : ‖R-R'‖ ≤ δ) (hdS : ‖S-S'‖ ≤ δ) :
    ‖relativeIndex e f R S-relativeIndex e f R' S'‖ ≤ 8*M*δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdR
  have hM₀ : 0 ≤ M := by linarith
  have hsum : ‖1+R‖ ≤ 2*M := (norm_add_le _ _).trans (by linarith)
  have hE : (‖R‖+‖R'‖+‖S'‖)*‖R-R'‖+‖1+R‖*‖S-S'‖ ≤ 5*M*δ := by
    refine (add_le_add (mul_le_mul (by linarith) hdR (norm_nonneg _) (show 0 ≤ 3*M by positivity))
      (mul_le_mul hsum hdS (norm_nonneg _) (by positivity))).trans_eq ?_
    ring
  have hF : ‖S-S'‖+(‖R‖+‖R'‖)*‖R-R'‖ ≤ 3*M*δ := by
    have h := add_le_add hdS (mul_le_mul (show ‖R‖+‖R'‖ ≤ 2*M by linarith) hdR (norm_nonneg _) (by positivity))
    linarith only [h,mul_le_mul_of_nonneg_right hM hδ]
  calc
    _ ≤ ‖e‖*(5*M*δ)+‖f‖*(3*M*δ) := (norm_relativeIndex_sub_le e f R S R' S').trans
      (add_le_add (mul_le_mul_of_nonneg_left hE (norm_nonneg _)) (mul_le_mul_of_nonneg_left hF (norm_nonneg _)))
    _ ≤ 1*(5*M*δ)+1*(3*M*δ) := add_le_add (mul_le_mul_of_nonneg_right he (by positivity))
      (mul_le_mul_of_nonneg_right hf (by positivity))
    _ = _ := by ring

theorem norm_sub_mul_self_le_of_near (a b : D) :
    ‖a-a*a‖ ≤ ‖b-b*b‖+(1+‖a‖+‖b‖)*‖a-b‖ := by
  have h : a-a*a = (b-b*b)+((a-b)-(a*(a-b)+(a-b)*b)) := by noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ‖a-b‖+(‖a*(a-b)‖+‖(a-b)*b‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖a-b‖+(‖a‖*‖a-b‖+‖a-b‖*‖b‖) := add_le_add le_rfl
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by ring

section Initial

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def correctInitial (p : Matrix I I D) (j : Matrix J I D) (read b : Matrix I J D) : Matrix I J D :=
  p*b + (p-p*b*j)*read

theorem correctInitial_mul (p : Matrix I I D) (j : Matrix J I D) (read b : Matrix I J D)
    (hread : read*j = 1) : correctInitial p j read b * j = p := by
  rw [correctInitial, Matrix.add_mul, Matrix.mul_assoc (p-p*b*j), hread, Matrix.mul_one,
    add_sub_cancel]

omit [DecidableEq I] in
theorem mul_correctInitial (p : Matrix I I D) (j : Matrix J I D) (read b : Matrix I J D)
    (hp : p*p = p) : p * correctInitial p j read b = correctInitial p j read b := by
  rw [correctInitial, Matrix.mul_add, ← Matrix.mul_assoc p p b, hp, ← Matrix.mul_assoc p,
    Matrix.mul_sub, hp, ← Matrix.mul_assoc p (p*b) j, ← Matrix.mul_assoc p p b, hp]

theorem initial_idempotent (p : Matrix I I D) (j : Matrix J I D) (read b : Matrix I J D)
    (hp : p*p = p) (hread : read*j = 1) :
    (j*correctInitial p j read b) * (j*correctInitial p j read b) = j*correctInitial p j read b := by
  rw [Matrix.mul_assoc j, ← Matrix.mul_assoc (correctInitial p j read b), correctInitial_mul p j read b hread,
    mul_correctInitial p j read b hp]

omit [DecidableEq I] in
theorem correctInitial_sub (p : Matrix I I D) (j : Matrix J I D) (read b : Matrix I J D)
    (hb : p*b = b) : correctInitial p j read b-b = (p-b*j)*read := by
  rw [correctInitial, hb, add_comm, add_sub_cancel_right]

end Initial

end Bost.LocallyCompact
