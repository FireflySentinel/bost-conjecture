import Bost.An.Ops.Naturality

/-! # Stokes with the moving lower endpoint in absolute cut coordinates -/
noncomputable section
open Function MeasureTheory
open scoped ContDiff
namespace Bost.An.Ops
open Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def segInt (b : ℝ) (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) := fiber 1 (v 0) b f v

private theorem seam_hasDeriv {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {b : ℝ} (hb : v 0 ≤ b) (I : Finset ℤ) :
    HasDerivAt (fun t => segInt b f (update v 0 t) I) (pd 0 (fun x => fiber 1 (v 0) b f x I) v -
      (-1 : ℤ)^I.card • f (update v 1 (v 0)) (insert 1 I)) (v 0) := by
  let F (x t : ℝ) := f (update (update v 0 x) 1 t) (insert 1 I)
  have hF : Continuous F.uncurry := by
    refine ((hf (insert 1 I)).contDiff_comp
      (γ := fun z : ℝ × ℝ => update (update v 0 z.1) 1 z.2) {0,1} v ?_ ?_).continuous
    · intro x j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [update_of_ne hj.2, update_of_ne hj.1]
    · intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp only [update_of_ne (show (0:ℤ) ≠ 1 by decide),update_self]; exact contDiff_fst
      · simp only [update_self]; exact contDiff_snd
  have hi (x a b : ℝ) : IntervalIntegrable (F x) volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have he (x : ℝ) : segInt b f (update v 0 x) I =
      fiber 1 (v 0) b f (update v 0 x) I - (-1 : ℤ)^I.card • ∫ t in v 0..x, F x t := by
    unfold segInt
    rw [update_self]
    change _ • (∫ t in x..b, F x t) = _ • (∫ t in v 0..b, F x t) - _
    rw [eq_sub_iff_add_eq, ← smul_add, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hi _ _ _) (hi _ _ _)]
  have hh := ((pd_integral (hf (insert 1 I)) v (show (0:ℤ) ≠ 1 by decide) hb).const_smul
    ((-1 : ℤ)^I.card))
  have hm := (moving_end F hF (v 0)).const_smul ((-1 : ℤ)^I.card)
  unfold pd
  simp_rw [he]
  rw [show deriv (fun x => fiber 1 (v 0) b f (update v 0 x) I) (v 0) = _ from hh.deriv]
  have h₀ : F (v 0) (v 0) = f (update v 1 (v 0)) (insert 1 I) := by simp [F]
  rw [← h₀]
  exact hh.sub hm

private theorem seam_pd {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {b : ℝ} (hb : v 0 ≤ b) (I : Finset ℤ) :
    pd 0 (fun x => segInt b f x I) v = pd 0 (fun x => fiber 1 (v 0) b f x I) v -
      (-1 : ℤ)^I.card • f (update v 1 (v 0)) (insert 1 I) := by
  exact (seam_hasDeriv hf v hb I).deriv

theorem segInt_deriv {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {b : ℝ} (hb : v 0 ≤ b) (I : Finset ℤ) {i : ℤ} (hi : i ≤ 0) :
    HasDerivAt (fun t => segInt b f (update v i t) I)
      (pd i (fun x => segInt b f x I) v) (v i) := by
  apply DifferentiableAt.hasDerivAt
  by_cases he : i = 0
  · subst i; exact (seam_hasDeriv hf v hb I).differentiableAt
  simp only [segInt,update_of_ne (Ne.symm he)]
  exact ((pd_integral (hf (insert 1 I)) v (by omega : i ≠ 1) hb).const_smul
    ((-1 : ℤ)^I.card)).differentiableAt

def seam (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) (I : Finset ℤ) :=
  f (update v 1 (v 0)) I +
    if 0 ∈ I then f (update v 1 (v 0)) (insert 1 (I.erase 0)) else 0

theorem segInt_d {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {b : ℝ} (hb : v 0 ≤ b) {I : Finset ℤ} (hI : ∀ i ∈ I, i < 1) :
    d (segInt b f) v I = d (fiber 1 (v 0) b f) v I -
      if 0 ∈ I then f (update v 1 (v 0)) (insert 1 (I.erase 0)) else 0 := by
  rw [d_apply,d_apply,eq_sub_iff_add_eq']
  have he (i : ℤ) (hi : i ≠ 0) :
      pd i (fun x => segInt b f x (I.erase i)) v =
      pd i (fun x => fiber 1 (v 0) b f x (I.erase i)) v := by
    simp only [pd,segInt,update_of_ne hi.symm]
  by_cases h : 0 ∈ I
  · rw [ite_eq_left h, ← Finset.add_sum_erase _ _ h, ← Finset.add_sum_erase I
      (fun i => (-1 : ℤ) ^ (I.filter (· < i)).card • pd i
        (fun x => fiber 1 (v 0) b f x (I.erase i)) v) h]
    have hfilt : I.filter (· < 0) = I.erase 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · exact fun h => ⟨h.2.ne,h.1⟩
      · exact fun h => ⟨h.2, by have := hI i h.2; omega⟩
    rw [seam_pd hf v hb,smul_sub,hfilt,smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul,
      ← add_assoc,add_sub_cancel,add_right_inj]
    exact Finset.sum_congr rfl fun i hi => by rw [he i (Finset.mem_erase.mp hi).1]
  · rw [ite_eq_right h,zero_add]
    exact Finset.sum_congr rfl fun i hi => by rw [he i (by rintro rfl; contradiction)]

end Bost.An.Ops

namespace Bost.An.Ops
open Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem absolute_stokes {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {b : ℝ} (hb : v 0 ≤ b) {I : Finset ℤ} (hI : ∀ i ∈ I, i < 1)
    (c : (ℤ → ℝ) → ℤ → A) (hj : c v 1 = 0) (hc : ∀ t, c (update v 1 t) = c v) :
    cov (fun x => oneForm (c x)) (segInt b f) v I +
      segInt b (cov (fun x => oneForm (c x)) f) v I =
      f (update v 1 b) I - seam f v I := by
  have h := cov_stokes hf v hb hI c hj hc
  simp only [cov,Gr.add_apply] at h ⊢
  rw [segInt_d hf v hb hI]
  unfold segInt seam
  rw [← sub_sub, ← h]; abel

end Bost.An.Ops

namespace Bost.An.Conn
open Gr Ops
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def liftForm (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    (b : ℤ → H) (l : ℤ) (v : ℤ → ℝ) :=
  mapHom (algebraMap ℝ A) (C.form b l v)

def along (b : ℤ → H) (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :=
  C.z b 0 1 v • f v

omit [CompleteSpace A] in
theorem lift_cd (hb : Tame b) (l : ℤ) : GCD ∞ (C.liftForm A b l) :=
  (C.gcd_form hb l).mapHom _ (algebraMapCLM ℝ A).continuous

omit [CompleteSpace A] in
theorem along_cd (hb : Tame b) {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) :
    GCD 1 (C.along b f) := GCD.smul ((C.cd_z hb 0 1).of_le (by simp)) hf

theorem old_irrel (he : b 1 = b 2) (v : ℤ → ℝ) (t : ℝ) :
    C.endpoint b (update v 1 t) 0 = C.endpoint b v 0 := by
  have ha (i : ℤ) : C.a (update v 1 t) b (v 0) i = C.a v b (v 0) i := by
    apply C.irrel
    intro j hj
    exact update_of_ne (by rintro rfl; exact hj he) _ _
  funext i
  simp only [endpoint,update_of_ne (show (0:ℤ) ≠ 1 by decide),theta,ha]

theorem initial_stokes (he : b 1 = b 2) {f : (ℤ → ℝ) → Gr A}
    (hf : GCD 1 f) (v : ℤ → ℝ) {B : ℝ} (hB : v 0 ≤ B) {I : Finset ℤ}
    (hI : ∀ i ∈ I, i < 1) :
    cov (C.liftForm A b 0) (segInt B f) v I +
      segInt B (cov (C.liftForm A b 0) f) v I =
      f (update v 1 B) I - seam f v I := by
  have ha : C.liftForm A b 0 = fun x => oneForm (fun i => algebraMap ℝ A (C.endpoint b x 0 i)) :=
    funext fun _ => mapHom_oneForm _ _
  rw [ha]
  refine absolute_stokes hf v hB hI _ ?_ ?_
  · simp [endpoint,C.jump _ _ _ 1 he]
  · intro t; rw [C.old_irrel he]

end Bost.An.Conn

namespace Bost.An.Conn
open Gr Ops
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def bend (b : ℤ → H) (f : (ℤ → ℝ) → Gr A) (x : ℤ → ℝ) :=
  mapHom (algebraMap ℝ A) (C.y b 0 1 x) * C.along b f x

omit [CompleteSpace A] in
theorem gcd_cov {a f : (ℤ → ℝ) → Gr A} (ha : GCD 1 a) (hf : GCD 1 f) :
    GCD 0 (cov a f) :=
  (hf.d (by norm_num)).add ((ha.mul hf).of_le (by norm_num))

omit [CompleteSpace A] in
theorem bend_int (hb : Tame b) {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f)
    (v : ℤ → ℝ) {B : ℝ} (hB : v 0 ≤ B) (I : Finset ℤ) :
    segInt B (C.bend b f) v I =
      segInt B (C.along b (cov (C.liftForm A b 1) f)) v I -
      segInt B (cov (C.liftForm A b 0) (C.along b f)) v I := by
  have h₁ := GCD.smul ((C.cd_z hb 0 1).of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞))
    (gcd_cov ((C.lift_cd hb 1).of_le (by simp)) hf)
  have h₂ := gcd_cov ((C.lift_cd hb 0).of_le (by simp)) (C.along_cd hb hf)
  change GCD 0 (C.along b (cov (C.liftForm A b 1) f)) at h₁
  unfold segInt
  rw [← fiber_sub h₁ h₂]
  apply congrArg (fun z : A => (-1 : ℤ)^I.card • z)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hB] at ht
  have h : update v (1:ℤ) t 0 ≤ update v (1:ℤ) t 1 := by simpa using ht.1
  exact congrArg (fun g : Gr A => g (insert 1 I)) (C.parallel_transport hb _ h hf).symm

theorem segment_stokes (hb : Tame b) (he : b 1 = b 2) {f : (ℤ → ℝ) → Gr A}
    (hf : GCD 1 f) (v : ℤ → ℝ) {B : ℝ} (hB : v 0 ≤ B) {I : Finset ℤ}
    (hI : ∀ i ∈ I, i < 1) (ht : f (update v 1 B) I = 0) :
    cov (C.liftForm A b 0) (segInt B (C.along b f)) v I +
      segInt B (C.along b (cov (C.liftForm A b 1) f)) v I =
      segInt B (C.bend b f) v I - seam f v I := by
  have hs := C.initial_stokes he (C.along_cd hb hf) v hB hI
  have htop : C.along b f (update v 1 B) I = 0 := by simp [along, ht]
  have hseam : seam (C.along b f) v I = seam f v I := by
    simp [seam,along,z,logZ]
  rw [htop,hseam,zero_sub] at hs
  rw [C.bend_int hb hf v hB I, sub_eq_add_neg, ← hs]
  abel

end Bost.An.Conn
