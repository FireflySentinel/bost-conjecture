import OAI.Analysis.Conductivity.Variational.CompactParametricIntegral
import Bost.An.Interface
import Bost.An.Ops.Stokes

/-! # Parallel transport and contraction of curvature along a tame path -/
noncomputable section
open Function
open scoped ContDiff
namespace Bost.An.Conn
variable {H : Type} [Group H] (C : Conn H)
variable {b : ℤ → H}

theorem cd_a (hb : Tame b) (s : ℝ) (i : ℤ) : Gr.CD ∞ fun v => C.a v b s i := by
  intro S v
  exact (C.smooth b hb S v i).comp (contDiff_id.prodMk (contDiff_const (c := s)))

theorem pd_off (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) (hi : b i = b (i+1)) :
    pd (fun u => C.a u b s j) i v = 0 := by
  have h : (fun t => C.a (update v i t) b s j) = fun _ => C.a v b s j := by
    funext t
    apply C.irrel
    intro k hk
    exact update_of_ne (by rintro rfl; contradiction) _ _
  unfold pd
  rw [h, deriv_const]

theorem time_deriv (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (i : ℤ) :
    HasDerivAt (fun t => C.a v b t i)
      (-(∑ j ∈ hb.toFinset, pd (fun u => C.a u b s i) j v)) s := by
  let S := hb.toFinset
  let x (t : ℝ) (j : S) := v j + (s - t)
  have hx : HasDerivAt x (fun _ => -1) s := by
    refine hasDerivAt_pi.mpr fun j => ?_
    simpa [x] using (((hasDerivAt_id' s).const_sub s).const_add (v j))
  have hbase : updateFinset v S (x s) = v := by
    simpa [x] using Gr.updateFinset_self S v
  have ha := (C.cd_a hb s i).of_le (m := 1) (by simp)
  have hp := ((ha S v).differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivAt s hx
  have hsum : (fun _ : S => (-1 : ℝ)) = -(∑ j : S, Pi.single j 1) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, map_neg, map_sum] at hp
  have he : (fun z : S → ℝ => C.a (updateFinset v S z) b s i) ∘ x =
      (fun t => C.a v b t i) := by
    funext t
    change C.a (updateFinset v S (x t)) b s i = _
    calc
      _ = C.a (fun j => v j + (s-t)) b s i := by
        apply C.irrel
        intro j hj
        have hmem : j ∈ S := hb.mem_toFinset.mpr hj
        simp [updateFinset,hmem,x]
      _ = _ := by simpa using C.time v b t i (s-t) hb
  rw [he] at hp
  convert hp using 2
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := ha.pd_eq_fderiv le_rfl j.2 v (x s)
  rw [hbase] at h
  exact h

theorem theta_eq (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) :
    C.theta v b s = -∑ j ∈ hb.toFinset, C.a v b s j := by
  unfold theta
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro j hj
  exact hb.mem_toFinset.mpr (fun he => hj (C.jump _ _ _ _ he))

theorem cd_theta (hb : Tame b) (s : ℝ) : Gr.CD ∞ fun v => C.theta v b s := by
  simp_rw [C.theta_eq hb]
  exact Gr.CD.neg (Gr.CD.sum fun i _ => C.cd_a hb s i)

theorem beta_eq (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (i : ℤ) :
    C.beta v b s i = deriv (fun t => C.a v b t i) s - pd (fun u => C.theta u b s) i v := by
  have h : (∑ᶠ j, C.M v b s j i) = ∑ j ∈ hb.toFinset, C.M v b s j i := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    apply hb.mem_toFinset.mpr
    intro he
    apply hj
    change C.M v b s j i = 0
    rw [M, C.pd_off _ _ _ _ he]
    simp [pd, C.jump _ _ _ _ he]
  rw [beta, h, (C.time_deriv hb v s i).deriv]
  simp_rw [C.theta_eq hb, M, Finset.sum_sub_distrib]
  change _ = _ - Gr.pd i (fun u => -∑ j ∈ hb.toFinset, C.a u b s j) v
  rw [Gr.pd_neg, Gr.pd_sum (fun j _ => (C.cd_a hb s j).of_le (by simp))]
  unfold pd Gr.pd
  abel

end Bost.An.Conn

namespace Bost.An.Ops
open Filter Topology MeasureTheory

theorem moving_end {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (F : ℝ → ℝ → A) (hF : Continuous F.uncurry) (u : ℝ) :
    HasDerivAt (fun x => ∫ t in u..x, F x t) (F u u) u := by
  let G := fun x s : ℝ => F x (u + (x-u)*s)
  have hg : Continuous (Function.uncurry G) := by
    exact hF.comp (continuous_fst.prodMk
      (continuous_const.add ((continuous_fst.sub continuous_const).mul continuous_snd)))
  have hc : Continuous (fun x => ∫ s in (0:ℝ)..1, G x s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  rw [hasDerivAt_iff_tendsto_slope]
  have he : (∫ s in (0:ℝ)..1, G u s) = F u u := by simp [G]
  rw [← he]
  refine (hc.continuousAt.continuousWithinAt : ContinuousWithinAt _ {u}ᶜ u).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxu : x ≠ u := hx
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (F x) (x-u) u
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel] at h
  rw [slope_def_module,intervalIntegral.integral_same,sub_zero, ← h, inv_smul_smul₀ (sub_ne_zero.mpr hxu)]

end Bost.An.Ops

namespace Bost.An.Ops
open MeasureTheory
theorem param (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 F.uncurry) (x : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    HasDerivAt (fun y => ∫ s in a..b, F y s)
      (∫ s in a..b, deriv (fun y => F y s) x) x ∧
    Continuous (fun s => deriv (fun y => F y s) x) := by
  let f := fun v : ℤ → ℝ => F (v 0) (v 1)
  have hf : Gr.CD 1 f := fun S v =>
    hF.comp ((Gr.contDiff_updateFinset_apply S v 0).prodMk
      (Gr.contDiff_updateFinset_apply S v 1))
  have h := pd_integral hf (fun _ => x) (show (0:ℤ) ≠ 1 by decide) hab
  have hc := ((hf.pd (m := 0) (by simp) 0).contDiff_comp
    (γ := fun t : ℝ => update (fun _ => x) (1:ℤ) t) {1} (fun _ => x)
    (fun _ _ hj => update_of_ne (by simpa using hj) _ _)
    (by intro j hj; obtain rfl : j = 1 := by simpa using hj
        simp only [update_self]; exact contDiff_id)).continuous
  simpa [Gr.pd,f,update_of_ne] using And.intro h hc

theorem param_moving (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 F.uncurry) (x : ℝ)
    {a b : ℝ} (hab : a ≤ b) (p q : Prop) [Decidable p] [Decidable q]
    (ha : p → a = x) (hb : q → b = x) :
    HasDerivAt (fun y => ∫ s in (if p then y else a)..(if q then y else b), F y s)
      ((∫ s in a..b, deriv (fun y => F y s) x) + (if q then F x b else 0) -
        (if p then F x a else 0)) x := by
  have aux (r : Prop) [Decidable r] (t : ℝ) (ht : r → t = x) :
      HasDerivAt (fun y => ∫ s in t..(if r then y else t), F y s)
        (if r then F x t else 0) x := by
    by_cases hr : r
    · simp only [hr,ite_true,ht hr]
      exact moving_end F hF.continuous x
    · simp only [hr,ite_false,intervalIntegral.integral_same]
      exact hasDerivAt_const _ _
  convert (((param F hF x hab).1).add (aux q b hb)).sub (aux p a ha) using 1
  funext y
  have hi (u v : ℝ) : IntervalIntegrable (F y) volume u v :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

end Bost.An.Ops

namespace Bost.An.Conn
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}

theorem theta_joint (hb : Tame b) (v : ℤ → ℝ) (i : ℤ) :
    ContDiff ℝ 1 (fun x : ℝ × ℝ => C.theta (update v i x.1) b x.2) := by
  simp_rw [C.theta_eq hb]
  refine ContDiff.neg (ContDiff.sum fun j _ => ?_)
  have hu (t : ℝ) : update v i t = updateFinset v {i} (fun _ => t) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [updateFinset]
    · simp [updateFinset,hk]
  simp_rw [hu]
  exact ((C.smooth b hb {i} v j).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
    ((contDiff_pi.mpr fun _ => contDiff_fst).prodMk contDiff_snd)

def logZ (b : ℤ → H) (l r : ℤ) (v : ℤ → ℝ) :=
  ∫ s in v l..v r, C.theta v b s

def endpoint (b : ℤ → H) (v : ℤ → ℝ) (l i : ℤ) :=
  C.a v b (v l) i + if l = i then C.theta v b (v l) else 0

theorem deriv_logZ (hb : Tame b) (v : ℤ → ℝ) {l r : ℤ} (hlr : v l ≤ v r) (i : ℤ) :
    HasDerivAt (fun x => C.logZ b l r (update v i x))
      (C.endpoint b v r i - C.endpoint b v l i - ∫ s in v l..v r, C.beta v b s i) (v i) := by
  let F := fun x t => C.theta (update v i x) b t
  have hF : ContDiff ℝ 1 F.uncurry := C.theta_joint hb v i
  have ht := Ops.param_moving F hF (v i) hlr (l = i) (r = i)
    (fun h => congrArg v h) (fun h => congrArg v h)
  have hd : Continuous (fun t => deriv (fun x => C.theta (update v i x) b t) (v i)) :=
    (Ops.param F hF (v i) hlr).2
  have ha : ContDiff ℝ 1 (fun t => C.a v b t i) := by
    have hh := ((C.smooth b hb ∅ v i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
      ((contDiff_const (c := fun k : (∅ : Finset ℤ) => v k)).prodMk (contDiff_id (E := ℝ)))
    simpa only [comp_def,Gr.updateFinset_self,id_eq] using hh
  have hi := (ha.continuous_deriv le_rfl).intervalIntegrable (μ := MeasureTheory.volume) (v l) (v r)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (ha.differentiable one_ne_zero s).hasDerivAt) hi
  convert ht using 1
  · funext x; simp only [logZ,F,update_apply]
  · simp only [C.beta_eq hb,pd,endpoint,F,update_eq_self]
    rw [intervalIntegral.integral_sub hi (hd.intervalIntegrable _ _), hft]
    abel

end Bost.An.Conn

namespace Bost.An.Conn
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}

/-- The scalar parallel transport. -/
def z (b : ℤ → H) (l r : ℤ) (v : ℤ → ℝ) := Real.exp (C.logZ b l r v)

theorem pd_z (hb : Tame b) (v : ℤ → ℝ) {l r : ℤ} (hlr : v l ≤ v r) (i : ℤ) :
    Gr.pd i (C.z b l r) v = C.z b l r v *
      (C.endpoint b v r i - C.endpoint b v l i - ∫ s in v l..v r, C.beta v b s i) := by
  simpa [Gr.pd,z] using (C.deriv_logZ hb v hlr i).exp.deriv

theorem z_concat (hb : Tame b) (v : ℤ → ℝ) (l m r : ℤ) :
    C.z b l r v = C.z b l m v * C.z b m r v := by
  have hc : Continuous (C.theta v b) := by
    have hh := (C.theta_joint hb v l).continuous.comp
      ((continuous_const (y := v l)).prodMk (continuous_id (X := ℝ)))
    simpa [comp_def] using hh
  unfold z logZ
  rw [← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

end Bost.An.Conn

namespace Bost.An.Conn
open MeasureTheory Gr
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}

theorem cd_logZ (hb : Tame b) (l r : ℤ) : CD ∞ (C.logZ b l r) := by
  intro S v
  let w := fun x : S → ℝ => updateFinset v S x
  let F := fun p : (S → ℝ) × ℝ =>
    C.theta (w p.1) b (w p.1 l + (w p.1 r - w p.1 l) * p.2)
  have hw (i : ℤ) : ContDiff ℝ ∞ fun x => w x i := contDiff_updateFinset_apply _ _ _
  have hs : ContDiff ℝ ∞ F := by
    unfold F
    simp_rw [C.theta_eq hb]
    refine ContDiff.neg (ContDiff.sum fun i _ => ?_)
    exact (C.smooth b hb S v i).comp (contDiff_fst.prodMk
      (((hw l).comp contDiff_fst).add
        ((((hw r).sub (hw l)).comp contDiff_fst).mul contDiff_snd)))
  have hi := OAI.ScalarConductivity.contDiff_compact_integral (μ := volume) hs
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have he (x : S → ℝ) : C.logZ b l r (w x) =
      (w x r - w x l) * ∫ t in Set.Icc (0:ℝ) 1, F (x,t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [F,logZ]
  change ContDiff ℝ ∞ (fun x => C.logZ b l r (w x))
  simp_rw [he]
  exact ((hw r).sub (hw l)).mul hi

theorem cd_z (hb : Tame b) (l r : ℤ) : CD ∞ (C.z b l r) :=
  CD.comp (g := Real.exp) (f := C.logZ b l r) Real.contDiff_exp (C.cd_logZ hb l r)

theorem cd_endpoint (hb : Tame b) (l i : ℤ) : CD ∞ fun v => C.endpoint b v l i := by
  have ha (j : ℤ) : CD ∞ fun v => C.a v b (v l) j := fun S v =>
    (C.smooth b hb S v j).comp (contDiff_id.prodMk (contDiff_updateFinset_apply S v l))
  unfold endpoint
  refine (ha i).add ?_
  by_cases hi : l = i
  · simp_rw [ite_eq_left hi, C.theta_eq hb]
    exact CD.neg (CD.sum fun j _ => ha j)
  · simp_rw [ite_eq_right hi]
    exact CD.const _

def form (b : ℤ → H) (l : ℤ) (v : ℤ → ℝ) := oneForm (C.endpoint b v l)
def omega (b : ℤ → H) (l : ℤ) := d (C.form b l)
def y (b : ℤ → H) (l r : ℤ) (v : ℤ → ℝ) :=
  oneForm fun i => ∫ s in v l..v r, C.beta v b s i

theorem gcd_form (hb : Tame b) (l : ℤ) : GCD ∞ (C.form b l) :=
  GCD.oneForm (C.cd_endpoint hb l)

theorem d_omega (hb : Tame b) (l : ℤ) (v : ℤ → ℝ) : d (C.omega b l) v = 0 :=
  d_d ((C.gcd_form hb l).of_le (by simp)) v

theorem pd_logZ (hb : Tame b) (l r : ℤ) (v : ℤ → ℝ) (i : ℤ) :
    Gr.pd i (C.logZ b l r) v =
      C.endpoint b v r i - C.endpoint b v l i - ∫ s in v l..v r, C.beta v b s i := by
  rcases le_total (v l) (v r) with h | h
  · exact (C.deriv_logZ hb v h i).deriv
  · have he : C.logZ b l r = fun x => -C.logZ b r l x :=
      funext fun x => intervalIntegral.integral_symm _ _
    rw [he,Gr.pd_neg,show Gr.pd i (C.logZ b r l) v = _ from (C.deriv_logZ hb v h i).deriv,
      intervalIntegral.integral_symm (v l) (v r)]
    abel

theorem y_eq (hb : Tame b) (l r : ℤ) (v : ℤ → ℝ) :
    C.y b l r v = C.form b r v - C.form b l v - d (fun w => scalar (C.logZ b l r w)) v := by
  rw [d_scalar, form, form, ← oneForm_sub, ← oneForm_sub, y]
  congr 1
  funext i
  rw [C.pd_logZ hb]
  abel

theorem d_y (hb : Tame b) (l r : ℤ) (v : ℤ → ℝ) :
    d (C.y b l r) v = C.omega b r v - C.omega b l v := by
  rw [show C.y b l r = _ from funext (C.y_eq hb l r)]
  have hs := GCD.scalar ((C.cd_logZ hb l r).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
  rw [d_sub (((C.gcd_form hb r).sub (C.gcd_form hb l)).of_le (by simp))
      (hs.d (by norm_num)), d_d hs, sub_zero, d_sub ((C.gcd_form hb r).of_le (by simp))
        ((C.gcd_form hb l).of_le (by simp))]
  rfl

end Bost.An.Conn

namespace Bost.An.Conn
open Gr Ops
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem parallel_transport (hb : Tame b) (v : ℤ → ℝ) {l r : ℤ} (hlr : v l ≤ v r)
    {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) :
    C.z b l r v • cov (fun x => mapHom (algebraMap ℝ A) (C.form b r x)) f v -
      cov (fun x => mapHom (algebraMap ℝ A) (C.form b l x))
        (fun x => C.z b l r x • f x) v =
      mapHom (algebraMap ℝ A) (C.y b l r v) * (C.z b l r v • f v) := by
  apply Ops.parallel ((C.cd_z hb l r).of_le (by simp)) hf
  simp only [C.pd_z hb v hlr, form, y, mapHom_oneForm, ← oneForm_sub, ← oneForm_smul,
    map_mul, map_sub]
  simp only [Algebra.smul_def]

theorem cov_square (hb : Tame b) (l : ℤ) {f : (ℤ → ℝ) → Gr A} (hf : GCD 2 f) (v : ℤ → ℝ) :
    let a := fun x => mapHom (algebraMap ℝ A) (C.form b l x)
    cov a (cov a f) v = mapHom (algebraMap ℝ A) (C.omega b l v) * f v := by
  have ha := (C.gcd_form hb l).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hc : Continuous (algebraMap ℝ A) := (algebraMapCLM ℝ A).continuous
  dsimp only
  rw [cov_sq (ha.mapHom _ hc) (fun x => by rw [bar_mapHom,form,bar_oneForm,map_neg])
    (fun x => central_mapHom _) hf, d_mapHom _ hc ha]
  rfl

end Bost.An.Conn
