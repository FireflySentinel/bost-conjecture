module

public import OAI.RingTheory.BassTrace.RegularRepresentation

@[expose] public section

noncomputable section
open scoped Classical ComplexInnerProductSpace
open OAI.TorsionFreeBass.Regular

namespace Bost.Corollaries

variable {G : Type*} [Group G]

def RightInvariant (T : Hilbert G →L[ℂ] Hilbert G) : Prop :=
  ∀ g x, T (rightShift g x) = rightShift g (T x)

theorem RightInvariant.apply_delta {T : Hilbert G →L[ℂ] Hilbert G} (hT : RightInvariant T)
    (g : G) : T (delta g) = rightShift g (T (delta 1)) := by
  simpa only [rightShift_delta, one_mul] using hT g (delta 1)

theorem RightInvariant.hasSum_apply {S : Hilbert G →L[ℂ] Hilbert G} (hS : RightInvariant S)
    (t : Hilbert G) : HasSum (fun g => t g * S (delta 1) g⁻¹) (S t 1) := by
  have h := ((lp.hasSum_single (E := fun _ : G => ℂ) (p := 2) (by norm_num) t).mapL S).mapL
    (lp.evalCLM ℂ (fun _ : G => ℂ) 2 (1 : G))
  have e (g : G) : lp.evalCLM ℂ (fun _ : G => ℂ) 2 (1 : G) (S (lp.single 2 g (t g))) =
      t g * S (delta 1) g⁻¹ := by
    have hs : lp.single 2 g (t g) = t g • delta g := by
      rw [delta, ← lp.single_smul, smul_eq_mul, mul_one]
    change S (lp.single 2 g (t g)) 1 = _
    rw [hs, map_smul, hS.apply_delta]
    simp
  have hv : lp.evalCLM ℂ (fun _ : G => ℂ) 2 (1 : G) (S t) = S t 1 := rfl
  simp only [e, hv] at h
  exact h

theorem trace_comm {S T : Hilbert G →L[ℂ] Hilbert G} (hS : RightInvariant S)
    (hT : RightInvariant T) : S (T (delta 1)) 1 = T (S (delta 1)) 1 := by
  rw [(hS.hasSum_apply _).tsum_eq.symm, (hT.hasSum_apply _).tsum_eq.symm,
    ← (Equiv.inv G).tsum_eq (fun g => S (delta 1) g * T (delta 1) g⁻¹)]
  exact tsum_congr fun g => by simp only [Equiv.inv_apply, inv_inv]; ring

theorem idempotent_trace {E : Hilbert G →L[ℂ] Hilbert G} (hE : RightInvariant E)
    (hEE : ∀ x, E (E x) = E x) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ E (delta 1) 1 = r ∧ (r = 0 → ∀ x, E x = 0) := by
  let M : Submodule ℂ (Hilbert G) := (E - 1).ker
  have memM (x : Hilbert G) : x ∈ M ↔ E x = x := by
    change (E - 1) x = 0 ↔ _
    simp only [sub_apply, one_apply_eq_self, sub_eq_zero]
  let P := M.starProjection
  have hEP (x : Hilbert G) : E (P x) = P x := (memM _).mp (M.starProjection_apply_mem x)
  have hPE (x : Hilbert G) : P (E x) = E x :=
    Submodule.starProjection_eq_self_iff.mpr ((memM _).mpr (hEE x))
  have hM (g : G) (x : Hilbert G) (hx : x ∈ M) : rightShift g x ∈ M := by
    apply (memM _).mpr
    rw [hE, (memM x).mp hx]
  have hP : RightInvariant P := projection_rightShift M hM
  have htr : E (delta 1) 1 = P (delta 1) 1 := by
    have h := trace_comm hE hP
    rw [hPE, hEP] at h
    exact h.symm
  have hPP : P (P (delta 1)) = P (delta 1) :=
    Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem _)
  have hnorm : P (delta 1) 1 = ((‖P (delta 1)‖ ^ 2 : ℝ) : ℂ) := by
    calc P (delta 1) 1 = inner ℂ (delta 1) (P (P (delta 1))) := by rw [hPP, inner_delta]
      _ = inner ℂ (P (delta 1)) (P (delta 1)) :=
        (M.inner_starProjection_left_eq_right _ _).symm
      _ = _ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  refine ⟨‖P (delta 1)‖ ^ 2, sq_nonneg _, ?_, htr.trans hnorm, ?_⟩
  · have h1 : ‖P (delta 1)‖ ≤ 1 := by
      refine (M.norm_starProjection_apply_le _).trans_eq ?_
      rw [delta, lp.norm_single (by norm_num), norm_one]
    nlinarith [norm_nonneg (P (delta 1))]
  · intro hr x
    have hPδ : P (delta 1) = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hr
      exact norm_eq_zero.mp this
    have hPδg (g : G) : P (delta g) = 0 := by
      rw [hP.apply_delta, hPδ, map_zero]
    have hPx (y : Hilbert G) : P y = 0 := by
      ext g
      have h := M.inner_starProjection_left_eq_right (delta g) y
      rw [hPδg, inner_zero_left, inner_delta] at h
      exact h.symm
    rw [← hPE, hPx]

theorem norm_leftRegular_le (g : G) : ‖leftRegular g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [leftRegular_apply, LinearIsometryEquiv.norm_map, one_mul]

theorem summable_norm_smul_leftRegular {a : G → ℂ} (ha : Summable fun g => ‖a g‖) :
    Summable fun g => ‖a g • leftRegular g‖ :=
  ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun g => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_leftRegular_le g)

def conv (a : G → ℂ) : Hilbert G →L[ℂ] Hilbert G := ∑' g, a g • leftRegular g

theorem hasSum_conv_apply {a : G → ℂ} (ha : Summable fun g => ‖a g‖) (x : Hilbert G) :
    HasSum (fun g => a g • leftShift g x) (conv a x) :=
  ((summable_norm_smul_leftRegular ha).of_norm.hasSum.mapL
    (ContinuousLinearMap.apply ℂ (Hilbert G) x))

theorem hasSum_conv_apply_apply {a : G → ℂ} (ha : Summable fun g => ‖a g‖) (x : Hilbert G)
    (k : G) : HasSum (fun g => a g * x (g⁻¹ * k)) (conv a x k) := by
  have h := (hasSum_conv_apply ha x).mapL (lp.evalCLM ℂ (fun _ : G => ℂ) 2 k)
  have hv : lp.evalCLM ℂ (fun _ : G => ℂ) 2 k (conv a x) = conv a x k := rfl
  simp only [hv] at h
  exact h

theorem conv_rightInvariant {a : G → ℂ} (ha : Summable fun g => ‖a g‖) :
    RightInvariant (conv a) := by
  intro h x
  have h1 := hasSum_conv_apply ha (rightShift h x)
  have h2 := (hasSum_conv_apply ha x).mapL ((rightShift h).toContinuousLinearEquiv :
    Hilbert G →L[ℂ] Hilbert G)
  refine h1.unique (h2.congr_fun fun g => ?_)
  simp [left_right_commute]

theorem conv_delta {a : G → ℂ} (ha : Summable fun g => ‖a g‖) (k : G) :
    conv a (delta 1) k = a k := by
  refine ((hasSum_conv_apply_apply ha (delta 1) k).tsum_eq).symm.trans ?_
  rw [tsum_eq_single k fun g hg => by simp [inv_mul_eq_one, hg]]
  simp

theorem conv_idempotent {e : G → ℂ} (he : Summable fun g => ‖e g‖)
    (hee : ∀ k, ∑' h, e h * e (h⁻¹ * k) = e k) (x : Hilbert G) :
    conv e (conv e x) = conv e x := by
  have hs := summable_norm_smul_leftRegular he
  have hb (k : G) : ‖e k‖ ≤ ∑' g, ‖e g‖ := he.le_tsum k fun _ _ => norm_nonneg _
  have hc (m : G) : Summable fun h => e h * e (h⁻¹ * m) :=
    Summable.of_norm_bounded (he.mul_right (∑' g, ‖e g‖)) fun h => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  let σ : G × G ≃ G × G :=
    { toFun := fun q => (q.2, q.2⁻¹ * q.1)
      invFun := fun p => (p.1 * p.2, p.1)
      left_inv := fun q => by simp
      right_inv := fun p => by simp }
  let F : G × G → (Hilbert G →L[ℂ] Hilbert G) := fun p =>
    (e p.1 • leftRegular p.1) * (e p.2 • leftRegular p.2)
  have hFσ (q : G × G) : F (σ q) = (e q.2 * e (q.2⁻¹ * q.1)) • leftRegular q.1 := by
    simp only [F, σ, Equiv.coe_fn_mk, smul_mul_smul_comm, ← map_mul, mul_inv_cancel_left]
  have hFn : Summable fun p => ‖F p‖ := by
    refine (Summable.mul_of_nonneg (f := fun g => ‖e g‖) (g := fun g => ‖e g‖) he he
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (norm_leftRegular_le _))
      (mul_le_of_le_one_right (norm_nonneg _) (norm_leftRegular_le _))
      (by positivity) (norm_nonneg _)
  have hsσ : Summable fun q => F (σ q) := σ.summable_iff.mpr hFn.of_norm
  have hmul : conv e * conv e = conv e := by
    calc conv e * conv e = ∑' p, F p := tsum_mul_tsum_of_summable_norm hs hs
      _ = ∑' q, F (σ q) := (σ.tsum_eq F).symm
      _ = ∑' m, ∑' h, F (σ (m, h)) := hsσ.tsum_prod' fun m => by
          simp only [hFσ]
          exact (hc m).smul_const _
      _ = conv e := by
          refine tsum_congr fun m => ?_
          simp only [hFσ]
          rw [(hc m).tsum_smul_const, hee]
  exact congrArg (fun T => T x) hmul

theorem idempotent_eq_zero_or_delta {e : G → ℂ} (he : Summable fun g => ‖e g‖)
    (hee : ∀ k, ∑' h, e h * e (h⁻¹ * k) = e k) {n : ℤ} (hn : e 1 = n) :
    e = 0 ∨ e = fun k => if k = 1 then 1 else 0 := by
  let E := conv e
  have hE : RightInvariant E := conv_rightInvariant he
  have hEE : ∀ x, E (E x) = E x := conv_idempotent he hee
  obtain ⟨r, hr0, hr1, hEr, hr⟩ := idempotent_trace hE hEE
  have hδ : E (delta 1) 1 = e 1 := conv_delta he 1
  have hnr : (n : ℝ) = r := by
    have h := hn.symm.trans (hδ.symm.trans hEr)
    exact_mod_cast h
  have hn01 : n = 0 ∨ n = 1 := by
    have h0 : (0 : ℝ) ≤ n := hnr ▸ hr0
    have h1 : (n : ℝ) ≤ 1 := hnr ▸ hr1
    have h0' : 0 ≤ n := by exact_mod_cast h0
    have h1' : n ≤ 1 := by exact_mod_cast h1
    omega
  rcases hn01 with rfl | rfl
  · left
    funext k
    rw [← conv_delta he k]
    exact congrArg (fun y : Hilbert G => y k) (hr (by simpa using hnr.symm) (delta 1))
  · right
    let F := (1 : Hilbert G →L[ℂ] Hilbert G) - E
    have hF : RightInvariant F := fun g x => by
      simp only [F, sub_apply, one_apply_eq_self, hE g x, map_sub]
    have hFF : ∀ x, F (F x) = F x := fun x => by
      simp only [F, sub_apply, one_apply_eq_self, map_sub, hEE, sub_self, sub_zero]
    obtain ⟨r', -, -, hFr, hr'⟩ := idempotent_trace hF hFF
    have hF1 : F (delta 1) 1 = 0 := by
      simp only [F, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, hδ, hn,
        delta_apply, Int.cast_one]
      simp
    have h0 : r' = 0 := by
      exact Complex.ofReal_eq_zero.mp (hFr.symm.trans hF1)
    funext k
    rw [← conv_delta he k]
    have h := congrArg (fun y : Hilbert G => y k) (hr' h0 (delta 1))
    simp only [F, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_zero,
      Pi.zero_apply, sub_eq_zero] at h
    rw [← h, delta_apply]

end Bost.Corollaries
