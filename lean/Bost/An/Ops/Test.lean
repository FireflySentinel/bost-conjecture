import Bost.An.Ops.State

/-! # The common domain of all finite words in exterior differentiation and integration -/
noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {C : Conn H} {p : H → A} {F G : State H A}

/-- Two descriptions of the same row within the unit time window. -/
structure Row.Same (j k : Row H) (l : ℤ) : Prop where
  marks : j.I = k.I
  start : l ≤ 0
  past : j.v l ≤ j.v 0 - 1
  past' : k.v l ≤ k.v 0 - 1
  times : ∀ i, l < i → i ≤ 0 → j.v i = k.v i
  letters : ∀ i, l < i → i ≤ 0 → j.c⁻¹ * j.x.b i = k.c⁻¹ * k.x.b i

structure Test (C : Conn H) (p : H → A) (F : State H A) (L : ℝ)
    (r d e : Row H → A) : Prop where
  read : ∀ j, F.read j = r j
  smooth : ∀ x c, GCD 2 (F x c)
  top : ∀ x c v, L ≤ v 0 → F x c v = 0
  recent : ∀ j : Row H, ∀ i ∈ j.I, j.v i ≤ j.v 0 - 1 → r j = 0
  locality : ∀ j k : Row H, ∀ l, j.Same k l → r j = r k
  face : ∀ (j : Row H) g, seam (F.front j.x g) j.v j.I = F j.x g j.v j.I
  corner : ∀ j : Row H, HasSum (fun g => p (j.c⁻¹*g) * F j.x g j.v j.I) (r j)
  diff : ∀ j : Row H, d j = cov (C.liftForm A j.x.b 0) (F j.x j.c) j.v j.I
  integral : ∀ (j : Row H) B, L ≤ B → j.v 0 < B →
    HasSum (fun g => p (j.c⁻¹*g) * F.segment C B j.x g j.v j.I) (e j)
  normal : ∀ (j : Row H) B, L ≤ B → j.v 0 < B → ∀ i ∈ j.I,
    Normal (fun g => p (j.c⁻¹*g)) (F.segment C B j.x) j.v i (j.I.erase i)

namespace Test
variable {L M : ℝ} {r d e r' d' e' : Row H → A}
variable (a : Test C p F L r d e) (b : Test C p G M r' d' e')

theorem zero (C : Conn H) (p : H → A) : Test C p 0 0 0 0 0 where
  read _ := rfl
  smooth _ _ := GCD.const _
  top _ _ _ _ := rfl
  recent _ _ _ _ := rfl
  locality _ _ _ _ := rfl
  face j g := by simp [seam,State.front,pull]
  corner j := by simp
  diff j := by simp [cov,d_apply,pd_const]
  integral j B _ _ := by simp [State.segment,segInt,fiber,State.transport,Conn.along,
    State.front,pull]
  normal j B _ _ i hi := by
    refine ⟨0,summable_zero,Eventually.of_forall fun t g => ?_⟩
    simp [State.segment,segInt,fiber,State.transport,Conn.along,State.front,pull,pd_const]

include a in
theorem gcd (x : History H) (g : H) : GCD 1 (F.transport C x g) :=
  C.along_cd (x.tame_extend g) (((a.smooth _ _).pull _).of_le (by norm_num))

include a b in
theorem segment_sub (x : History H) (g : H) (v : ℤ → ℝ) (B : ℝ) (I : Finset ℤ) :
    (F-G).segment C B x g v I = F.segment C B x g v I - G.segment C B x g v I := by
  have h (v : ℤ → ℝ) : (F-G).transport C x g v = F.transport C x g v -
      G.transport C x g v := by
    simp only [State.transport,Conn.along,State.front,pull,Pi.sub_apply,map_sub,smul_sub]
  have hi {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) :=
    ((hf (insert 1 I)).differentiable_update le_rfl 1 v).continuous.intervalIntegrable (v 0) B
      (μ := MeasureTheory.volume)
  simp only [State.segment,segInt,fiber,mk_apply,h,Gr.sub_apply]
  rw [intervalIntegral.integral_sub (hi (a.gcd x g)) (hi (b.gcd x g)),smul_sub]

include a b in
theorem sub [CompleteSpace A] : Test C p (F-G) (max L M) (r-r') (d-d') (e-e') where
  read j := by rw [Pi.sub_apply,← a.read,← b.read]; rfl
  smooth x c := (a.smooth x c).sub (b.smooth x c)
  top x c v h := by simp [a.top x c v (le_trans (le_max_left _ _) h),
    b.top x c v (le_trans (le_max_right _ _) h)]
  recent j i hi hv := by rw [Pi.sub_apply,a.recent j i hi hv,b.recent j i hi hv,sub_zero]
  locality j k l h := by rw [Pi.sub_apply,Pi.sub_apply,a.locality j k l h,b.locality j k l h]
  face j g := by
    have hl := a.face j g
    have hr := b.face j g
    simp only [seam, State.front,pull,Pi.sub_apply,map_sub,Gr.sub_apply] at *
    rw [← hl,← hr]
    split <;> abel
  corner j := (a.corner j |>.sub (b.corner j)).congr_fun fun g => mul_sub _ _ _
  diff j := by
    rw [Pi.sub_apply,a.diff,b.diff]
    change _ = cov _ (fun v => F j.x j.c v - G j.x j.c v) _ _
    rw [cov,cov,cov,d_sub ((a.smooth _ _).of_le (by norm_num)) ((b.smooth _ _).of_le (by norm_num)),mul_sub]
    simp only [Gr.add_apply,Gr.sub_apply]; abel
  integral j B h hv := by
    obtain ⟨hl,hr⟩ := max_le_iff.mp h
    refine ((a.integral j B hl hv).sub (b.integral j B hr hv)).congr_fun fun g => ?_
    rw [a.segment_sub b,mul_sub]
  normal j B h hv i hi := by
    obtain ⟨hl,hr⟩ := max_le_iff.mp h
    obtain ⟨m,sm,hm⟩ := a.normal j B hl hv i hi
    obtain ⟨n,sn,hn⟩ := b.normal j B hr hv i hi
    refine ⟨m+n,sm.add sn,?_⟩
    have hc : Continuous (fun t => update j.v i t 0) := by
      by_cases hi' : 0 = i <;> simp [hi'] <;> fun_prop
    have hB : ∀ᶠ t in 𝓝 (j.v i), update j.v i t 0 < B :=
      (isOpen_lt hc continuous_const).eventually_mem (by simpa using hv)
    filter_upwards [hm,hn,hB] with t ht ht' hb g
    have hd := (segInt_deriv (a.gcd j.x g) _ hb.le (j.I.erase i) (j.old i hi)).sub
      (segInt_deriv (b.gcd j.x g) _ hb.le (j.I.erase i) (j.old i hi))
    have he : pd i (fun z => (F-G).segment C B j.x g z (j.I.erase i)) (update j.v i t) =
        pd i (fun z => F.segment C B j.x g z (j.I.erase i)) (update j.v i t) -
        pd i (fun z => G.segment C B j.x g z (j.I.erase i)) (update j.v i t) := by
      simp_rw [a.segment_sub b]
      exact hd.deriv
    rw [he,mul_sub]
    exact (norm_sub_le _ _).trans (add_le_add (ht g) (ht' g))

include a b in
theorem unique (hr : r = r') : d = d' ∧ e = e' := by
  have he (x : History H) (c : H) (v : ℤ → ℝ) (hv : Ordered v) (I : Finset ℤ)
      (hI : ∀ i ∈ I, i ≤ 0) : F x c v I = G x c v I :=
    (a.read ⟨x,c,v,hv,I,hI⟩).trans (hr ▸ (b.read ⟨x,c,v,hv,I,hI⟩).symm)
  constructor
  · funext j
    rw [a.diff,b.diff,cov,cov,Gr.add_apply,Gr.add_apply]
    congr 1
    · rw [d_apply,d_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [j.hv.perturb i (j.old i hi)] with t ht
      exact he _ _ _ ht _ fun k hk => j.old k (Finset.mem_of_mem_erase hk)
    exact Gr.mul_congr (fun _ _ => rfl) (fun J hJ => he _ _ _ j.hv J fun k hk => j.old k (hJ hk))
  · funext j
    let B := max (max L M) (j.v 0 + 1)
    have hB : j.v 0 < B := lt_of_lt_of_le (by linarith : j.v 0 < j.v 0 + 1) le_sup_right
    apply (a.integral j B (le_sup_of_le_left le_sup_left) hB).unique
    refine (b.integral j B (le_sup_of_le_left le_sup_right) hB).congr_fun fun g => ?_
    simp only [State.segment,segInt,fiber,Gr.mk_apply]
    congr 2
    apply intervalIntegral.integral_congr_Ioo_of_le hB.le
    intro t ht
    simp only [State.transport,Conn.along,Gr.smul_apply,State.front,pull,push_shift_apply]
    congr 1
    apply he _ _ _ (j.hv.advance ht.1)
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_insert.mp hk with rfl|hk
    · omega
    have := j.old _ hk
    omega

end Test
end Bost.An.Ops
