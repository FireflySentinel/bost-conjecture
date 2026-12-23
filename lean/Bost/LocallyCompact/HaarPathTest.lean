module

public import Bost.LocallyCompact.HaarPathDomain
public import Bost.An.Ops.Reset
public import Bost.An.Rows.Supported

@[expose] public section

noncomputable section
open Function Filter MeasureTheory Topology

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Gr

variable {H : Type*} [Group H] {M A : Type*} [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

structure HaarPathTest (C : Conn H) (μ : Measure M) (g : H → M → H)
    (W : H → M → A →L[ℝ] A) (F : State H A) (L : ℝ) (r d e : Row H → A) : Prop where
  read : ∀ j, F.read j = r j
  smooth : ∀ x c, GCD 2 (F x c)
  supported : Supported F
  top : ∀ x c v, L ≤ v 0 → F x c v = 0
  face : ∀ (j : Row H) t, seam (F.front j.x (g j.c t)) j.v j.I = F j.x (g j.c t) j.v j.I
  corner : ∀ j : Row H, Integrable (fun t => W j.c t (F j.x (g j.c t) j.v j.I)) μ ∧
    (∫ t, W j.c t (F j.x (g j.c t) j.v j.I) ∂μ) = r j
  diff : ∀ j : Row H, d j = cov (C.liftForm A j.x.b 0) (F j.x j.c) j.v j.I
  integral : ∀ (j : Row H) B, L ≤ B → j.v 0 < B →
    Integrable (fun t => W j.c t (F.segment C B j.x (g j.c t) j.v j.I)) μ ∧
      (∫ t, W j.c t (F.segment C B j.x (g j.c t) j.v j.I) ∂μ) = e j
  derivative : ∀ (j : Row H) B, L ≤ B → j.v 0 < B → ∀ i ∈ j.I,
    AEStronglyMeasurable (fun t => W j.c t (pd i (fun z => F.segment C B j.x (g j.c t) z (j.I.erase i)) j.v)) μ
  dominated : ∀ (j : Row H) B, L ≤ B → j.v 0 < B → ∀ i ∈ j.I,
    ∃ m : M → ℝ, Integrable m μ ∧ ∀ᶠ s in 𝓝 (j.v i), ∀ t,
      ‖W j.c t (pd i (fun z => F.segment C B j.x (g j.c t) z (j.I.erase i)) (update j.v i s))‖ ≤ m t

namespace HaarPathTest

variable {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}
  {F G : State H A} {L K : ℝ} {r d e r' d' e' : Row H → A}
  (p : HaarPathTest C μ g W F L r d e) (q : HaarPathTest C μ g W G K r' d' e')

omit [CompleteSpace A] in
include p in
theorem firstSmooth (x : History H) (c : H) : GCD 1 (F x c) :=
  (p.smooth x c).of_le (by norm_num)

omit [CompleteSpace A] in
protected theorem zero : HaarPathTest C μ g W 0 0 0 0 0 where
  read _ := rfl
  smooth _ _ := GCD.const _
  supported _ _ := ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  top _ _ _ _ := rfl
  face j t := by simp [seam,State.front,pull]
  corner j := by simp
  diff j := by simp [cov,d_apply,pd_const]
  integral j B _ _ := by simp [State.segment,segInt,fiber,State.transport,Conn.along,State.front,pull]
  derivative j B _ _ i _ := by
    simpa [State.segment,segInt,fiber,State.transport,Conn.along,State.front,pull,pd_const] using
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : M => (0:A)) μ)
  dominated j B _ _ i _ := by
    refine ⟨0,integrable_zero _ _ _,Eventually.of_forall fun _ _ => ?_⟩
    simp [State.segment,segInt,fiber,State.transport,Conn.along,State.front,pull,pd_const]

omit [CompleteSpace A] in
include p in
private theorem smooth_transport (x : History H) (c : H) : GCD 1 (F.transport C x c) :=
  C.along_cd (x.tame_extend c) ((p.firstSmooth _ _).pull _)

omit [CompleteSpace A] in
include p q in
private theorem segment_sub (x : History H) (c : H) (v : ℤ → ℝ) (B : ℝ) (I : Finset ℤ) :
    (F-G).segment C B x c v I = F.segment C B x c v I - G.segment C B x c v I := by
  have h (v : ℤ → ℝ) : (F-G).transport C x c v = F.transport C x c v-G.transport C x c v := by
    simp only [State.transport,Conn.along,State.front,pull,Pi.sub_apply,map_sub,smul_sub]
  have hi {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) :=
    ((hf (insert 1 I)).differentiable_update le_rfl 1 v).continuous.intervalIntegrable (v 0) B (μ := volume)
  simp only [State.segment,segInt,fiber,mk_apply,h,Gr.sub_apply]
  rw [intervalIntegral.integral_sub (hi (p.smooth_transport x c)) (hi (q.smooth_transport x c)),smul_sub]

include p q in
private theorem segment_derivative_sub (j : Row H) (B : ℝ) (i : ℤ) (hi : i ∈ j.I) (t : M)
    (s : ℝ) (hs : update j.v i s 0 ≤ B) :
    W j.c t (pd i (fun z => (F-G).segment C B j.x (g j.c t) z (j.I.erase i)) (update j.v i s)) =
    W j.c t (pd i (fun z => F.segment C B j.x (g j.c t) z (j.I.erase i)) (update j.v i s)) -
    W j.c t (pd i (fun z => G.segment C B j.x (g j.c t) z (j.I.erase i)) (update j.v i s)) := by
  rw [← map_sub]
  congr 1
  have hF := segInt_deriv (p.smooth_transport j.x (g j.c t)) _ hs (j.I.erase i) (j.old i hi)
  have hG := segInt_deriv (q.smooth_transport j.x (g j.c t)) _ hs (j.I.erase i) (j.old i hi)
  simp_rw [p.segment_sub q]
  exact (hF.sub hG).deriv

include p q in
protected theorem sub : HaarPathTest C μ g W (F-G) (max L K) (r-r') (d-d') (e-e') where
  read j := by rw [Pi.sub_apply,← p.read,← q.read]; rfl
  smooth x c := (p.smooth x c).sub (q.smooth x c)
  supported x c := (p.supported x c).sub (q.supported x c)
  top x c v h := by simp [p.top x c v ((le_max_left _ _).trans h),q.top x c v ((le_max_right _ _).trans h)]
  face j t := by
    have hF := p.face j t
    have hG := q.face j t
    simp only [seam,State.front,pull,Pi.sub_apply,map_sub,Gr.sub_apply] at *
    rw [← hF,← hG]
    split <;> abel
  corner j := by
    have hp := p.corner j
    have hq := q.corner j
    simp only [Pi.sub_apply,Gr.sub_apply,map_sub]
    exact ⟨hp.1.sub hq.1,by rw [integral_sub hp.1 hq.1,hp.2,hq.2]⟩
  diff j := by
    rw [Pi.sub_apply,p.diff,q.diff]
    change _ = cov _ (fun v => F j.x j.c v-G j.x j.c v) _ _
    rw [cov,cov,cov,d_sub (p.firstSmooth _ _) (q.firstSmooth _ _),mul_sub]
    simp only [Gr.add_apply,Gr.sub_apply]; abel
  integral j B h hv := by
    obtain ⟨hL,hK⟩ := max_le_iff.mp h
    have hp := p.integral j B hL hv
    have hq := q.integral j B hK hv
    simp_rw [p.segment_sub q,map_sub]
    exact ⟨hp.1.sub hq.1,by rw [integral_sub hp.1 hq.1,hp.2,hq.2]; rfl⟩
  derivative j B h hv i hi := by
    obtain ⟨hL,hK⟩ := max_le_iff.mp h
    have he t := p.segment_derivative_sub q j B i hi t (j.v i) (by simpa using hv.le)
    simp only [update_eq_self] at he
    simp_rw [he]
    exact (p.derivative j B hL hv i hi).sub (q.derivative j B hK hv i hi)
  dominated j B h hv i hi := by
    obtain ⟨hL,hK⟩ := max_le_iff.mp h
    obtain ⟨m,hm,hFm⟩ := p.dominated j B hL hv i hi
    obtain ⟨n,hn,hGn⟩ := q.dominated j B hK hv i hi
    refine ⟨m+n,hm.add hn,?_⟩
    have hc : Continuous (fun s => update j.v i s 0) := by
      by_cases hi' : 0 = i <;> simp [hi'] <;> fun_prop
    have hB : ∀ᶠ s in 𝓝 (j.v i), update j.v i s 0 < B :=
      (isOpen_lt hc continuous_const).eventually_mem (by simpa using hv)
    filter_upwards [hFm,hGn,hB] with s hFm hGn hs t
    rw [p.segment_derivative_sub q j B i hi t s hs.le]
    exact (norm_sub_le _ _).trans (add_le_add (hFm t) (hGn t))

omit [CompleteSpace A] in
include p q in
theorem unique (hr : r = r') : d = d' ∧ e = e' := by
  have he (x : History H) (c : H) (v : ℤ → ℝ) (hv : Ordered v) (I : Finset ℤ)
      (hI : ∀ i ∈ I, i ≤ 0) : F x c v I = G x c v I :=
    (p.read ⟨x,c,v,hv,I,hI⟩).trans (hr ▸ (q.read ⟨x,c,v,hv,I,hI⟩).symm)
  constructor
  · funext j
    rw [p.diff,q.diff,cov,cov,Gr.add_apply,Gr.add_apply]
    congr 1
    · rw [d_apply,d_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [j.hv.perturb i (j.old i hi)] with s hs
      exact he _ _ _ hs _ fun k hk => j.old k (Finset.mem_of_mem_erase hk)
    exact Gr.mul_congr (fun _ _ => rfl) (fun J hJ => he _ _ _ j.hv J fun k hk => j.old k (hJ hk))
  · funext j
    let B := max (max L K) (j.v 0+1)
    have hB : j.v 0 < B := lt_of_lt_of_le (by linarith : j.v 0 < j.v 0+1) le_sup_right
    rw [← (p.integral j B (le_sup_of_le_left le_sup_left) hB).2,
      ← (q.integral j B (le_sup_of_le_left le_sup_right) hB).2]
    apply integral_congr_ae
    refine ae_of_all _ fun t => congrArg (W j.c t) ?_
    simp only [State.segment,segInt,fiber,Gr.mk_apply]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hB.le
    intro s hs
    simp only [State.transport,Conn.along,Gr.smul_apply,State.front,pull,push_shift_apply]
    congr 1
    apply he _ _ _ (j.hv.advance hs.1)
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_insert.mp hk with rfl|hk
    · omega
    have := j.old _ hk
    omega

end HaarPathTest

def HaarPathStable (C : Conn H) (μ : Measure M) (g : H → M → H)
    (W : H → M → A →L[ℝ] A) (r : Row H → A) : Prop :=
  ∃ T : List (Option Bool) → Row H → A, T [] = r ∧
    ∀ w, ∃ F L, HaarPathTest C μ g W F L (T w) (T (some false::w)) (T (some true::w)) ∧ Reset (T w) (T (none::w))

namespace HaarPathStable

variable {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

omit [CompleteSpace A] in
protected theorem zero : HaarPathStable C μ g W 0 :=
  ⟨fun _ => 0,rfl,fun _ => ⟨0,0,HaarPathTest.zero,Reset.zero⟩⟩

protected theorem sub {r s : Row H → A} (hr : HaarPathStable C μ g W r) (hs : HaarPathStable C μ g W s) :
    HaarPathStable C μ g W (r-s) := by
  obtain ⟨T,rfl,hT⟩ := hr
  obtain ⟨S,rfl,hS⟩ := hs
  refine ⟨T-S,rfl,fun w => ?_⟩
  obtain ⟨F,L,hF⟩ := hT w
  obtain ⟨G,K,hG⟩ := hS w
  exact ⟨_,_,hF.1.sub hG.1,hF.2.sub hG.2⟩

end HaarPathStable

def haarPathSpace (C : Conn H) (μ : Measure M) (g : H → M → H)
    (W : H → M → A →L[ℝ] A) : AddSubgroup (Row H → A) where
  carrier := {r | HaarPathStable C μ g W r}
  zero_mem' := HaarPathStable.zero
  neg_mem' := fun {r} h => by
    change HaarPathStable C μ g W (-r)
    simpa using HaarPathStable.zero.sub h
  add_mem' := fun {r s} hr hs => by
    change HaarPathStable C μ g W (r+s)
    simpa using hr.sub (HaarPathStable.zero.sub hs)

namespace haarPathSpace

variable {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

theorem realize (u : haarPathSpace C μ g W) : ∃ F L, ∃ d e : haarPathSpace C μ g W,
    HaarPathTest C μ g W F L u.val d.val e.val := by
  obtain ⟨T,h,hT⟩ := u.property
  have hs (i : Option Bool) : HaarPathStable C μ g W (T [i]) :=
    ⟨fun w => T (w++[i]),rfl,fun w => hT (w++[i])⟩
  obtain ⟨F,L,hF⟩ := hT []
  exact ⟨F,L,⟨_,hs (some false)⟩,⟨_,hs (some true)⟩,h ▸ hF.1⟩

theorem realize_reset (u : haarPathSpace C μ g W) : ∃ s : haarPathSpace C μ g W, Reset u.val s.val := by
  obtain ⟨T,h,hT⟩ := u.property
  have hs : HaarPathStable C μ g W (T [none]) :=
    ⟨fun w => T (w++[none]),rfl,fun w => hT (w++[none])⟩
  obtain ⟨_,_,hF⟩ := hT []
  exact ⟨⟨_,hs⟩,h ▸ hF.2⟩

def rep (u : haarPathSpace C μ g W) := (realize u).choose
def limit (u : haarPathSpace C μ g W) := (realize u).choose_spec.choose
def diff (u : haarPathSpace C μ g W) := (realize u).choose_spec.choose_spec.choose
def intg (u : haarPathSpace C μ g W) := (realize u).choose_spec.choose_spec.choose_spec.choose

theorem test (u : haarPathSpace C μ g W) : HaarPathTest C μ g W (rep u) (limit u) u.val (diff u).val (intg u).val :=
  (realize u).choose_spec.choose_spec.choose_spec.choose_spec

theorem add (u v : haarPathSpace C μ g W) : diff (u+v) = diff u+diff v ∧ intg (u+v) = intg u+intg v := by
  have h := ((test (u+v)).sub (test v)).unique (test u) (congrArg Subtype.val (add_sub_cancel_right u v))
  exact ⟨sub_eq_iff_eq_add.mp (Subtype.ext h.1),sub_eq_iff_eq_add.mp (Subtype.ext h.2)⟩

def D : AddMonoid.End (haarPathSpace C μ g W) := AddMonoidHom.mk' diff (fun u v => (add u v).1)
def E : AddMonoid.End (haarPathSpace C μ g W) := AddMonoidHom.mk' intg (fun u v => (add u v).2)

variable (C μ g W)

def domain : HaarPathDomain (U := haarPathSpace C μ g W) C μ g W where
  F := rep
  zero j := (test _).read j
  add u v j := by rw [(test _).read,(test _).read,(test _).read]; rfl
  separate u v h := Subtype.ext (funext fun j => ((test u).read j).symm.trans ((h j).trans ((test v).read j)))
  smooth u := (test u).firstSmooth
  limit := limit
  top u := (test u).top
  face u := (test u).face
  corner u j := by rw [(test _).read]; exact (test u).corner j
  d := D
  e := E
  diff u j := ((test _).read j).trans ((test u).diff j)
  integral u j B h hB := by rw [(test _).read]; exact (test u).integral j B h hB
  derivative u := (test u).derivative
  dominated u := (test u).dominated

end haarPathSpace
end Bost.LocallyCompact
