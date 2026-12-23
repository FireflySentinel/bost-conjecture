module

public import Bost.LocallyCompact.HaarCovariantIntegral
public import Bost.LocallyCompact.HaarPathCalculus

@[expose] public section

noncomputable section
open Function Filter MeasureTheory Topology

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Gr

variable {H : Type*} [Group H] {M A U : Type*} [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [AddCommGroup U]

structure HaarPathDomain (C : Conn H) (μ : Measure M) (g : H → M → H) (W : H → M → A →L[ℝ] A) where
  F : U → State H A
  zero : ∀ j : Row H, (F 0).read j = 0
  add : ∀ u v (j : Row H), (F (u+v)).read j = (F u).read j + (F v).read j
  separate : ∀ u v, (∀ j : Row H, (F u).read j = (F v).read j) → u = v
  smooth : ∀ u x c, GCD 1 (F u x c)
  limit : U → ℝ
  top : ∀ u x c v, limit u ≤ v 0 → F u x c v = 0
  face : ∀ u (j : Row H) t, seam ((F u).front j.x (g j.c t)) j.v j.I = F u j.x (g j.c t) j.v j.I
  corner : ∀ u (j : Row H), Integrable (fun t => W j.c t (F u j.x (g j.c t) j.v j.I)) μ ∧
    (∫ t, W j.c t (F u j.x (g j.c t) j.v j.I) ∂μ) = (F u).read j
  d : AddMonoid.End U
  e : AddMonoid.End U
  diff : ∀ u (j : Row H),
    (F (d u)).read j = cov (C.liftForm A j.x.b 0) (F u j.x j.c) j.v j.I
  integral : ∀ u (j : Row H) B, limit u ≤ B → j.v 0 < B →
    Integrable (fun t => W j.c t ((F u).segment C B j.x (g j.c t) j.v j.I)) μ ∧
      (∫ t, W j.c t ((F u).segment C B j.x (g j.c t) j.v j.I) ∂μ) = (F (e u)).read j
  derivative : ∀ u (j : Row H) B, limit u ≤ B → j.v 0 < B → ∀ i ∈ j.I,
    AEStronglyMeasurable (fun t => W j.c t (pd i (fun z => (F u).segment C B j.x (g j.c t) z (j.I.erase i)) j.v)) μ
  dominated : ∀ u (j : Row H) B, limit u ≤ B → j.v 0 < B → ∀ i ∈ j.I,
    ∃ m : M → ℝ, Integrable m μ ∧ ∀ᶠ s in 𝓝 (j.v i), ∀ t,
      ‖W j.c t (pd i (fun z => (F u).segment C B j.x (g j.c t) z (j.I.erase i)) (update j.v i s))‖ ≤ m t

namespace HaarPathDomain

variable {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}
  (q : HaarPathDomain (U := U) C μ g W)

def upper (j : Row H) (u : U) := max (max (q.limit u) (q.limit (q.d u))) (j.v 0+1)

omit [CompleteSpace A] in
theorem le_upper (j : Row H) (u : U) :
    q.limit u ≤ q.upper j u ∧ q.limit (q.d u) ≤ q.upper j u ∧ j.v 0 < q.upper j u := by
  unfold upper
  exact ⟨le_sup_of_le_left le_sup_left,le_sup_of_le_left le_sup_right,
    lt_of_lt_of_le (by linarith : j.v 0 < j.v 0+1) le_sup_right⟩

def row (j : Row H) : U →+ A where
  toFun u := (q.F u).read j
  map_zero' := q.zero j
  map_add' u v := q.add u v j

def step (j : Row H) (u : U) (t : M) : Step H A where
  b := j.x.extend (g j.c t)
  tame := j.x.tame_extend (g j.c t)
  last := by simp [History.extend]
  g := 1
  v := j.v
  I := j.I
  old i hi := by have := j.old i hi; omega
  B := q.upper j u
  bound := (q.le_upper j u).2.2.le
  f := q.F u (j.x.next (g j.c t)) (g j.c t)
  smooth := q.smooth _ _ _
  top := by
    rw [pull,push_shift_apply,q.top,Gr.zero_apply]
    change q.limit u ≤ update j.v 1 (q.upper j u) (0+1)
    simpa using (q.le_upper j u).1
  weight := (W j.c t).toLinearMap.toAddMonoidHom

omit [CompleteSpace A] in
theorem face_integral (j : Row H) (u : U) :
    Integrable (fun t => (q.step j u t).face) μ ∧
      (∫ t, (q.step j u t).face ∂μ) = q.row j u := by
  have he (t : M) : (q.step j u t).face = W j.c t (q.F u j.x (g j.c t) j.v j.I) := by
    change W j.c t (seam ((q.F u).front j.x (g j.c t)) j.v j.I) = _
    rw [q.face]
  simp_rw [he]
  exact q.corner u j

omit [CompleteSpace A] in
theorem ed_integral (j : Row H) (u : U) :
    Integrable (fun t => (q.step j u t).ed C) μ ∧
      (∫ t, (q.step j u t).ed C ∂μ) = q.row j (q.e (q.d u)) := by
  obtain ⟨_,hd,hv⟩ := q.le_upper j u
  have he (t : M) : (q.step j u t).ed C = W j.c t ((q.F (q.d u)).segment C (q.upper j u) j.x (g j.c t) j.v j.I) := by
    have ht : (q.step j u t).terminal = (j.x.next (g j.c t)).b := by
      funext i
      change 1 * j.x.extend (g j.c t) (i+1) = _
      rw [one_mul]; rfl
    rw [Step.ed,ht]
    change W j.c t (segInt (q.upper j u)
      (C.along (j.x.extend (g j.c t)) (pull (Reidx.shift 1)
        (cov (C.liftForm A (j.x.next (g j.c t)).b 0) (q.F u (j.x.next (g j.c t)) (g j.c t))))) j.v j.I) = _
    simp only [State.segment,State.transport,State.front,segInt,fiber,Gr.mk_apply]
    congr 2
    apply intervalIntegral.integral_congr_Ioo_of_le hv.le
    intro s hs
    simp only [Conn.along,Gr.smul_apply,pull,push_shift_apply]
    congr 1
    symm
    exact q.diff u ⟨j.x.next (g j.c t),g j.c t,_,j.hv.advance hs.1,_,by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      rcases Finset.mem_insert.mp hk with rfl|hk
      · omega
      have := j.old _ hk
      omega⟩
  simp_rw [he]
  exact q.integral (q.d u) j _ hd hv

theorem de_integral (j : Row H) (u : U) :
    Integrable (fun t => (q.step j u t).de C) μ ∧
      (∫ t, (q.step j u t).de C ∂μ) = q.row j (q.d (q.e u)) := by
  obtain ⟨hl,_,hv⟩ := q.le_upper j u
  change Integrable (fun t => (q.step j u t).de C) μ ∧
    (∫ t, (q.step j u t).de C ∂μ) = (q.F (q.d (q.e u))).read j
  rw [q.diff]
  exact cov_segment_integral C j.x (g j.c) (W j.c)
    (fun t => C.along_cd (j.x.tame_extend (g j.c t)) ((q.smooth _ _ _).pull _)) j.hv j.old hv
    (fun z hz hb J hJ => (q.integral u ⟨j.x,j.c,z,hz,J,fun i hi => j.old i (hJ hi)⟩ _ hl hb).1)
    (fun z hz hb J hJ => (q.integral u ⟨j.x,j.c,z,hz,J,fun i hi => j.old i (hJ hi)⟩ _ hl hb).2)
    (q.derivative u j _ hl hv) (q.dominated u j _ hl hv)

def y : AddMonoid.End U := q.d*q.e + q.e*q.d + 1

theorem bend_integral (j : Row H) (u : U) :
    Integrable (fun t => (q.step j u t).y C) μ ∧
      (∫ t, (q.step j u t).y C ∂μ) = q.row j (q.y u) := by
  have he (t : M) : (q.step j u t).y C =
      (q.step j u t).de C+(q.step j u t).ed C+(q.step j u t).face := by
    rw [Step.stokes,sub_add_cancel]
  simp_rw [he]
  have hde := q.de_integral j u
  have hed := q.ed_integral j u
  have hf := q.face_integral j u
  refine ⟨(hde.1.add hed.1).add hf.1, ?_⟩
  change _ = q.row j (q.d (q.e u)+q.e (q.d u)+u)
  have h := integral_add (hde.1.add hed.1) hf.1
  simp only [Pi.add_apply] at h
  rw [h,integral_add hde.1 hed.1,hde.2,hed.2,hf.2,map_add,map_add]

def integralPaths : IntegralPaths (A := A) (J := Row H) C q.d μ where
  e := q.e
  y := q.y
  row := q.row
  separate := q.separate
  step := q.step
  int_face j u := (q.face_integral j u).1
  int_de j u := (q.de_integral j u).1
  int_ed j u := (q.ed_integral j u).1
  int_bend j u := (q.bend_integral j u).1
  face j u := (q.face_integral j u).2
  de j u := (q.de_integral j u).2
  ed j u := (q.ed_integral j u).2
  bend j u := (q.bend_integral j u).2

end HaarPathDomain
end Bost.LocallyCompact
