module

public import Bost.An.Rows.SupportR

@[expose] public section

noncomputable section
open scoped ContDiff
namespace Bost.An.Rows
open Gr Ops Kernel
variable {H : Type} [Group H] {C : Conn H} {b b' : ℤ → H} {v w : ℤ → ℝ} {m : ℕ}
  {S I J : Finset ℤ}

theorem pureR_eq (hb : Tame b) (hs : ∀ i, b i ≠ b (i+1) → i ∈ S)
    (ht : ∀ i, 0 ≤ i → i ≤ (m:ℤ) → i ∈ S) (he : ∀ i ∈ S, v i = w i) :
    pureR C m I J b v = pureR C m I J b w := by
  have hz {l r : ℤ} (hl : l ∈ S) (hr : r ∈ S) :
      Based S (fun t => scalar (C.logZ b l r t)) := by
    constructor
    · intro t u e
      have ha (s : ℝ) (i : ℤ) := C.irrel t u b s i fun j hj => e j (hs j hj)
      simp only [Conn.logZ,Conn.theta,e l hl,e r hr,ha]
    · intro t K i hi _
      rw [scalar_apply,ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)]
  have hh : MapR C (RingHom.id _) b b v w m := by
    refine ⟨fun _ _ => rfl,fun i hi hi' => he i (ht i hi hi'),fun _ _ _ => rfl,?_,?_⟩
    · intro i hi hi'
      exact (Based.form C hs (ht i hi hi')).deriv.eq _ _ he
    intro i hi hi'
    have hl := ht i hi (by omega)
    have hr := ht (i+1) (by omega) hi'
    rw [RingHom.id_apply,C.y_eq hb,C.y_eq hb,(Based.form C hs hr).eq v w he,
      (Based.form C hs hl).eq v w he,(hz hl hr).deriv.eq v w he]
  have hr : R C b v m 0 = R C b w m 0 := hh.r m le_rfl (by omega)
  have ha (s : ℝ) (i : ℤ) := C.irrel v w b s i fun j hj => he j (hs j hj)
  simp only [pureR,hr,Conn.z,Conn.logZ,Conn.theta,he 0 (ht _ le_rfl (by omega)),
    he m (ht _ (by omega) le_rfl),ha]

theorem pureR_plot (C : Conn H) (m : ℕ) (I J : Finset ℤ) (hb : Tame b) :
    SmoothFamily.Plot (pureR C m I J b) := by
  refine ((C.cd_z hb 0 m).mul (cd_entry (cd_R C hb m 0) m I J)).plot
    (hb.toFinset ∪ Finset.Icc 0 (m:ℤ)) ?_
  exact fun _ _ => pureR_eq hb (fun i hi => Finset.mem_union_left _ (hb.mem_toFinset.mpr hi))
    (fun i hl hr => Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hl,hr⟩))

theorem pureR_pattern {ι : Type} (hc : C.FinitePatterns) {b : ι → ℤ → H}
    (hb : ∀ j, Tame (b j)) (hs : ∀ j i, b j i ≠ b j (i+1) → i ∈ S)
    (m : ℕ) (I J : Finset ℤ) : Pattern fun j => pureR C m I J (b j) := by
  refine (hc.all hs).factors ?_
  intro i j he
  have ha (v : ℤ → ℝ) := congrFun he v
  have hf (l : ℤ) : C.form (b i) l = C.form (b j) l := by
    funext t
    unfold Conn.form Conn.endpoint; simp only [Conn.theta,ha]
  have hz (l r : ℤ) : C.logZ (b i) l r = C.logZ (b j) l r := by
    funext t
    simp only [Conn.logZ,Conn.theta,ha]
  funext v
  have hh : MapR C (RingHom.id _) (b i) (b j) v v m := by
    refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩
    · intro l _ _; simp only [RingHom.id_apply,Conn.omega,hf]
    intro l _ _
    rw [RingHom.id_apply,C.y_eq (hb i),C.y_eq (hb j),hf,hf,hz]
  have hr : R C (b i) v m 0 = R C (b j) v m 0 := hh.r m le_rfl (by omega)
  rw [pureR,pureR,hr,Conn.z,Conn.z,hz]

end Bost.An.Rows
