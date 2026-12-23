module

public import Bost.Index.ResidualNaturality
public import Bost.An.Rows.Based
public import Bost.An.Rows.Insertion

@[expose] public section

noncomputable section
open Function
open scoped Classical

namespace Bost.An.Ops.Based

open Bost.An.Kernel Bost.An.Gr

variable {s : Finset ℤ} {f : (ℤ → ℝ) → Gr ℝ}

theorem scalarFn {a : (ℤ → ℝ) → ℝ}
    (ha : ∀ v w, (∀ i ∈ s, v i = w i) → a v = a w) :
    Based s (fun v => scalar (a v)) :=
  ⟨fun v w h => congrArg scalar (ha v w h),
    fun _ _ _ hi _ => ite_eq_right (Finset.ne_empty_of_mem hi)⟩

theorem smulFn {a : (ℤ → ℝ) → ℝ}
    (ha : ∀ v w, (∀ i ∈ s, v i = w i) → a v = a w) (hf : Based s f) :
    Based s (fun v => a v • f v) :=
  ⟨fun v w h => congrArg₂ (· • ·) (ha v w h) (hf.eq v w h),
    fun v I i hi hn => by simp [hf.zero v I i hi hn]⟩

theorem zsmul (a : ℤ) (hf : Based s f) : Based s (fun v => a • f v) :=
  ⟨fun v w h => congrArg (a • ·) (hf.eq v w h),
    fun v I i hi hn => by rw [Gr.smul_apply,hf.zero v I i hi hn,smul_zero]⟩

theorem neg (hf : Based s f) : Based s (fun v => -f v) :=
  ⟨fun v w h => congrArg Neg.neg (hf.eq v w h),
    fun v I i hi hn => by simp [hf.zero v I i hi hn]⟩

theorem sum {ι : Type*} {U : Finset ι} {F : ι → (ℤ → ℝ) → Gr ℝ}
    (h : ∀ j ∈ U, Based s (F j)) : Based s (fun v => ∑ j ∈ U, F j v) :=
  ⟨fun v w he => Finset.sum_congr rfl fun j hj => (h j hj).eq v w he,
    fun v I i hi hn => by
      rw [Gr.sum_apply]
      exact Finset.sum_eq_zero fun j hj => (h j hj).zero v I i hi hn⟩

theorem coord {i : ℤ} (hi : i ∈ s) : Based s (fun _ => (dv i : Gr ℝ)) := by
  refine ⟨fun _ _ _ => rfl,fun _ I j hj hn => ?_⟩
  rw [dv_apply,ite_eq_right]
  intro h
  have e := Finset.mem_singleton.mp (h ▸ hj)
  exact hn (e.symm ▸ hi)

theorem pd_eq (hf : Based s f) (v w : ℤ → ℝ) (he : ∀ j ∈ s, v j = w j) (i : ℤ) (I : Finset ℤ) :
    Gr.pd i (fun t => f t I) v = Gr.pd i (fun t => f t I) w := by
  by_cases hi : i ∈ s
  · have hu (t : ℝ) : f (update v i t) = f (update w i t) :=
      hf.eq _ _ (fun j hj => by by_cases h : j = i <;> simp [h,he j hj])
    simp only [Gr.pd,hu,he i hi]
  have hv (t : ℝ) : f (update v i t) = f v :=
    hf.eq _ _ (fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _)
  have hw (t : ℝ) : f (update w i t) = f w :=
    hf.eq _ _ (fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _)
  simp only [Gr.pd,hv,hw,deriv_const]

theorem oldDifferential (hf : Based s f) (l : ℤ) : Based s (oldD l f) := by
  constructor
  · intro v w hv
    ext I
    exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (hf.pd_eq v w hv i (I.erase i))
  · intro v I i hi hn
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases he : j = i
    · subst j
      have hc (t : ℝ) : f (update v i t) = f v :=
        hf.eq _ _ (fun j hj => update_of_ne (fun h : j = i => hn (h ▸ hj)) _ _)
      simp [Gr.pd,hc]
    simp [Gr.pd,hf.zero _ _ i (Finset.mem_erase.mpr ⟨Ne.symm he,hi⟩) hn]

variable {G : Type*} [Group G] (C : Conn G) {b : ℤ → G}
  (hb : ∀ i, b i ≠ b (i+1) → i ∈ s)

include hb

theorem logZ_eq {l r : ℤ} (hl : l ∈ s) (hr : r ∈ s) (v w : ℤ → ℝ) (h : ∀ i ∈ s, v i = w i) :
    C.logZ b l r v = C.logZ b l r w := by
  have ha (t : ℝ) (i : ℤ) := C.irrel v w b t i fun j hj => h j (hb j hj)
  simp only [Conn.logZ,Conn.theta,h l hl,h r hr,ha]

theorem transport (ht : Tame b) {l r : ℤ} (hl : l ∈ s) (hr : r ∈ s) : Based s (C.y b l r) := by
  rw [show C.y b l r = _ from funext (C.y_eq ht l r)]
  exact ((form C hb hr).sub (form C hb hl)).sub
    (scalarFn (logZ_eq C hb hl hr)).deriv

theorem kernelK (ht : Tame b) (n : ℕ) (l : ℤ)
    (h : ∀ j, l ≤ j → j ≤ l+n → j ∈ s) : Based s (fun v => K C b v n l) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 =>
      simp only [K]
      exact (form C hb (h l le_rfl (by omega))).deriv.sub (scalarFn fun _ _ _ => rfl)
    | 1 =>
      simp only [K]
      exact (transport C hb ht (h _ le_rfl (by omega)) (h _ (by omega) (by omega))).mul
        ((form C hb (h (l+1) (by omega) (by omega))).deriv.sub (scalarFn fun _ _ _ => rfl))
    | n+2 =>
      simp only [K]
      refine ((transport C hb ht (h _ le_rfl (by omega)) (h _ (by omega) (by omega))).mul
        (ih (n+1) (by omega) (l+1) (fun j h₁ h₂ => h j (by omega) (by omega)))).sub
        (sum fun i hi => ?_)
      have := Finset.mem_range.mp hi
      exact (ih (min i n) (by omega) (l+2) (fun j h₁ h₂ => h j (by omega) (by omega))).mul
        (ih (n-i) (by omega) (l+2+i) (fun j h₁ h₂ => h j (by omega) (by omega)))

theorem kernelW (ht : Tame b) (n : ℕ) (l : ℤ)
    (h : ∀ j, l ≤ j → j ≤ l+n → j ∈ s) : Based s (fun v => W C b v n l) := by
  cases n with
  | zero => exact ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  | succ n => exact (kernelK C hb ht n (l+1) (fun j h₁ h₂ => h j (by omega) (by omega))).zsmul _

theorem kernelR (ht : Tame b) (n : ℕ) (l : ℤ)
    (h : ∀ j, l ≤ j → j ≤ l+n → j ∈ s) : Based s (fun v => R C b v n l) := by
  have hc {a : ℤ} {m : ℕ} (ha : a ∈ s) (hm : a+m ∈ s) (v w : ℤ → ℝ)
      (he : ∀ j ∈ s, v j = w j) : len v a m = len w a m := by
    simp only [len,he _ ha,he _ hm]
  have hd : Based s (fun v => dcut v l n) :=
    smulFn (fun v w he => congrArg (_root_.deriv cut) (hc (h _ le_rfl (by omega)) (h _ (by omega) le_rfl) v w he))
      ((coord (h (l+n) (by omega) le_rfl)).sub (coord (h l le_rfl (by omega))))
  refine (((hd.mul (kernelW C hb ht n l h)).zsmul _).add (sum fun i hi => ?_)).neg
  have := Finset.mem_range.mp hi
  refine zsmul _ (smulFn (fun v w he => ?_) ((kernelW C hb ht i l (fun j h₁ h₂ => h j h₁ (by omega))).mul
    (kernelW C hb ht (n-i) (l+i) (fun j h₁ h₂ => h j (by omega) (by omega)))))
  rw [hc (h _ le_rfl (by omega)) (h (l+i) (by omega) (by omega)) v w he,
    hc (h (l+i) (by omega) (by omega)) (h ((l+i)+(n-i:ℕ)) (by omega) (by omega)) v w he,
    hc (h _ le_rfl (by omega)) (h (l+n) (by omega) le_rfl) v w he]

theorem kernelConnection {n : ℕ} {l : ℤ} (hl : l ∈ s) (hr : l+n ∈ s) :
    Based s (fun v => connection C b v n l) := by
  let F : (ℤ → ℝ) → Gr ℝ := fun v => scalar (C.logZ b l (l+n) v)
  have hf : Based s F := scalarFn (logZ_eq C hb hl hr)
  have he (v w : ℤ → ℝ) (h : ∀ i ∈ s, v i = w i) (i : ℤ) :
      C.endpoint b v l i = C.endpoint b w l i := by
    have h' := congrArg (fun a : Gr ℝ => a {i}) ((form C hb hl).eq v w h)
    simpa only [Conn.form,oneForm_singleton] using h'
  have hz (v : ℤ → ℝ) (i : ℤ) (hi : i ∉ s) :
      Gr.pd i (C.logZ b l (l+n)) v = 0 := by
    have h (t : ℝ) : C.logZ b l (l+n) (update v i t) = C.logZ b l (l+n) v :=
      logZ_eq C hb hl hr _ _ (fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _)
    simp [Gr.pd,h]
  apply oneForm
  · intro v w h i
    simp only [he v w h i]
    have hp := hf.pd_eq v w h i ∅
    simp only [F,scalar_apply,ite_true] at hp
    rw [hp]
  · intro v i hi
    have h := (form C hb hl).zero v {i} i (Finset.mem_singleton_self _) hi
    simp only [Conn.form,oneForm_singleton] at h
    simp [h,hz v i hi]

theorem kernelS (ht : Tame b) (n : ℕ) (l : ℤ)
    (h : ∀ j, l ≤ j → j ≤ l+n → j ∈ s) : Based s (fun v => S C b v n l) := by
  have hr := kernelR C hb ht n l h
  refine (((hr.oldDifferential l).add ((kernelConnection C hb (h _ le_rfl (by omega)) (h _ (by omega) le_rfl)).mul hr)).zsmul _).add
    (sum fun i hi => ?_)
  have := Finset.mem_range.mp hi
  refine zsmul _ (smulFn (fun v w he => ?_) ((kernelW C hb ht i l (fun j h₁ h₂ => h j h₁ (by omega))).mul
    (kernelR C hb ht (n-i) (l+i) (fun j h₁ h₂ => h j (by omega) (by omega)))))
  simp only [len,he l (h _ le_rfl (by omega)),he (l+i) (h _ (by omega) (by omega))]

end Bost.An.Ops.Based

namespace Bost.An.Ops

open Gr Kernel

def eraseClock {A : Type*} (k : ℤ) (f : ℤ → A) : ℤ → A :=
  fun i => if i ≤ k then f (i-1) else f i

theorem eraseClock_collapse {A : Type*} (k : ℤ) (f : ℤ → A) {i : ℤ} (hi : i ≠ k) :
    eraseClock k f (collapse k i) = f i := by
  rw [collapse_apply]
  rcases lt_or_ge i k with h | h
  · simp [h,eraseClock,show i+1 ≤ k by omega]
  · simp [eraseClock,h.not_gt,show ¬i ≤ k by omega]

theorem collapse_injOn (k : ℤ) : Set.InjOn (collapse k) {i | i ≠ k} := by
  intro a ha b hb he
  rw [collapse_apply,collapse_apply] at he
  simp only [Set.mem_ofPred_eq] at ha hb
  split_ifs at he <;> omega

theorem push_collapse_apply {A : Type*} [Ring A] {k : ℤ} {I : Finset ℤ}
    (hi : k ∉ I) (f : Gr A) (hf : ∀ J, k ∈ J → f J = 0) :
    push (collapse k) f (I.image (collapse k)) = f I := by
  have hI : I ∈ (collapse k).lifts (I.image (collapse k)) :=
    Reidx.mem_lifts.mpr ⟨(Finset.card_image_of_injOn (fun i hi' j hj' e =>
      collapse_injOn k (fun h => hi (h ▸ hi')) (fun h => hi (h ▸ hj')) e)).symm,rfl⟩
  rw [push_apply,Finset.sum_eq_single_of_mem I hI]
  intro J hJ hne
  apply hf
  by_contra hn
  apply hne
  have hm := (Reidx.mem_lifts.mp hJ).2
  ext i
  constructor
  · intro hj
    have he : collapse k i ∈ I.image (collapse k) := hm ▸ Finset.mem_image_of_mem _ hj
    obtain ⟨j,hj',e⟩ := Finset.mem_image.mp he
    exact (collapse_injOn k (fun h => hi (h ▸ hj')) (fun h => hn (h ▸ hj)) e) ▸ hj'
  · intro hj
    have he : collapse k i ∈ J.image (collapse k) := hm.symm ▸ Finset.mem_image_of_mem _ hj
    obtain ⟨j,hj',e⟩ := Finset.mem_image.mp he
    exact (collapse_injOn k (fun h => hn (h ▸ hj')) (fun h => hi (h ▸ hj)) e) ▸ hj'

variable {G : Type*} [Group G] {b : ℤ → G} {k : ℤ}

omit [Group G] in
theorem tame_eraseClock (hb : Tame b) : Tame (eraseClock k b) := by
  refine ((hb.image (fun i => i+1)).union (hb.union (Set.finite_singleton k))).subset ?_
  intro i hi
  simp only [Set.mem_union,Set.mem_image,Set.mem_singleton_iff,Set.mem_ofPred_eq] at *
  rcases lt_trichotomy i k with h|rfl|h
  · left
    refine ⟨i-1,?_,by omega⟩
    simpa [eraseClock,show i ≤ k by omega,show i+1 ≤ k by omega] using hi
  · exact Or.inr (Or.inr rfl)
  · right
    left
    simpa [eraseClock,show ¬i ≤ k by omega,show ¬i+1 ≤ k by omega] using hi

theorem compatible_eraseClock (C : Conn G) (hb : Tame b) :
    C.Compatible (eraseClock k b) b (collapse k) := by
  let a := eraseClock k b
  have h₁ := C.shift_compatible (tame_eraseClock (k:=k) hb) 1 1
  simp only [one_mul] at h₁
  have h₂ := C.face_compatible h₁.tame' k (b k)
  have he : insB k (b k) (fun i => a (i+1)) = b := by
    funext i
    rcases lt_trichotomy i k with hi|rfl|hi
    · simp [insB,eraseClock,a,hi,show i+1 ≤ k by omega]
    · simp [insB]
    · simp [insB,eraseClock,a,hi.not_gt,hi.ne',hi.not_ge,sub_add_cancel]
  rw [he] at h₂
  refine ⟨h₁.tame,hb,?_⟩
  intro v t j
  change (∑ i ∈ ((Reidx.shift 1).fib j).biUnion (Reidx.degen k).fib,
    C.a ((v ∘ Reidx.shift 1) ∘ Reidx.degen k) b t i) = _
  rw [Finset.sum_biUnion]
  · simp_rw [h₂.coeff,h₁.coeff]
  · intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun i hx hy => hxy
      ((((Reidx.degen k).mem_fib _ _).mp hx).symm.trans (((Reidx.degen k).mem_fib _ _).mp hy))

theorem eraseClock_z (C : Conn G) (hk : k < 0) (hb : Tame b)
    (h : b k = b (k+1)) (v : ℤ → ℝ) (m : ℕ) :
    C.z b 0 m v = C.z (eraseClock k b) 0 m (eraseClock k v) := by
  let U := hb.toFinset ∪ Finset.Icc 0 (m:ℤ)
  have hU : k ∉ U := by
    intro he
    rcases Finset.mem_union.mp he with he|he
    · exact (hb.mem_toFinset.mp he) (by simpa using h)
    · have := (Finset.mem_Icc.mp he).1
      omega
  have hj (i : ℤ) (hi : b i ≠ b (i+1)) : i ∈ U :=
    Finset.mem_union_left _ (hb.mem_toFinset.mpr hi)
  have h₀ : (0:ℤ) ∈ U := Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have hm : (m:ℤ) ∈ U := Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have hw : ∀ i ∈ U, v i = (eraseClock k v ∘ collapse k) i :=
    fun i hi => (eraseClock_collapse k v (fun e => hU (e ▸ hi))).symm
  have hc := compatible_eraseClock (k:=k) C hb
  rw [Conn.z,Based.logZ_eq C hj h₀ hm _ _ hw,← Conn.z,hc.z]
  rw [collapse_of_ge (by omega : k ≤ 0),collapse_of_ge (by omega : k ≤ (m:ℤ))]

def trimHistory {A : Type*} (k : ℤ) (f : ℤ → A) : ℤ → A := fun i => f (max i k)

omit [Group G] in
theorem tame_trimHistory (hb : Tame b) : Tame (trimHistory k b) := by
  refine hb.subset ?_
  intro i hi
  by_cases h : k ≤ i
  · simpa [trimHistory,max_eq_left h,max_eq_left (by omega : k ≤ i+1)] using hi
  · exact False.elim (hi (by simp [trimHistory,max_eq_right (by omega : i ≤ k),
      max_eq_right (by omega : i+1 ≤ k)]))

theorem trimHistory_residual (C : Conn G) (hb : Tame b) {v : ℤ → ℝ} (hv : OpenCuts v)
    (h : v (k-1) < v 0-7/8) (m : ℕ) (I : Finset ℤ) :
    (R C b v m 0 I = if ∃ i ∈ I, i < k ∧ i < 0 then 0 else R C (trimHistory k b) v m 0 I) ∧
    (S C b v m 0 I = if ∃ i ∈ I, i < k ∧ i < 0 then 0 else S C (trimHistory k b) v m 0 I) := by
  have hbt := tame_trimHistory (k:=k) hb
  have hc := earlySameCuts (m:=(m:ℤ)) C hv hb hbt h (fun i hi _ => by simp [trimHistory,max_eq_left (by omega : k ≤ i)])
  have hr := congrArg (fun f : Gr ℝ => f I) (hc.R_eq hb hbt m le_rfl (by omega))
  have hs := congrArg (fun f : Gr ℝ => f I) (hc.S_eq hb hbt m le_rfl (by omega))
  by_cases hI : ∃ i ∈ I, i < k ∧ i < 0
  · obtain ⟨i,hi,hik,hi₀⟩ := hI
    let U := hbt.toFinset ∪ Finset.Icc 0 (m:ℤ)
    have hj (i : ℤ) (hi : trimHistory k b i ≠ trimHistory k b (i+1)) : i ∈ U :=
      Finset.mem_union_left _ (hbt.mem_toFinset.mpr hi)
    have ht (i : ℤ) (hi : 0 ≤ i) (hm : i ≤ m) : i ∈ U :=
      Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hi,hm⟩)
    have hn : i ∉ U := by
      intro he
      rcases Finset.mem_union.mp he with he|he
      · exact (hbt.mem_toFinset.mp he) (by simp [trimHistory,max_eq_right hik.le,max_eq_right (by omega : i+1 ≤ k)])
      · exact hi₀.not_ge (Finset.mem_Icc.mp he).1
    rw [ite_eq_left ⟨i,hi,hik,hi₀⟩,ite_eq_left ⟨i,hi,hik,hi₀⟩,hr,hs]
    exact ⟨(Based.kernelR C hj hbt m 0 (by simpa only [zero_add] using ht)).zero v I i hi hn,
      (Based.kernelS C hj hbt m 0 (by simpa only [zero_add] using ht)).zero v I i hi hn⟩
  simpa only [ite_eq_right hI] using And.intro hr hs

end Bost.An.Ops
