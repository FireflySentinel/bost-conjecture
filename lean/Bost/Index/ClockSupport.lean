module

public import Bost.Index.BridgeJetBounds
public import Bost.Index.Derivation
public import Bost.Index.ConcatTransport
public import Bost.An.Rows.Based

@[expose] public section

noncomputable section
open Set Function Filter Topology
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat

abbrev Depends (s : Finset ℤ) {A : Type*} (f : (ℤ → ℝ) → A) :=
  ∀ v w, (∀ i ∈ s, v i = w i) → f v = f w

def ClockFinite {A : Type*} (f : (ℤ → ℝ) → A) : Prop := ∃ s, Depends s f

namespace Depends
variable {A E : Type*} {s t : Finset ℤ} {f : (ℤ → ℝ) → A}
theorem mono (h : Depends s f) (hst : s ⊆ t) : Depends t f := fun v w h' => h v w fun i hi => h' i (hst hi)
theorem map (h : Depends s f) (g : A → E) : Depends s (g ∘ f) := fun v w he => congrArg g (h v w he)

theorem pd {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : (ℤ → ℝ) → A}
    (h : Depends s f) (i : ℤ) : Depends s (Gr.pd i f) := by
  intro v w he
  have heq (t : ℝ) : f (update v i t) = f (update w i t) := h _ _ fun j hj => by by_cases e : j=i <;> simp [e,he _ hj]
  by_cases hi : i ∈ s
  · simp only [Gr.pd,he i hi,heq]
  · have hc (u : ℤ → ℝ) : (fun t => f (update u i t)) = fun _ => f u := by
      funext t
      exact h _ _ fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
    simp [Gr.pd,hc]

theorem jet {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : (ℤ → ℝ) → A}
    (h : Depends s f) (L : List ℤ) : Depends s (clockJet L f) := by
  induction L with
  | nil => exact h
  | cons j l ih => exact ih.pd j

theorem jet_cd {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : (ℤ → ℝ) → A}
    (h : CD ∞ f) (L : List ℤ) : CD ∞ (clockJet L f) := by
  induction L with
  | nil => exact h
  | cons j l ih => exact ih.pd (by simp) j

theorem d {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f : (ℤ → ℝ) → Gr A}
    (h : Depends s f) : Depends s (Gr.d f) := by
  intro v w he
  ext I
  simp only [d_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ((h.map (fun f => f (I.erase i))).pd i v w he)

theorem line_continuous {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : (ℤ → ℝ) → A}
    (h : Depends s f) (hf : CD 0 f) (v : ℤ → ℝ) : Continuous fun t : ℝ => f (fun i => v i+t*(i:ℝ)) := by
  let x (t : ℝ) (i : s) := v i+t*(i:ℝ)
  have he (t : ℝ) : f (fun i => v i+t*(i:ℝ)) = f (updateFinset v s (x t)) :=
    h _ _ fun i hi => by simp [updateFinset,hi,x]
  simp_rw [he]
  exact (hf s v).continuous.comp (continuous_pi fun i => by dsimp [x]; fun_prop)
end Depends

namespace ClockFinite
variable {A B E : Type*} {f : (ℤ → ℝ) → A} {g : (ℤ → ℝ) → B}
theorem const (c : A) : ClockFinite (fun _ => c : (ℤ → ℝ) → A) := ⟨∅,fun _ _ _ => rfl⟩
theorem map (hf : ClockFinite f) (g : A → E) : ClockFinite (g ∘ f) := by obtain ⟨s,hs⟩ := hf; exact ⟨s,hs.map g⟩
theorem map₂ (hf : ClockFinite f) (hg : ClockFinite g) (k : A → B → E) : ClockFinite (fun v => k (f v) (g v)) := by
  obtain ⟨s,hs⟩ := hf; obtain ⟨t,ht⟩ := hg
  exact ⟨s∪t,fun v w he => congrArg₂ k (hs.mono Finset.subset_union_left v w he) (ht.mono Finset.subset_union_right v w he)⟩
theorem sub {A : Type*} [Sub A] {f g : (ℤ → ℝ) → A} (hf : ClockFinite f) (hg : ClockFinite g) : ClockFinite (fun v => f v-g v) := hf.map₂ hg (· - ·)
theorem add {A : Type*} [Add A] {f g : (ℤ → ℝ) → A} (hf : ClockFinite f) (hg : ClockFinite g) : ClockFinite (fun v => f v+g v) := hf.map₂ hg (· + ·)
theorem mul {A : Type*} [Mul A] {f g : (ℤ → ℝ) → A} (hf : ClockFinite f) (hg : ClockFinite g) : ClockFinite (fun v => f v*g v) := hf.map₂ hg (· * ·)
theorem smul {A B : Type*} [SMul A B] {f : (ℤ → ℝ) → A} {g : (ℤ → ℝ) → B} (hf : ClockFinite f) (hg : ClockFinite g) : ClockFinite (fun v => f v • g v) := hf.map₂ hg (· • ·)
theorem sum {A : Type*} [AddCommMonoid A] {J : Type*} (s : Finset J) (f : J → (ℤ → ℝ) → A) (hf : ∀ j ∈ s, ClockFinite (f j)) : ClockFinite (fun v => ∑ j ∈ s, f j v) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (hf _ (Finset.mem_insert_self _ _)).add (ih fun i hi => hf _ (Finset.mem_insert_of_mem hi))
theorem d {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f : (ℤ → ℝ) → Gr A} (hf : ClockFinite f) : ClockFinite (Gr.d f) := by obtain ⟨s,hs⟩ := hf; exact ⟨s,hs.d⟩
theorem pull {A : Type*} [NormedRing A] {f : (ℤ → ℝ) → Gr A} (hf : ClockFinite f) (π : Reidx) : ClockFinite (Gr.pull π f) := by
  obtain ⟨s,hs⟩ := hf
  refine ⟨s.image π,fun v w he => ?_⟩
  unfold Gr.pull
  exact congrArg (Gr.push π) (hs (v ∘ π) (w ∘ π) (fun i hi => he _ (Finset.mem_image_of_mem _ hi)))
end ClockFinite

variable {G : Type*} [Group G]
theorem Conn.form_clockFinite (C : Conn G) {b : ℤ → G} (hb : Tame b) (l : ℤ) : ClockFinite (C.form b l) :=
  ⟨insert l hb.toFinset,(Based.form C (fun _ hi => Finset.mem_insert_of_mem (hb.mem_toFinset.mpr hi)) (Finset.mem_insert_self _ _)).eq⟩
theorem Conn.logZ_clockFinite (C : Conn G) {b : ℤ → G} (hb : Tame b) (l r : ℤ) : ClockFinite (C.logZ b l r) := by
  refine ⟨insert l (insert r hb.toFinset),fun v w he => ?_⟩
  have ha s := theta_congr_jumps C (b := b) (fun j hj => he j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb.mem_toFinset.mpr hj)))) s
  unfold Conn.logZ
  rw [he l (by simp),he r (by simp)]
  exact intervalIntegral.integral_congr fun s _ => ha s

theorem Conn.omega_clockFinite (C : Conn G) {b : ℤ → G} (hb : Tame b) (l : ℤ) : ClockFinite (C.omega b l) := (Conn.form_clockFinite C hb l).d
theorem Conn.y_clockFinite (C : Conn G) {b : ℤ → G} (hb : Tame b) (l r : ℤ) : ClockFinite (C.y b l r) := by
  rw [show C.y b l r = fun v => C.form b r v - C.form b l v - d (fun w => scalar (C.logZ b l r w)) v from funext (C.y_eq hb l r)]
  exact ((Conn.form_clockFinite C hb r).sub (Conn.form_clockFinite C hb l)).sub (((Conn.logZ_clockFinite C hb l r).map scalar).d)

theorem kernelK_clockFinite (C : Conn G) {b : ℤ → G} (hb : Tame b) (m : ℕ) (l : ℤ) : ClockFinite (fun w => K C b w m l) := by
  induction m using Nat.strong_induction_on generalizing l with
  | h m ih =>
    match m with
    | 0 => simp only [K.eq_1]; exact (Conn.omega_clockFinite C hb l).sub (ClockFinite.const _)
    | 1 => simp only [K.eq_2]; exact (Conn.y_clockFinite C hb l (l+1)).mul ((Conn.omega_clockFinite C hb (l+1)).sub (ClockFinite.const _))
    | m+2 =>
      simp only [K.eq_3]
      exact ((Conn.y_clockFinite C hb l (l+1)).mul (ih (m+1) (by omega) (l+1))).sub
        (ClockFinite.sum _ _ fun i hi => (ih (min i m) (by omega) (l+2)).mul (ih (m-i) (by omega) (l+2+i)))
theorem kernelW_clockFinite (C : Conn G) {b : ℤ → G} (hb : Tame b) (m : ℕ) (l : ℤ) : ClockFinite (fun w => Kernel.W C b w m l) := by
  cases m with
  | zero => exact ClockFinite.const _
  | succ m => exact (ClockFinite.const _).smul (kernelK_clockFinite C hb m (l+1))

theorem clockFinite_coord (i : ℤ) : ClockFinite (fun w : ℤ → ℝ => w i) := ⟨{i},fun _ _ he => he i (by simp)⟩

theorem clockFinite_difference (i j : ℤ) : ClockFinite (fun w : ℤ → ℝ => w i-w j) := (clockFinite_coord i).sub (clockFinite_coord j)

theorem kernelR_clockFinite (C : Conn G) {b : ℤ → G} (hb : Tame b) (m : ℕ) (l : ℤ) : ClockFinite (fun w => Kernel.R C b w m l) := by
  have hlen (j : ℤ) (n : ℕ) : ClockFinite (fun w => Kernel.len w j n) := clockFinite_difference _ _
  have hc (j : ℤ) (n : ℕ) : ClockFinite (fun w => Kernel.cut (Kernel.len w j n)) := (hlen j n).map Kernel.cut
  have hd : ClockFinite (fun w => dcut w l m) := ((hlen l m).map (deriv Kernel.cut)).smul (ClockFinite.const _)
  unfold Kernel.R
  apply ClockFinite.map (g := Neg.neg)
  apply ClockFinite.add ((ClockFinite.const _).smul (hd.mul (kernelW_clockFinite C hb m l)))
  exact ClockFinite.sum _ _ fun i _ => (ClockFinite.const _).smul
    ((((hc l i).mul (hc (l+i) (m-i))).sub (hc l m)).smul
      ((kernelW_clockFinite C hb i l).mul (kernelW_clockFinite C hb (m-i) (l+i))))

theorem perturbLine_open {v : ℤ → ℝ} (hv : Monotone v) {t : ℝ} (ht : 0 < t) : OpenCuts (fun i => v i+t*(i:ℝ)) := by
  constructor
  · intro i j hij
    exact add_lt_add_of_le_of_lt (hv hij.le) (mul_lt_mul_of_pos_left (by exact_mod_cast hij) ht)
  · obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
    refine ⟨-(n:ℤ),?_⟩
    have hmono := hv (show -(n:ℤ) ≤ 0 by omega)
    have hnt : 1 < (n:ℝ)*t := (div_lt_iff₀ ht).mp hn
    push_cast
    nlinarith

theorem clockJet_eq_monotone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (ℤ → ℝ) → E} (hf : ClockFinite f) (hg : ClockFinite g)
    (hfd : CD ∞ f) (hgd : CD ∞ g) (he : ∀ w, OpenCuts w → f w=g w)
    (L : List ℤ) {v : ℤ → ℝ} (hv : Monotone v) : clockJet L f v=clockJet L g v := by
  obtain ⟨s,hs⟩ := hf; obtain ⟨u,hu⟩ := hg
  have hf' := (hs.jet L).line_continuous ((Depends.jet_cd hfd L).of_le (by simp)) v
  have hg' := (hu.jet L).line_continuous ((Depends.jet_cd hgd L).of_le (by simp)) v
  have hmem : (0:ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  have hh := Set.EqOn.closure (s := Ioi (0:ℝ)) (f := fun t : ℝ => clockJet L f (fun i => v i+t*(i:ℝ)))
    (g := fun t => clockJet L g (fun i => v i+t*(i:ℝ)))
    (fun t ht => clockJet_eq_open he L (perturbLine_open hv ht)) hf' hg' hmem
  simpa using hh

def ClockPast {A : Type*} (n : ℤ) (f : (ℤ → ℝ) → A) : Prop := ∀ v w, (∀ i ≤ n, v i=w i) → f v=f w

namespace ClockPast
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ℤ → ℝ) → E} {n : ℤ}
theorem pd (h : ClockPast n f) (i : ℤ) : ClockPast n (Gr.pd i f) := by
  intro v w he
  by_cases hi : i ≤ n
  · have heq (t : ℝ) : f (update v i t) = f (update w i t) := h _ _ fun j hj => by by_cases e : j=i <;> simp [e,he _ hj]
    simp only [Gr.pd,he i hi,heq]
  · have hc (u : ℤ → ℝ) : (fun t => f (update u i t)) = fun _ => f u := by
      funext t
      exact h _ _ fun j hj => update_of_ne (fun e : j=i => hi (e ▸ hj)) _ _
    simp [Gr.pd,hc]

theorem jet (h : ClockPast n f) (L : List ℤ) : ClockPast n (clockJet L f) := by
  induction L with
  | nil => exact h
  | cons i l ih => exact ih.pd i

theorem clamp (h : ClockPast n f) (L : List ℤ) (v : ℤ → ℝ) : clockJet L f v = clockJet L f (fun i => v (min i n)) :=
  h.jet L _ _ fun i hi => by rw [min_eq_left hi]
end ClockPast

theorem clockJet_region_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (ℤ → ℝ) → E} {P : (ℤ → ℝ) → Prop}
    (hP : ∀ v, P v → ∀ i, ∀ᶠ t in 𝓝 (v i), P (update v i t))
    (he : ∀ w, P w → f w=g w) (L : List ℤ) {v : ℤ → ℝ} (hv : P v) : clockJet L f v=clockJet L g v := by
  induction L generalizing v with
  | nil => exact he v hv
  | cons i l ih =>
    simp only [clockJet,Gr.pd]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hP v hv i] with t ht
    exact ih ht

theorem length_gt_region (m : ℕ) (B : ℝ) (v : ℤ → ℝ) (hv : B < v m-v 0) (i : ℤ) :
    ∀ᶠ t in 𝓝 (v i), B < update v i t m-update v i t 0 := by
  have h (k : ℤ) : Continuous fun t => update v i t k := by
    by_cases hk : k=i <;> simp [hk] <;> fun_prop
  exact (isOpen_lt continuous_const ((h m).sub (h 0))).eventually_mem (by simpa using hv)


namespace Setting
variable {X Gh D : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)
theorem letter_clockFinite (l : Letter) (b : ℤ → X) (hb : Tame (S.lift b)) : ClockFinite (S.letterForm l b) := by
  cases l with
  | h => exact ClockFinite.const _
  | y => exact Conn.y_clockFinite S.C hb 0 1
  | o => exact Conn.omega_clockFinite S.C hb 0

theorem evList_clockFinite (u : List Letter) (b : ℤ → X) (hb : Tame (S.lift b)) : ClockFinite (S.evList u b) := by
  induction u generalizing b with
  | nil => exact ClockFinite.const _
  | cons l u ih =>
    exact (ClockFinite.const _).smul ((S.letter_clockFinite l _ (hb.trunc_le _)).mul ((ih _ (hb.shift _)).pull _))

theorem ev_clockFinite (a : Word) (b : ℤ → X) (hb : Tame (S.lift b)) : ClockFinite (S.ev a b) := by
  rw [S.ev_fun]
  exact ClockFinite.sum _ _ fun j _ => (ClockFinite.const _).smul (S.evList_clockFinite _ b hb)

theorem coeffW_clockJet_eq_monotone (m : ℕ) (b : ℤ → X) {v : ℤ → ℝ} (hv : Monotone v)
    (hb : Tame (S.lift b)) (J : Finset ℤ) (L : List ℤ) :
    clockJet L (fun w => S.coeffW m b w J) v = clockJet L (fun w => Kernel.W S.C (S.lift b) w m 0 J) v := by
  exact clockJet_eq_monotone ((S.ev_clockFinite _ b hb).map (fun f => f J))
    ((kernelW_clockFinite S.C hb m 0).map (fun f => f J)) (S.gcd_ev _ b hb J) (cd_W S.C hb m 0 J)
    (fun w hw => congrArg (fun f : Gr ℝ => f J) (S.coeffW_zero_eq m b hw hb)) L hv
theorem coeffC_clockFinite (χ : ℝ → ℝ) (m : ℕ) (b : ℤ → X) (hb : Tame (S.lift b)) : ClockFinite (S.coeffC χ m b) := by
  have hd : ClockFinite (dchiT χ m) := ((clockFinite_difference m 0).map (deriv χ)).smul (ClockFinite.const _)
  have hc (i j : ℤ) : ClockFinite (fun w => χ (w i-w j)) := (clockFinite_difference i j).map χ
  have hW (n : ℕ) (c : ℤ → X) (hb : Tame (S.lift c)) : ClockFinite (S.coeffW n c) := S.ev_clockFinite _ _ hb
  unfold coeffC
  apply ClockFinite.add ((ClockFinite.const _).smul (hd.mul (hW m b hb)))
  refine ClockFinite.sum _ _ fun i _ => (ClockFinite.const _).smul ?_
  exact (((hc i 0).mul (hc m i)).sub (hc m 0)).smul
    ((hW i _ (hb.trunc_le _)).mul ((hW (m-i) _ (hb.shift _)).pull _))

end Setting
end Bost.Index
