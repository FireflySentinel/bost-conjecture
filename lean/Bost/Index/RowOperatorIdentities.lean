module

public import Bost.Index.Operators
public import Bost.Index.DerivationInput
public import Bost.Index.DerivationSimplex
public import Bost.Index.Concat
public import Bost.Index.CovPast
public import Bost.Index.Bridge
public import Bost.Index.Constant
public import Bost.An.Ops.Causal

@[expose] public section

noncomputable section
open Function Filter Set MeasureTheory MeasureTheory.VectorMeasure
open scoped ContDiff Topology

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

section Simplex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem simplex_d_sign (U : ℝ) (m : ℕ) (F : (ℤ → ℝ) → Gr A)
    (hF : GCD 1 F) (v : ℤ → ℝ) (I : Finset ℤ) :
    d (simplex U m F) v I = (-1 : ℤ) ^ (m * (I.card + 1)) • d (simplexRaw U m F) v I := by
  have h : GCD 1 (simplexRaw U m F) := gcd1_simplexRaw U m hF
  simp only [d_apply, simplex, Gr.mk_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pd_zsmul _ (h _), smul_comm ((-1 : ℤ) ^ (m * (I.card + 1))),
    Finset.card_erase_of_mem hi]
  have hcard : I.card + 1 = (I.card - 1) + 2 := by
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [hcard, Nat.mul_add, pow_add, show (-1 : ℤ) ^ (m * 2) = 1 from
    Even.neg_one_pow ⟨m, by omega⟩, mul_one]

theorem d_simplex {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (m : ℕ) (F : (ℤ → ℝ) → Gr A) (hF : GCD 1 F) (hlow : LowEq (m : ℤ) F)
    (htop : 0 < m → ∀ w, w 0 = v 0 → F (update w (m : ℤ) U) = 0) :
    d (simplex U m F) v I = (-1 : ℤ) ^ m • simplex U m (d F) v I +
      (-1 : ℤ) ^ m • ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k •
        simplex U (m - 1) (pull (Reidx.degen ((k + 1 : ℕ) : ℤ)) F) v I := by
  rw [simplex_d_sign U m F hF, d_simplexRaw hv hI m F hF hlow htop]
  simp only [smul_add, simplex, Gr.mk_apply, smul_smul, ← pow_add]
  rw [show m * (I.card + 1) = m + m * I.card by ring]
  congr 1
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hm : 1 ≤ m := by have := Finset.mem_range.mp hk; omega
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have he : m * I.card = (m - 1) * I.card + I.card := by
    calc
      m * I.card = (m - 1 + 1) * I.card := by rw [hm']
      _ = (m - 1) * I.card + I.card := by ring
  congr 1
  have hpow : m + m * I.card + I.card + k = m + (k + (m - 1) * I.card) + 2 * I.card := by omega
  rw [hpow, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem simplexRaw_oneForm_mul (U : ℝ) (m : ℕ) (F : (ℤ → ℝ) → Gr A) (hF : GCD 0 F)
    (c : ℤ → A) (hc : ∀ i, 0 < i → c i = 0) (v : ℤ → ℝ) :
    simplexRaw U m (fun w => oneForm c * F w) v = oneForm c * simplexRaw U m F v := by
  have he : ∀ (G : (ℤ → ℝ) → Gr A), simplexRaw U m G = Concat.tail U 0 m G := by
    intro G
    simpa only [zero_add, simplexRaw] using Concat.simplexRaw_add U 0 m G
  rw [he, he, Concat.tail_mul_left U (X := fun _ => oneForm c) (m := 0) (fun _ _ _ => rfl) ?_ m F hF]
  intro w J hJ
  by_cases h : J.card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    subst J
    obtain ⟨j, hj, hpos⟩ := hJ
    have : j = i := Finset.mem_singleton.mp hj
    subst j
    rw [oneForm_apply, Finset.sum_singleton, ite_eq_left rfl, hc _ hpos]
  · exact oneForm_of_card_ne _ h

theorem simplex_cov {U : ℝ} {v : ℤ → ℝ} (hv : v 0 < U) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (m : ℕ) (F a : (ℤ → ℝ) → Gr A) (hF : GCD 1 F) (ha : GCD 0 a) (hlow : LowEq (m : ℤ) F)
    (htop : 0 < m → ∀ w, w 0 = v 0 → F (update w (m : ℤ) U) = 0)
    (c : ℤ → A) (hc : ∀ i, 0 < i → c i = 0) (hav : a v = oneForm c)
    (hca : ∀ w, Chain m v w → (∀ i : ℕ, i < m → w i < w ((i + 1 : ℕ) : ℤ)) → w m < U → a w = oneForm c) :
    cov a (simplex U m F) v I = (-1 : ℤ) ^ m • simplex U m (cov a F) v I +
      (-1 : ℤ) ^ m • ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k •
        simplex U (m - 1) (pull (Reidx.degen ((k + 1 : ℕ) : ℤ)) F) v I := by
  rw [cov, Gr.add_apply, d_simplex hv.le hI m F hF hlow htop, hav]
  have hsplit : simplex U m (cov a F) v I = simplex U m (d F) v I +
      simplex U m (fun w => a w * F w) v I := by
    change (-1 : ℤ) ^ (m * I.card) • simplexRaw U m (fun w => d F w + a w * F w) v I = _
    rw [simplexRaw_add' U m (hF.d (by norm_num)) (ha.mul (hF.of_le (by norm_num))), Gr.add_apply, smul_add]
    rfl
  rw [hsplit, smul_add]
  have hraw : simplexRaw U m (fun w => a w * F w) v I =
      simplexRaw U m (fun w => oneForm c * F w) v I := by
    refine simplexRaw_congr_strict hv hI m _ _ fun w K hch hs hU _ => ?_
    rw [hca w hch hs hU]
  have hcoeff : simplex U m (fun w => a w * F w) v I = (-1 : ℤ) ^ (m * I.card) •
      (oneForm c * simplexRaw U m F v) I := by
    change (-1 : ℤ) ^ (m * I.card) • simplexRaw U m (fun w => a w * F w) v I = _
    rw [hraw, simplexRaw_oneForm_mul U m F (hF.of_le (by norm_num)) c hc v]
  have hl : (oneForm c * simplex U m F v) I = (-1 : ℤ) ^ (m + m * I.card) •
      (oneForm c * simplexRaw U m F v) I := by
    simp only [oneForm_mul_apply, Finset.smul_sum, simplex]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul_comm, smul_comm ((-1 : ℤ) ^ (m + m * I.card)), smul_smul, smul_smul, ← pow_add]
    congr 1
    have hcard : I.card = (I.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
    have he : m + m * I.card = m * (I.erase i).card + 2 * m := by rw [hcard]; ring
    have hz : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
    rw [he, pow_add (-1 : ℤ) (m * (I.erase i).card) (2 * m), hz, mul_one, pow_add]
  rw [hl, hcoeff, smul_smul, ← pow_add]
  abel

end Simplex

section Covariant

variable {G : Type*} [Group G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  (C : Conn G)

theorem cov_transport_mul {b : ℤ → G} (hb : Tame b) (v : ℤ → ℝ) {l r : ℤ} (hlr : v l ≤ v r)
    {a : (ℤ → ℝ) → Gr ℝ} {f : (ℤ → ℝ) → Gr A} (ha : GCD 1 a) (hf : GCD 1 f) :
    cov (C.liftForm A b l) (fun x => C.z b l r x • (mapHom (algebraMap ℝ A) (a x) * f x)) v =
      C.z b l r v • (mapHom (algebraMap ℝ A) (d a v - C.y b l r v * a v) * f v +
        mapHom (algebraMap ℝ A) (bar (a v)) * cov (C.liftForm A b r) f v) := by
  let j : Gr ℝ →+* Gr A := mapHom (algebraMap ℝ A)
  let F : (ℤ → ℝ) → Gr A := fun x => j (a x) * f x
  have hF : GCD 1 F := (ha.mapHom _ (continuous_algebraMap ℝ A)).mul hf
  have hpar := C.parallel_transport hb v hlr hF
  have hform : C.liftForm A b r v * j (a v) = j (bar (a v)) * C.liftForm A b r v := by
    rw [odd_mul (f := C.liftForm A b r v) (central_mapHom _) (by simp [Conn.liftForm, Conn.form, bar_mapHom, bar_oneForm]),
      show bar (j (a v)) = j (bar (a v)) from (bar_mapHom _ _)]
  have he : cov (C.liftForm A b r) F v = j (d a v) * f v + j (bar (a v)) * cov (C.liftForm A b r) f v := by
    unfold cov F j
    rw [d_mul (ha.mapHom _ (continuous_algebraMap ℝ A)) hf,
      d_mapHom _ (continuous_algebraMap ℝ A) ha, ← bar_mapHom, ← mul_assoc]
    change _ + _ + C.liftForm A b r v * _ * f v = _
    rw [hform, mul_assoc, mul_add]
    rw [show j (bar (a v)) = bar ((mapHom (algebraMap ℝ A)) (a v)) from (bar_mapHom _ _).symm]
    abel
  change C.z b l r v • cov (C.liftForm A b r) F v - cov (C.liftForm A b l)
    (fun x => C.z b l r x • F x) v = j (C.y b l r v) * (C.z b l r v • F v) at hpar
  rw [he] at hpar
  have h : cov (C.liftForm A b l) (fun x => C.z b l r x • F x) v =
      C.z b l r v • (j (d a v) * f v + j (bar (a v)) * cov (C.liftForm A b r) f v) -
      j (C.y b l r v) * (C.z b l r v • F v) := by rw [← hpar]; abel
  change cov (C.liftForm A b l) (fun x => C.z b l r x • F x) v = _
  rw [h, mul_smul_comm, ← smul_sub, show F v = j (a v) * f v from rfl,
    map_sub, map_mul, sub_mul, mul_assoc]
  dsimp only [j]
  abel_nf

end Covariant

theorem openCuts_tailFix_chain {m : ℕ} {v w : ℤ → ℝ} (hv : OpenCuts v) (h : Chain m v w)
    (hs : ∀ i : ℕ, i < m → w i < w ((i + 1 : ℕ) : ℤ)) : OpenCuts (tailFix m w) := by
  refine ⟨strictMono_int_of_lt_succ fun i => ?_, ?_⟩
  · by_cases hi : i < 0
    · have h0 : i + 1 ≤ 0 := by omega
      rw [tailFix, ite_eq_left (by omega), tailFix, ite_eq_left (by omega), h.1 i (Or.inl hi.le), h.1 (i + 1) (Or.inl h0)]
      exact hv.strict (by omega)
    · by_cases hm : i < (m : ℤ)
      · have hi' : i = (i.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [tailFix, ite_eq_left (by omega), tailFix, ite_eq_left (by omega), hi', ← Int.natCast_succ]
        exact hs i.toNat (by omega)
      · by_cases he : i = (m : ℤ)
        · subst i
          simp [tailFix]
        · rw [tailFix, ite_eq_right (by omega), tailFix, ite_eq_right (by omega)]
          push_cast
          linarith
  · obtain ⟨j, hj⟩ := hv.past
    have hj0 := hv.strict.lt_iff_lt.mp (show v j < v 0 by linarith)
    refine ⟨j, ?_⟩
    rw [tailFix, ite_eq_left (by omega), tailFix, ite_eq_left (by omega), h.1 j (Or.inl hj0.le), h.1 0 (Or.inl le_rfl)]
    exact hj

theorem openCuts_strict_chain {m : ℕ} {U : ℝ} {v w : ℤ → ℝ} (hv : OpenCuts v)
    (h : Chain m v w) (hs : ∀ i : ℕ, i < m → w i < w ((i + 1 : ℕ) : ℤ))
    (hU : w m < U) (hnext : U ≤ v ((m + 1 : ℕ) : ℤ)) : OpenCuts w := by
  refine ⟨strictMono_int_of_lt_succ fun i => ?_, ?_⟩
  · by_cases hi : i < 0
    · rw [h.1 i (Or.inl hi.le), h.1 (i + 1) (Or.inl (by omega))]
      exact hv.strict (by omega)
    · by_cases hm : i < (m : ℤ)
      · have he : i = (i.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [he, ← Int.natCast_succ]
        exact hs i.toNat (by omega)
      · by_cases he : i = (m : ℤ)
        · subst i
          change w (m : ℤ) < w ((m + 1 : ℕ) : ℤ)
          rw [h.1 ((m + 1 : ℕ) : ℤ) (Or.inr (by omega))]
          exact hU.trans_le hnext
        · rw [h.1 i (Or.inr (by omega)), h.1 (i + 1) (Or.inr (by omega))]
          exact hv.strict (by omega)
  · obtain ⟨j, hj⟩ := hv.past
    have hj0 := hv.strict.lt_iff_lt.mp (show v j < v 0 by linarith)
    exact ⟨j, by rw [h.1 j (Or.inl hj0.le), h.1 0 (Or.inl le_rfl)]; exact hj⟩

section Support

variable {A : Type*} [NormedRing A] {N : ℤ}

def Below (N : ℤ) (f : Gr A) : Prop := ∀ J, (∃ i ∈ J, N < i) → f J = 0

theorem Below.zero (N : ℤ) : Below N (0 : Gr A) := fun _ _ => rfl

theorem Below.one (N : ℤ) : Below N (1 : Gr A) := by
  intro J hJ
  obtain ⟨i,hi,_⟩ := hJ
  rw [one_apply, ite_eq_right (Finset.ne_empty_of_mem hi)]

theorem Below.add {f g : Gr A} (hf : Below N f) (hg : Below N g) : Below N (f + g) :=
  fun J hJ => by rw [Gr.add_apply, hf J hJ, hg J hJ, add_zero]

theorem Below.sub {f g : Gr A} (hf : Below N f) (hg : Below N g) : Below N (f - g) :=
  fun J hJ => by rw [Gr.sub_apply, hf J hJ, hg J hJ, sub_zero]

theorem Below.smul {R : Type*} [SMulZeroClass R A] (r : R) {f : Gr A} (hf : Below N f) : Below N (r • f) :=
  fun J hJ => by rw [Gr.smul_apply, hf J hJ, smul_zero]

theorem Below.sum {ι : Type*} {s : Finset ι} {f : ι → Gr A} (hf : ∀ j ∈ s, Below N (f j)) : Below N (∑ j ∈ s, f j) :=
  fun J hJ => by rw [Gr.sum_apply]; exact Finset.sum_eq_zero fun i hi => hf i hi J hJ

theorem Below.mono {M : ℤ} {f : Gr A} (hf : Below N f) (h : N ≤ M) : Below M f :=
  fun J ⟨i,hi,h_i⟩ => hf J ⟨i,hi,h.trans_lt h_i⟩

theorem Below.mul {f g : Gr A} (hf : Below N f) (hg : Below N g) : Below N (f * g) := by
  intro I hI
  obtain ⟨i,hi,hNi⟩ := hI
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases h : i ∈ J
  · rw [hf J ⟨i,h,hNi⟩, zero_mul, smul_zero]
  · rw [hg _ ⟨i,Finset.mem_sdiff.mpr ⟨hi,h⟩,hNi⟩, mul_zero, smul_zero]

theorem Below.shift {f : (ℤ → ℝ) → Gr A} (v : ℤ → ℝ) (m : ℤ) (hf : Below N (f (v ∘ Reidx.shift m))) :
    Below (N + m) (pull (Reidx.shift m) f v) := by
  intro I hI
  obtain ⟨i,hi,hNi⟩ := hI
  rw [pull, push_shift_apply]
  exact hf _ ⟨i-m, Finset.mem_image.mpr ⟨i,hi,rfl⟩,by omega⟩

theorem Below.oneForm {c : ℤ → A} (hc : ∀ i, N < i → c i = 0) : Below N (oneForm c) := by
  intro J hJ
  by_cases h : J.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨j,hj,hj'⟩ := hJ
    have hi : j = i := Finset.mem_singleton.mp hj
    subst j
    rw [oneForm_apply, Finset.sum_singleton, ite_eq_left rfl, hc _ hj']
  · exact oneForm_of_card_ne _ h

variable [NormedAlgebra ℝ A]

theorem Below.d {f : (ℤ → ℝ) → Gr A} (hf : LowEq N f) (hdeg : ∀ w, Below N (f w)) (v : ℤ → ℝ) : Below N (d f v) := by
  intro J ⟨i,hi,hNi⟩
  rw [d_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_cases h : j = i
  · subst j
    have he : (fun w => f (update v i w) (J.erase i)) = fun _ => f v (J.erase i) := by
      funext w
      rw [hf _ _ fun k hk => update_of_ne (by omega) _ _]
    change (-1 : ℤ) ^ _ • deriv (fun w => f (update v i w) (J.erase i)) (v i) = 0
    rw [he, deriv_const, smul_zero]
  · have he : (fun w => f w (J.erase j)) = fun _ => 0 := funext fun w =>
      hdeg w _ ⟨i, Finset.mem_erase.mpr ⟨Ne.symm h,hi⟩, hNi⟩
    rw [he, pd_const, smul_zero]

end Support

section CoefPast

variable {G : Type*} [Group G] (C : Conn G) {b : ℤ → G} {N : ℤ}
    (hj : ∀ i, b i ≠ b (i + 1) → i ≤ N)
include hj

theorem form_time_past {v w : ℤ → ℝ} (h : ∀ i ≤ N, v i = w i) {l : ℤ} (hl : l ≤ N) :
    C.form b l v = C.form b l w := by
  have he (s : ℝ) : C.a v b s = C.a w b s := funext fun i => C.irrel v w b s i fun j hj' => h _ (hj j hj')
  unfold Conn.form
  congr 1
  funext i
  simp only [Conn.endpoint, h l hl, he, Conn.theta]

theorem omega_time_past {v w : ℤ → ℝ} (h : ∀ i ≤ N, v i = w i) {l : ℤ} (hl : l ≤ N) :
    C.omega b l v = C.omega b l w := by
  ext I
  simp only [Conn.omega, d_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (Ops.pd_congr i ?_)
  exact Eventually.of_forall fun t => congrArg (fun a : Gr ℝ => a _) (form_time_past C hj (times_update h i t) hl)

theorem y_time_past (hb : Tame b) {v w : ℤ → ℝ} (h : ∀ i ≤ N, v i = w i) {l r : ℤ} (hl : l ≤ N) (hr : r ≤ N) :
    C.y b l r v = C.y b l r w := by
  rw [C.y_eq hb, C.y_eq hb, form_time_past C hj h hl, form_time_past C hj h hr, d_scalar, d_scalar]
  congr 3
  funext i
  apply Ops.pd_congr i
  exact Eventually.of_forall fun t => by
    have h' := times_update h i t
    have he (s : ℝ) : C.a (update v i t) b s = C.a (update w i (t + (w i - v i))) b s :=
      funext fun j => C.irrel _ _ b s j fun k hk => h' k (hj k hk)
    simp only [Conn.logZ, Conn.theta, he, h' l hl, h' r hr]

theorem form_below {l : ℤ} (hl : l ≤ N) (v : ℤ → ℝ) : Below N (C.form b l v) := by
  apply Below.oneForm
  intro i hi
  have hz : b i = b (i+1) := by by_contra h; exact (not_le_of_gt hi) (hj i h)
  simp only [Conn.endpoint, C.jump _ _ _ _ hz, ite_eq_right (show l ≠ i by omega), add_zero]

theorem omega_below {l : ℤ} (hl : l ≤ N) (v : ℤ → ℝ) : Below N (C.omega b l v) :=
  Below.d (fun _ _ h => form_time_past C hj h hl) (form_below C hj hl) v

theorem y_below (hb : Tame b) {l r : ℤ} (hl : l ≤ N) (hr : r ≤ N) (v : ℤ → ℝ) : Below N (C.y b l r v) := by
  rw [C.y_eq hb]
  apply Below.sub ((form_below C hj hr v).sub (form_below C hj hl v))
  apply Below.d
  · intro w w' h
    have he (s : ℝ) : C.a w b s = C.a w' b s := funext fun i => C.irrel w w' b s i fun j hj' => h _ (hj j hj')
    simp only [Conn.logZ, Conn.theta, h l hl, h r hr, he]
  · intro w J hJ
    obtain ⟨i,hi,_⟩ := hJ
    rw [scalar_apply, ite_eq_right (Finset.ne_empty_of_mem hi)]

end CoefPast

section Sum

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

theorem sum_cut_coefficients (B D W : V) (c l r e f p : ℕ → V) (hl : HasSum l D) (hr : HasSum r W)
    (he : Summable e) (hf : Summable f) {P : V} (hp : HasSum p P)
    (hzero : l 0 = 0 ∧ r 0 = 0 ∧ e 0 = 0)
    (hface : ∀ n, l (n+1) + r (n+1) = e (n+1) + f n)
    (hcoeff : ∀ n, c n = (if n = 0 then B else 0) + (e n + f n) + p n) :
    HasSum c (B + (D + W) + P) := by
  have hld : HasSum (fun n => l n + r n) (D + W) := hl.add hr
  have hld' : HasSum (fun n => l (n+1) + r (n+1)) (D+W) := by
    simpa only [Finset.sum_range_one, hzero.1, hzero.2.1, add_zero, sub_zero] using (hasSum_nat_add_iff' 1).mpr hld
  have he' : HasSum (fun n => e (n+1)) (∑' n, e n) := by
    simpa only [Finset.sum_range_one, hzero.2.2, sub_zero] using (hasSum_nat_add_iff' 1).mpr he.hasSum
  have hes := he'.add hf.hasSum
  simp_rw [hface] at hld'
  have hh := hes.unique hld'
  have h := ((hasSum_ite_eq (0:ℕ) B).add (he.hasSum.add hf.hasSum)).add hp
  rw [hh] at h
  have hc : c = fun n => (if n = 0 then B else 0) + (e n + f n) + p n := funext hcoeff
  rwa [hc]

end Sum

section Setting

open Bost.Index.Concat

variable {G X : Type*} [Group G] {Gh D : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X]
  (S : Setting G X Gh D)

omit [Countable X] in
theorem form_ext_chain {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 1) → Gh)
    {v w : ℤ → ℝ} (hv : OpenCuts v) (hch : Chain m v w)
    (hs : ∀ i : ℕ, i < m → w i < w ((i + 1 : ℕ) : ℤ)) :
    S.C.form (S.lift (S.ext b g)) 0 w = S.C.form (S.lift b) 0 v := by
  let w' := tailFix m w
  have hw' := openCuts_tailFix_chain hv hch hs
  have hw'e : ∀ i ≤ (m : ℤ), w' i = w i := fun i hi => ite_eq_left hi
  have ht : Tame (S.lift (trunc 0 b)) := tame_lift S (jumps_trunc hb 0)
  have he : ∀ i, 0 < i → S.lift (trunc 0 b) i = S.lift (trunc 0 b) (i + 1) := by
    intro i hi
    simp only [Setting.lift, comp_apply, trunc, Nat.cast_zero, min_eq_right hi.le, min_eq_right (show 0 ≤ i + 1 by omega)]
  have h1 : S.C.form (S.lift (S.ext b g)) 0 w' = S.C.form (S.lift (trunc 0 b)) 0 v :=
    (agreement S.C hw' (tame_lift S (jumps_ext S hb g)) ht
      (fun i hi => by simp only [Setting.lift, comp_apply, trunc, Nat.cast_zero, min_eq_left hi, ext_nonpos S b g hi])
      (fun i hi => (hw'e i (by omega)).trans (hch.1 i (Or.inl hi))) he).form 0 le_rfl le_rfl
  have h2 : S.C.form (S.lift b) 0 v = S.C.form (S.lift (trunc 0 b)) 0 v :=
    (agreement S.C hv (tame_lift S hb) ht
      (fun i hi => by simp only [Setting.lift, comp_apply, trunc, Nat.cast_zero, min_eq_left hi])
      (fun _ _ => rfl) he).form 0 le_rfl le_rfl
  have h3 : S.C.form (S.lift (S.ext b g)) 0 w' = S.C.form (S.lift (S.ext b g)) 0 w :=
    (agreement S.C hw' (tame_lift S (jumps_ext S hb g)) (tame_lift S (jumps_ext S hb g))
      (fun _ _ => rfl) hw'e (fun i hi => by simp only [Setting.lift, comp_apply, ext_const S b g hi])).form 0 (by omega) (by omega)
  exact h3.symm.trans (h1.trans h2.symm)

omit [Countable X] in
theorem form_col_shift (hC : S.C.RespectsCosetLabels S.o) {b : ℤ → X} (hb : FiniteJumps b)
    {m : ℕ} (g : Fin (m + 1) → Gh) :
    pull (Reidx.shift m) (S.C.form (S.lift (S.col b g)) 0) = S.C.form (S.lift (S.ext b g)) m := by
  have ht := tame_lift S (jumps_ext S hb g)
  let L : ℤ → G := fun i => (S.W.total g)⁻¹ * S.lift (S.ext b g) (i + m)
  have hL := S.C.shift_compatible ht m (S.W.total g)⁻¹
  have he : S.C.form (S.lift (S.col b g)) 0 = S.C.form L 0 := by
    funext w
    exact form_congr S.C (fun s i => hC _ _ (tame_lift S (jumps_col S hb g)) hL.tame'
      (fun j => by simp only [Setting.lift, comp_apply, col_apply, mul_smul, S.hσ]) w s i) 0
  rw [he]
  simpa only [Reidx.shift_apply, zero_add] using hL.form 0

omit [Countable X] [CompleteSpace D] in
private theorem mapHom_real_smul (r : ℝ) (f : Gr ℝ) :
    mapHom (algebraMap ℝ D) (r • f) = r • mapHom (algebraMap ℝ D) f := by
  ext J
  change (algebraMap ℝ D) (r * f J) = r • (algebraMap ℝ D) (f J)
  rw [map_mul, Algebra.smul_def]

omit [Countable X] in
theorem cov_integrand (hC : S.C.RespectsCosetLabels S.o) {b : ℤ → X} (hb : FiniteJumps b)
    (m : ℕ) (g : Fin (m + 1) → Gh) {a : Setting.Form X ℝ} {f : Setting.Form X D}
    (ha : GCD 1 (a (S.ext b g))) (hf : GCD 1 (f (S.col b g))) {w : ℤ → ℝ} (hw : w 0 ≤ w m)
    (hbar : bar (a (S.ext b g) w) = (-1 : ℤ) ^ (m + 1) • a (S.ext b g) w) :
    (-1 : ℤ) ^ m • cov (S.C.liftForm D (S.lift (S.ext b g)) 0) (S.integrand m a f b g) w +
      S.integrand m a (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g w =
    S.integrand m (S.interior m a) f b g w := by
  have h := cov_transport_mul S.C (tame_lift S (jumps_ext S hb g)) w hw ha (hf.pull (Reidx.shift m))
  have he : pull (Reidx.shift m) (cov (S.C.liftForm D (S.lift (S.col b g)) 0) (f (S.col b g))) w =
      cov (S.C.liftForm D (S.lift (S.ext b g)) m) (pull (Reidx.shift m) (f (S.col b g))) w := by
    rw [cov, d_pull hf]
    simp only [cov, pull, _root_.map_add, map_mul, Conn.liftForm, push_mapHom]
    rw [show push (Reidx.shift m) (S.C.form (S.lift (S.col b g)) 0 (w ∘ Reidx.shift m)) =
      S.C.form (S.lift (S.ext b g)) m w from congrFun (form_col_shift S hC hb g) w]
  have hfun : S.integrand m a f b g = fun w => S.C.z (S.lift (S.ext b g)) 0 m w •
      (mapHom (algebraMap ℝ D) (a (S.ext b g) w) * pull (Reidx.shift m) (f (S.col b g)) w) := by
    funext v
    simp only [Setting.integrand, Setting.transport, mapHom_real_smul, smul_mul_assoc]
  rw [hfun, h]
  simp only [Setting.integrand, Setting.transport, Setting.interior, mapHom_real_smul,
    he, hbar, map_zsmul, smul_add, ← smul_mul_assoc, smul_comm ((-1 : ℤ) ^ m), smul_smul]
  have hs : (-1 : ℤ) ^ (m + 1 + m) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
  rw [← pow_add, hs, neg_one_zsmul, smul_neg, neg_mul]
  abel

omit [Countable X] in
theorem cov_simplex_integrand (hC : S.C.RespectsCosetLabels S.o) {b : ℤ → X} (hb : FiniteJumps b)
    (m : ℕ) (g : Fin (m + 1) → Gh) {a : Setting.Form X ℝ} {f : Setting.Form X D}
    (ha : GCD 1 (a (S.ext b g))) (hf : GCD 1 (f (S.col b g))) {v : ℤ → ℝ} (hv : OpenCuts v)
    {U : ℝ} (hU : v 0 < U) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hlow : LowEq (m : ℤ) (S.integrand m a f b g))
    (htop : 0 < m → ∀ w, w 0 = v 0 → S.integrand m a f b g (update w (m : ℤ) U) = 0)
    (hbar : ∀ w, Chain m v w → (∀ i : ℕ, i < m → w i < w ((i + 1 : ℕ) : ℤ)) → w m < U →
      bar (a (S.ext b g) w) = (-1 : ℤ) ^ (m + 1) • a (S.ext b g) w) :
    cov (S.C.liftForm D (S.lift b) 0) (simplex U m (S.integrand m a f b g)) v I +
      simplex U m (S.integrand m a (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g) v I =
      simplex U m (S.integrand m (S.interior m a) f b g) v I +
      (-1 : ℤ) ^ m • ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k •
        simplex U (m - 1) (pull (Reidx.degen ((k + 1 : ℕ) : ℤ)) (S.integrand m a f b g)) v I := by
  let F := S.integrand m a f b g
  let A₀ := S.C.liftForm D (S.lift (S.ext b g)) 0
  let c : ℤ → D := fun i => algebraMap ℝ D (S.C.endpoint (S.lift b) v 0 i)
  have hF : GCD 1 F := ((GCD.smul ((S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m).of_le (by simp)) ha).mapHom _
    (continuous_algebraMap ℝ D)).mul (hf.pull _)
  have hA : GCD 1 A₀ := (S.C.lift_cd (tame_lift S (jumps_ext S hb g)) 0).of_le (by simp)
  have hc : ∀ i, 0 < i → c i = 0 := by
    intro i hi
    have hz := S.C.window v (S.lift b) (v 0) i (tame_lift S hb) hv.strict.monotone (fun ht => by
      linarith [hv.strict.monotone hi.le, ht.2])
    simp [c, Conn.endpoint, hz, hi.ne]
  have hcv : S.C.liftForm D (S.lift b) 0 v = oneForm c := by
    simp only [Conn.liftForm, Conn.form, mapHom_oneForm, c]
  have hca : ∀ w, Chain m v w → (∀ i : ℕ, i < m → w i < w ((i + 1 : ℕ) : ℤ)) → A₀ w = oneForm c := by
    intro w hw hs
    rw [show A₀ w = S.C.liftForm D (S.lift b) 0 v by
      simp only [A₀, Conn.liftForm, form_ext_chain S hb g hv hw hs], hcv]
  have hav := hca v ⟨fun _ _ => rfl, fun i hi => hv.strict.monotone (by omega)⟩ fun i hi => hv.strict (by omega)
  have hcov : cov (S.C.liftForm D (S.lift b) 0) (simplex U m F) v = cov A₀ (simplex U m F) v := by
    unfold cov
    rw [hav, hcv]
  rw [hcov, simplex_cov hU hI m F A₀ hF (hA.of_le (by norm_num)) hlow htop c hc hav
    (fun w hw hs _ => hca w hw hs)]
  let E := S.integrand m a (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g
  let G := S.integrand m (S.interior m a) f b g
  have hE : GCD 0 E := ((GCD.smul ((S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m).of_le (by simp))
    (ha.of_le (by norm_num))).mapHom _ (continuous_algebraMap ℝ D)).mul
    (((hf.d (by norm_num)).add (((S.C.lift_cd (tame_lift S (jumps_col S hb g)) 0).of_le (by simp)).mul
      (hf.of_le (by norm_num)))).pull _)
  have hAF : GCD 0 (cov A₀ F) := (hF.d (by norm_num)).add ((hA.of_le (by norm_num)).mul (hF.of_le (by norm_num)))
  have hRaw : simplexRaw U m (fun w => (-1 : ℤ) ^ m • cov A₀ F w + E w) v I = simplexRaw U m G v I := by
    refine simplexRaw_congr_strict hU hI m _ _ fun w K hch hs hW _ => ?_
    exact congrArg (fun z : Gr D => z K) (cov_integrand S hC hb m g ha hf (chain_le hch (Nat.zero_le m) le_rfl) (hbar w hch hs hW))
  have hsum : (-1 : ℤ) ^ m • simplex U m (cov A₀ F) v I + simplex U m E v I = simplex U m G v I := by
    unfold simplex
    dsimp only
    rw [simplexRaw_add' U m (hAF.zsmul _) hE v, Gr.add_apply, simplexRaw_zsmul, Gr.smul_apply] at hRaw
    rw [smul_comm ((-1 : ℤ) ^ m), ← smul_add, hRaw]
  change ((-1 : ℤ) ^ m • simplex U m (cov A₀ F) v I + _) + simplex U m E v I = simplex U m G v I + _
  rw [add_right_comm, hsum]

omit [Countable X] in
theorem evList_label_eq (u : List Letter) {L L' : ℤ → X} (h : ∀ i ≤ (listLen u : ℤ), L i = L' i) :
    S.evList u L = S.evList u L' := by
  induction u generalizing L L' with
  | nil => rfl
  | cons l u ih =>
    have htr : trunc (letterLen l) L = trunc (letterLen l) L' := by
      funext i
      apply h
      rw [Setting.listLen_cons, Nat.cast_add]
      exact (min_le_right _ _).trans (by omega)
    have hdrop : S.evList u (drop (letterLen l) L) = S.evList u (drop (letterLen l) L') := by
      apply ih
      intro i hi
      apply h
      rw [Setting.listLen_cons, Nat.cast_add]
      omega
    funext w
    simp only [Setting.evList, concat, htr, hdrop]

omit [Countable X] in
theorem letter_time_past (l : Letter) (L : ℤ → X) (hL : FiniteJumps L) {v w : ℤ → ℝ}
    (h : ∀ i ≤ (letterLen l : ℤ), v i = w i) :
    S.letterForm l (trunc (letterLen l) L) v = S.letterForm l (trunc (letterLen l) L) w := by
  have hj : ∀ i, S.lift (trunc (letterLen l) L) i ≠ S.lift (trunc (letterLen l) L) (i + 1) → i ≤ (letterLen l : ℤ) := by
    intro i hi
    by_contra h'
    apply hi
    simp only [Setting.lift, comp_apply, trunc, min_eq_right (by omega : (letterLen l : ℤ) ≤ i),
      min_eq_right (by omega : (letterLen l : ℤ) ≤ i + 1)]
  cases l with
  | h => rfl
  | y => exact y_time_past S.C hj (tame_lift S (jumps_trunc hL _)) h (by decide) (by decide)
  | o => exact omega_time_past S.C hj h (by decide)

omit [Countable X] in
theorem letter_below (l : Letter) (L : ℤ → X) (hL : FiniteJumps L) (v : ℤ → ℝ) :
    Below (letterLen l : ℤ) (S.letterForm l (trunc (letterLen l) L) v) := by
  have hj : ∀ i, S.lift (trunc (letterLen l) L) i ≠ S.lift (trunc (letterLen l) L) (i + 1) → i ≤ (letterLen l : ℤ) := by
    intro i hi
    by_contra h'
    apply hi
    simp only [Setting.lift, comp_apply, trunc, min_eq_right (by omega : (letterLen l : ℤ) ≤ i),
      min_eq_right (by omega : (letterLen l : ℤ) ≤ i + 1)]
  cases l with
  | h => exact Below.one _
  | y => exact y_below S.C hj (tame_lift S (jumps_trunc hL _)) (by decide) (by decide) v
  | o => exact omega_below S.C hj (by decide) v

omit [Countable X] in
theorem evList_below (u : List Letter) {L : ℤ → X} (hL : FiniteJumps L) (v : ℤ → ℝ) : Below (listLen u : ℤ) (S.evList u L v) := by
  induction u generalizing L v with
  | nil => exact Below.one _
  | cons l u ih =>
    change Below (listLen (l :: u) : ℤ) ((-1 : ℤ) ^ (listLen u * letterPar l) •
      (S.letterForm l (trunc (letterLen l) L) v * pull (Reidx.shift (letterLen l)) (S.evList u (drop (letterLen l) L)) v))
    rw [Setting.listLen_cons, Nat.cast_add]
    apply Below.smul
    exact Below.mul ((letter_below S l L hL v).mono (by omega))
      ((Below.shift v (letterLen l : ℤ) (ih (jumps_drop hL _) _)).mono (by omega))

omit [Countable X] in
theorem ev_below {m : ℕ} {x : Word} (hx : x ∈ Homog m) {L : ℤ → X} (hL : FiniteJumps L) (v : ℤ → ℝ) :
    Below (m : ℤ) (S.ev x L v) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,rfl⟩ := hx
    rw [← hz,S.ev_wordOf]
    exact evList_below S _ hL v
  | zero => rw [S.ev_zero]; exact Below.zero _
  | add a b _ _ ha hb => rw [S.ev_add]; exact ha.add hb
  | smul c a _ ha => rw [S.ev_zsmul]; exact Below.smul _ ha

omit [Countable X] in
theorem evList_time_past (u : List Letter) {L : ℤ → X} (hL : FiniteJumps L) {v w : ℤ → ℝ}
    (h : ∀ i ≤ (listLen u : ℤ), v i = w i) : S.evList u L v = S.evList u L w := by
  induction u generalizing L v w with
  | nil => rfl
  | cons l u ih =>
    have h1 : ∀ i ≤ (letterLen l : ℤ), v i = w i := fun i hi => h i (by rw [Setting.listLen_cons, Nat.cast_add]; omega)
    have h2 : S.evList u (drop (letterLen l) L) (v ∘ Reidx.shift (letterLen l)) =
      S.evList u (drop (letterLen l) L) (w ∘ Reidx.shift (letterLen l)) := by
      apply ih (jumps_drop hL _)
      intro i hi
      apply h
      rw [Setting.listLen_cons, Nat.cast_add, Reidx.shift_apply]
      omega
    simp only [Setting.evList, concat, pull, letter_time_past S l L hL h1, h2]

omit [Countable X] in
theorem ev_time_past {m : ℕ} {x : Word} (hx : x ∈ Homog m) {L : ℤ → X} (hL : FiniteJumps L)
    {v w : ℤ → ℝ} (h : ∀ i ≤ (m : ℤ), v i = w i) : S.ev x L v = S.ev x L w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    simp only [S.ev_wordOf]
    exact evList_time_past S _ hL (by simpa [hz] using h)
  | zero => simp [S.ev_zero]
  | add a b _ _ ha hb => simp only [S.ev_add, Pi.add_apply, ha, hb]
  | smul c a _ ha => simp only [S.ev_zsmul, Pi.smul_apply, ha]

omit [Countable X] in
theorem ev_label_eq {m : ℕ} {x : Word} (hx : x ∈ Homog m) {L L' : ℤ → X}
    (h : ∀ i ≤ (m : ℤ), L i = L' i) : S.ev x L = S.ev x L' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    simp only [S.ev_wordOf]
    exact evList_label_eq S _ (by simpa [hz] using h)
  | zero => simp [S.ev_zero]
  | add a b _ _ ha hb => simp only [S.ev_add, Pi.add_apply, ha, hb]
  | smul c a _ ha => simp only [S.ev_zsmul, Pi.smul_apply, ha]

omit [Countable X] in
theorem letter_inv (hC : S.C.RespectsCosetLabels S.o) (l : Letter) {L : ℤ → X} (hL : FiniteJumps L) (γ : G) :
    S.letterForm l (fun i => γ • L i) = S.letterForm l L := by
  let b := S.lift L
  let b' := S.lift (fun i => γ • L i)
  let b'' := fun i => γ * b i
  have hb : Tame b := tame_lift S hL
  have hb' : Tame b' := tame_lift S (hL.comp (γ • ·))
  have hb'' : Tame b'' := hL.comp (fun x => γ * S.σ x)
  have ha (v : ℤ → ℝ) (s : ℝ) (i : ℤ) : S.C.a v b' s i = S.C.a v b s i :=
    (hC b' b'' hb' hb'' (fun i => by simp only [b', b'', b, Setting.lift, comp_apply, mul_smul, S.hσ]) v s i).trans
      (S.C.left v b s i γ)
  have hform (l : ℤ) : S.C.form b' l = S.C.form b l := funext fun v => form_congr S.C (ha v) l
  have hlog : S.C.logZ b' 0 1 = S.C.logZ b 0 1 := by
    funext v
    simp only [Conn.logZ, Conn.theta, ha]
  cases l with
  | h => rfl
  | y =>
    funext v
    change S.C.y b' 0 1 v = S.C.y b 0 1 v
    rw [S.C.y_eq hb', S.C.y_eq hb, hform, hform, hlog]
  | o =>
    change S.C.omega b' 0 = S.C.omega b 0
    unfold Conn.omega
    rw [hform]

omit [Countable X] in
theorem evList_inv (hC : S.C.RespectsCosetLabels S.o) (u : List Letter) {L : ℤ → X} (hL : FiniteJumps L) (γ : G) :
    S.evList u (fun i => γ • L i) = S.evList u L := by
  induction u generalizing L with
  | nil => rfl
  | cons l u ih =>
    funext w
    simp only [Setting.evList, concat]
    rw [show trunc (letterLen l) (fun i => γ • L i) = fun i => γ • trunc (letterLen l) L i from rfl,
      letter_inv S hC l (jumps_trunc hL _) γ,
      show drop (letterLen l) (fun i => γ • L i) = fun i => γ • drop (letterLen l) L i from rfl,
      ih (jumps_drop hL _)]

omit [Countable X] in
theorem ev_inv (hC : S.C.RespectsCosetLabels S.o) {m : ℕ} {x : Word} (hx : x ∈ Homog m) {L : ℤ → X}
    (hL : FiniteJumps L) (γ : G) : S.ev x (fun i => γ • L i) = S.ev x L := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,rfl⟩ := hx
    rw [S.ev_wordOf]
    exact evList_inv S hC _ hL γ
  | zero => simp [S.ev_zero]
  | add a b _ _ ha hb => simp only [S.ev_add, Pi.add_apply, ha, hb]
  | smul c a _ ha => simp only [S.ev_zsmul, Pi.smul_apply, ha]

omit [Countable X] in
theorem ext_merge_face (b : ℤ → X) {m : ℕ} (g : Fin (m + 2) → Gh) (k : Fin (m + 1))
    {i : ℤ} (hi : i ≤ (m + 1 : ℕ)) :
    S.ext b g i = insL ((k : ℤ) + 1) (S.ext b g ((k : ℤ) + 1)) (S.ext b (mergeAt k g)) i := by
  unfold insL
  by_cases h0 : i ≤ 0
  · rw [ite_eq_left (by omega), ext_nonpos S b g h0, ext_nonpos S b _ h0]
  · split_ifs with hlt he
    · rw [ext_pos S b g (by omega), ext_pos S b _ (by omega), min_eq_left (by omega), min_eq_left (by omega),
        pre_mergeAt, ite_eq_left (by omega)]
    · rw [he]
    · rw [ext_pos S b g (by omega), ext_pos S b _ (by omega), min_eq_left (by omega), min_eq_left (by omega),
        pre_mergeAt, ite_eq_right (by omega), show (i - 1).toNat + 1 = i.toNat by omega]

omit [Countable X] in
theorem total_mergeAt {m : ℕ} (g : Fin (m + 2) → Gh) (k : Fin (m + 1)) :
    S.W.total (mergeAt k g) = S.W.total g := by
  unfold Increments.total
  rw [pre_mergeAt, ite_eq_right (by omega)]

omit [Countable X] in
theorem col_merge_face (b : ℤ → X) {m : ℕ} (g : Fin (m + 2) → Gh) (k : Fin (m + 1))
    {i : ℤ} (hi : i ≤ 0) :
    S.col b g i = insL ((k : ℤ) - m) (S.col b g ((k : ℤ) - m)) (drop 1 (S.col b (mergeAt k g))) i := by
  rw [col_apply, ext_merge_face S b g k (by push_cast; omega)]
  have hlt : i + ((m + 1 : ℕ) : ℤ) < (k : ℤ) + 1 ↔ i < (k : ℤ) - m := by omega
  have he : i + ((m + 1 : ℕ) : ℤ) = (k : ℤ) + 1 ↔ i = (k : ℤ) - m := by omega
  simp only [insL, hlt, he]
  split_ifs with h1 h2
  · rw [drop, col_apply, total_mergeAt S]
    congr 2
    push_cast
    ring
  · rw [col_apply]
    congr 2
    push_cast
    ring
  · rw [drop, col_apply, total_mergeAt S]
    congr 2
    push_cast
    ring


omit [Countable X] in
theorem transport_merge_face {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 2) → Gh)
    (k : Fin (m + 1)) {w : ℤ → ℝ} (hw : OpenCuts w) :
    S.transport (S.ext b g) (m + 1) (w ∘ Reidx.degen ((k : ℤ) + 1)) = S.transport (S.ext b (mergeAt k g)) m w := by
  let c := S.lift (S.ext b g) ((k : ℤ) + 1)
  let L := S.lift (S.ext b (mergeAt k g))
  let L' := insB ((k : ℤ) + 1) c L
  let π := Reidx.degen ((k : ℤ) + 1)
  have hL := tame_lift S (jumps_ext S hb (mergeAt k g))
  have hcomp := S.C.face_compatible hL ((k : ℤ) + 1) c
  have ht : Tame L' := hcomp.tame'
  have he : ∀ i ≤ ((m + 1 : ℕ) : ℤ), S.lift (S.ext b g) i = L' i := by
    intro i hi
    simp only [L', L, c, Setting.lift, comp_apply, insB]
    rw [ext_merge_face S b g k hi]
    unfold insL
    split_ifs <;> rfl
  have hπ : π 0 = 0 := by simp [π, Reidx.degen_apply, show (0 : ℤ) < (k : ℤ) + 1 by omega]
  have hπm : π ((m + 1 : ℕ) : ℤ) = m := by
    simp only [π, Reidx.degen_apply, ite_eq_right (show ¬ ((m + 1 : ℕ) : ℤ) < (k : ℤ) + 1 by have := k.isLt; omega)]
    omega
  obtain ⟨j, hj⟩ := hw.past
  have hj' := hw.strict.lt_iff_lt.mp (show w j < w 0 by linarith)
  have hπj : π j = j := by simp only [π, Reidx.degen_apply, ite_eq_left (show j < (k : ℤ) + 1 by omega)]
  have hpast : (w ∘ π) j ≤ (w ∘ π) 0 - 1 := by simpa only [comp_apply, hπj, hπ] using hj.le
  show S.C.z (S.lift (S.ext b g)) 0 (m + 1 : ℕ) (w ∘ π) = S.C.z L 0 m w
  rw [Conn.z, logZ_loc S.C (tame_lift S (jumps_ext S hb g)) ht (hw.strict.monotone.comp π.mono) hpast (by omega) he]
  rw [← Conn.z, hcomp.z w 0 (m + 1 : ℕ)]
  rw [show (Reidx.degen ((k : ℤ) + 1)) 0 = 0 from hπ, show (Reidx.degen ((k : ℤ) + 1)) ((m + 1 : ℕ) : ℤ) = m from hπm]

omit [Countable X] in
theorem pull_col_merge_face {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 2) → Gh)
    (k : Fin (m + 1)) {w : ℤ → ℝ} (hw : OpenCuts w) {f : Setting.Form X D}
    {n : WithTop ℕ∞} (hf : Setting.InputForm n f) :
    pull (Reidx.degen ((k : ℤ) + 1)) (pull (Reidx.shift ((m + 1 : ℕ) : ℤ)) (f (S.col b g))) w =
      pull (Reidx.shift m) (f (S.col b (mergeAt k g))) w := by
  let p : ℤ := (k : ℤ) - m
  let c := S.col b g p
  let L := S.col b (mergeAt k g)
  have hp : p ≤ 0 := by dsimp only [p]; have := k.isLt; omega
  have he : f (S.col b g) = f (insL p c (drop 1 L)) := hf.lab _ _ fun i hi => col_merge_face S b g k hi
  rw [he, pull_pull]
  have hπ : ∀ i : ℤ, (Reidx.degen ((k : ℤ) + 1)).comp (Reidx.shift ((m + 1 : ℕ) : ℤ)) i =
      (Reidx.shift m).comp ((Reidx.shift 1).comp (Reidx.degen p)) i := by
    intro i
    simp only [Reidx.comp_apply, Reidx.shift_apply, Reidx.degen_apply, p, Nat.cast_succ]
    split_ifs <;> omega
  rw [pull_congr hπ, ← pull_pull]
  have hw' := openCuts_shift hw (p := m) (by omega)
  have hopen : OpenTo 0 (w ∘ Reidx.shift m) := by
    exact openCuts_tailFix_chain (m := 0) hw' ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      (fun i hi => absurd hi (Nat.not_lt_zero i))
  exact pull_congr_pt (hf.compat p hp c L _ (jumps_col S hb (mergeAt k g)) hopen)

omit [Countable X] in
theorem integrand_merge_face {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 2) → Gh)
    (k : Fin (m + 1)) {w : ℤ → ℝ} (hw : OpenCuts w) {f : Setting.Form X D}
    {n : WithTop ℕ∞} (hf : Setting.InputForm n f) {x : Word} (hx : x ∈ Homog (m + 1)) (χ : ℝ → ℝ) :
    pull (Reidx.degen ((k : ℤ) + 1)) (S.integrand (m + 1) (cut χ (m + 1) (S.ev x)) f b g) w =
      S.integrand m (cut χ m (S.faceE (k + 1) x)) f b (mergeAt k g) w := by
  let π := Reidx.degen ((k : ℤ) + 1)
  have hπ0 : π 0 = 0 := by simp [π, Reidx.degen_apply, show (0 : ℤ) < (k : ℤ) + 1 by omega]
  have hπm : π ((m + 1 : ℕ) : ℤ) = m := by
    simp only [π, Reidx.degen_apply, ite_eq_right (show ¬ ((m + 1 : ℕ) : ℤ) < (k : ℤ) + 1 by have := k.isLt; omega)]
    omega
  have hcut : chiT χ (m + 1) (w ∘ π) = chiT χ m w := by simp only [chiT, comp_apply, hπ0, hπm]
  have hface : pull π (S.ev x (S.ext b g)) w = S.faceE (k + 1) x (S.ext b (mergeAt k g)) w := by
    rw [ev_label_eq S hx (fun i hi => ext_merge_face S b g k hi)]
    change pull (Reidx.degen ((k : ℤ) + 1)) _ w = _
    exact S.face_ev x (k := (k : ℕ) + 1) (by omega) _ _ w (tame_lift S (jumps_ext S hb (mergeAt k g))) hw
  have htrans := transport_merge_face S hb g k hw
  have hinp := pull_col_merge_face S hb g k hw hf
  change pull π (S.integrand (m + 1) (cut χ (m + 1) (S.ev x)) f b g) w = _
  simp only [Setting.integrand, cut, pull, map_mul, push_mapHom, push_smul] at htrans hinp hface ⊢
  rw [htrans, hcut, hface, hinp]

omit [Countable X] in
theorem simplex_merge_face {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 2) → Gh)
    (k : Fin (m + 1)) {v : ℤ → ℝ} (hv : OpenCuts v) {U : ℝ} (hU : v 0 < U)
    (hnext : U ≤ v ((m + 1 : ℕ) : ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    {f : Setting.Form X D} {n : WithTop ℕ∞} (hf : Setting.InputForm n f) {x : Word} (hx : x ∈ Homog (m + 1))
    (χ : ℝ → ℝ) :
    simplex U m (pull (Reidx.degen ((k : ℤ) + 1)) (S.integrand (m + 1) (cut χ (m + 1) (S.ev x)) f b g)) v I =
      simplex U m (S.integrand m (cut χ m (S.faceE (k + 1) x)) f b (mergeAt k g)) v I := by
  change (-1 : ℤ) ^ (m * I.card) • simplexRaw U m _ v I = (-1 : ℤ) ^ (m * I.card) • simplexRaw U m _ v I
  congr 1
  refine simplexRaw_congr_strict hU hI m _ _ fun w K hch hs hW _ => ?_
  exact congrArg (fun z : Gr D => z K) (integrand_merge_face S hb g k (openCuts_strict_chain hv hch hs hW hnext) hf hx χ)

private theorem hasSum_vint_lab (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    (Φ : (ℤ → X) × (ℤ → X) → D) {M : ℝ} (hM : ∀ g : Fin (m + 1) → Gh, ‖Φ (lab S b g)‖ ≤ M) :
    HasSum (fun z : range (lab S b (n := m)) => S.W.P (m + 1) (lab S b (n := m) ⁻¹' {z.val}) * Φ z.val)
      (∫ᵛ g, Φ (lab S b g) ∂[rowMul; S.W.P (m + 1)]) := by
  have h := hasSum_vint_label (S.W.P (m + 1)) (lab S b (n := m)) (countable_range_lab S hb m)
    (fun z => meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z) Φ hM
  refine (hasSum_subtype_iff_of_support_subset (s := range (lab S b (n := m))) (fun y hy => ?_)).2 h
  by_contra hn
  apply hy
  have he : lab S b (n := m) ⁻¹' {y} = ∅ := by
    ext g
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun h => hn ⟨g, h⟩
  simp only [he, VectorMeasure.empty, zero_mul]

private theorem summable_lab_norm (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) :
    Summable fun y : range (lab S b (n := m)) => ‖S.W.P (m + 1) (lab S b (n := m) ⁻¹' {y.val})‖ := by
  have : Countable (range (lab S b (n := m))) := (countable_range_lab S hb m).to_subtype
  exact summable_norm_part (S.W.P (m + 1)) _
    (fun y => meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) _)
    (fun y y' hyy' => Set.disjoint_left.2 fun g h1 h2 =>
      hyy' (Subtype.ext ((mem_singleton_iff.1 h1).symm.trans (mem_singleton_iff.1 h2))))

theorem cov_vint_lab (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    (Φ : (ℤ → X) × (ℤ → X) → (ℤ → ℝ) → Gr D) (a : (ℤ → ℝ) → Gr D) (v : ℤ → ℝ)
    (hΦ : ∀ g : Fin (m + 1) → Gh, GCD 1 (Φ (lab S b g))) (ha : Central (a v))
    (hBd : ∀ K i, ∃ ε > 0, ∃ M, ∀ (g : Fin (m + 1) → Gh) t, t ∈ Metric.ball (v i) ε →
      ‖Φ (lab S b g) (update v i t) K‖ ≤ M ∧ ‖pd i (fun w => Φ (lab S b g) w K) (update v i t)‖ ≤ M)
    (I : Finset ℤ) :
    cov a (fun w => S.W.vint (fun g : Fin (m + 1) → Gh => Φ (lab S b g) w)) v I =
      S.W.vint (fun g : Fin (m + 1) → Gh => cov a (Φ (lab S b g)) v) I := by
  let L := range (lab S b (n := m))
  let μ : L → D := fun y => S.W.P (m + 1) (lab S b (n := m) ⁻¹' {y.val})
  let F := fun w => S.W.vint (fun g : Fin (m + 1) → Gh => Φ (lab S b g) w)
  have hPoint (K : Finset ℤ) : ∃ M, ∀ g : Fin (m + 1) → Gh, ‖Φ (lab S b g) v K‖ ≤ M := by
    obtain ⟨ε, hε, M, hM⟩ := hBd K 0
    exact ⟨M, fun g => by simpa only [update_eq_self] using (hM g (v 0) (Metric.mem_ball_self hε)).1⟩
  have hSum (K : Finset ℤ) : HasSum (fun y : L => μ y * Φ y.val v K) (F v K) := by
    obtain ⟨M,hM⟩ := hPoint K
    exact hasSum_vint_lab S hS hb m (fun y => Φ y v K) hM
  have hDeriv (i : ℤ) (K : Finset ℤ) : HasSum (fun y : L => μ y * pd i (fun w => Φ y.val w K) v)
      (pd i (fun w => F w K) v) := by
    obtain ⟨ε,hε,M,hM⟩ := hBd K i
    have h₀ := Metric.mem_ball_self hε (x := v i)
    have hBd' : ∀ (y : L) t, t ∈ Metric.ball (v i) ε →
      ‖μ y * pd i (fun w => Φ y.val w K) (update v i t)‖ ≤ ‖μ y‖ * M := by
      rintro ⟨_,g,rfl⟩ t ht
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM g t ht).2 (norm_nonneg _))
    have hDeriv' := hasDerivAt_tsum_of_isPreconnected (y := v i)
      (g := fun (y : L) t => μ y * Φ y.val (update v i t) K)
      (g' := fun (y : L) t => μ y * pd i (fun w => Φ y.val w K) (update v i t))
      ((summable_lab_norm S hS hb m).mul_right M) Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun y t _ => by obtain ⟨g,hg⟩ := y.property; rw [← hg]; exact ((hΦ g K).hasDerivAt_update le_rfl i v t).const_mul _)
      hBd' h₀ (by simpa only [update_eq_self] using (hSum K).summable) h₀
    have heq : (fun t => F (update v i t) K) =ᶠ[𝓝 (v i)] fun t => ∑' y : L, μ y * Φ y.val (update v i t) K := by
      filter_upwards [Metric.ball_mem_nhds _ hε] with t ht
      exact (hasSum_vint_lab S hS hb m (fun y => Φ y (update v i t) K) (fun g => (hM g t ht).1)).tsum_eq.symm
    rw [show pd i (fun w => F w K) v = deriv (fun t => F (update v i t) K) (v i) from rfl,
      (hDeriv'.congr_of_eventuallyEq heq).deriv]
    simp only [update_eq_self]
    refine (Summable.of_norm_bounded ((summable_lab_norm S hS hb m).mul_right M) fun y => ?_).hasSum
    simpa only [update_eq_self] using hBd' y (v i) h₀
  have hL : HasSum (fun y : L => μ y * cov a (Φ y.val) v I) (cov a F v I) := by
    simp only [cov, Gr.add_apply, mul_add]
    refine HasSum.add ?_ (hasSum_mul_gr _ (fun J x => (ha J x).eq) hSum I)
    simp only [d_apply, Finset.mul_sum, mul_smul_comm]
    exact hasSum_sum fun i _ => (hDeriv i (I.erase i)).const_smul _
  choose MF hMF using hPoint
  have hPD : ∀ K i, ∃ M, ∀ g : Fin (m + 1) → Gh, ‖pd i (fun w => Φ (lab S b g) w K) v‖ ≤ M := by
    intro K i
    obtain ⟨ε,hε,M,hM⟩ := hBd K i
    exact ⟨M, fun g => by simpa only [update_eq_self] using (hM g (v i) (Metric.mem_ball_self hε)).2⟩
  choose MD hMD using hPD
  have hR := hasSum_vint_lab S hS hb m (fun y => cov a (Φ y) v I)
    (M := (∑ i ∈ I, MD (I.erase i) i) + ∑ J ∈ I.powerset, ‖a v J‖ * MF (I \ J)) (fun g => by
      simp only [cov, Gr.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [d_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_zsmul_neg_one_pow]
        exact hMD _ _ g
      · exact (norm_mul_apply_le _ _ _).trans (Finset.sum_le_sum fun J _ =>
          mul_le_mul_of_nonneg_left (hMF _ g) (norm_nonneg _)))
  exact hL.unique hR

theorem vint_mergeAt (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) (k : Fin (m + 1))
    (Φ : (ℤ → X) × (ℤ → X) → D) {M : ℝ} (hM : ∀ g : Fin (m + 1) → Gh, ‖Φ (lab S b g)‖ ≤ M) :
    (∫ᵛ g, Φ (lab S b (mergeAt k g)) ∂[rowMul; S.W.P (m + 2)]) =
      (∫ᵛ g, Φ (lab S b g) ∂[rowMul; S.W.P (m + 1)]) := by
  have h1 := hasSum_vint_label (S.W.P (m + 2)) (fun g => lab S b (mergeAt k g))
    ((countable_range_lab S hb m).mono (by rintro z ⟨g, rfl⟩; exact ⟨mergeAt k g, rfl⟩))
    (fun z => meas_lab S hS.meas b (mergeAt k) (fun j => ⟨_, fun g => pre_mergeAt S.W k g j⟩) z) Φ
    (fun g => hM (mergeAt k g))
  have h2 := hasSum_vint_label (S.W.P (m + 1)) (lab S b (n := m)) (countable_range_lab S hb m)
    (fun z => meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z) Φ hM
  have he : ∀ z, ((fun g => lab S b (mergeAt k g)) ⁻¹' {z}) = mergeAt k ⁻¹' (lab S b (n := m) ⁻¹' {z}) := fun _ => rfl
  have hsame : (fun z => S.W.P (m + 2) ((fun g => lab S b (mergeAt k g)) ⁻¹' {z}) * Φ z) =
      (fun z => S.W.P (m + 1) (lab S b (n := m) ⁻¹' {z}) * Φ z) := by
    funext z
    have hmeas : MeasurableSet (lab S b (n := m) ⁻¹' {z}) := meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z
    rw [he, S.W.merge m k _ hmeas]
  rw [hsame] at h1
  exact h1.unique h2

theorem vint_simplex_merge_face (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ}
    (k : Fin (m + 1)) {v : ℤ → ℝ} (hv : OpenCuts v) {U : ℝ} (hU : v 0 < U)
    (hnext : U ≤ v ((m + 1 : ℕ) : ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    {f : Setting.Form X D} {n : WithTop ℕ∞} (hf : Setting.InputForm n f) {x : Word} (hx : x ∈ Homog (m + 1))
    (χ : ℝ → ℝ) {M : ℝ}
    (hM : ∀ g : Fin (m + 1) → Gh, ‖simplex U m (S.integrand m (cut χ m (S.faceE (k + 1) x)) f b g) v I‖ ≤ M) :
    S.W.vint (fun g => simplex U m (pull (Reidx.degen ((k : ℤ) + 1))
      (S.integrand (m + 1) (cut χ (m + 1) (S.ev x)) f b g)) v) I =
    S.W.vint (fun g => simplex U m (S.integrand m (cut χ m (S.faceE (k + 1) x)) f b g) v) I := by
  change (∫ᵛ g, simplex U m (pull (Reidx.degen ((k : ℤ) + 1))
      (S.integrand (m + 1) (cut χ (m + 1) (S.ev x)) f b g)) v I ∂[rowMul; S.W.P (m + 2)]) = _
  simp_rw [simplex_merge_face S hb _ k hv hU hnext hI hf hx χ]
  exact vint_mergeAt S hS hb m k (fun z => simplex U m (igr S m (cut χ m (S.faceE (k + 1) x)) f z) v I) hM

omit [Countable X] in
theorem gcd1_cut_ev {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) (x : Word) {L : ℤ → X} (hL : FiniteJumps L) :
    GCD 1 (cut χ m (S.ev x) L) := by
  apply GCD.smul
  · exact CD.comp (g := χ) (f := fun v => v (m : ℤ) - v 0) (hχ.smooth.of_le (by simp))
      ((CD.coord _).sub (CD.coord _))
  · exact (S.gcd_ev x L (tame_lift S hL)).of_le (by simp)

omit [Countable X] in
theorem cut_ev_past (χ : ℝ → ℝ) {m : ℕ} {x : Word} (hx : x ∈ Homog m) : Past m (cut χ m (S.ev x)) where
  past L hL w w' h := by
    simp only [cut, chiT, h _ le_rfl, h 0 (by omega), ev_time_past S hx hL h]
  deg L hL w J hJ := by
    exact ((ev_below S hx hL w).smul (chiT χ m w)) J hJ

omit [Countable X] in
theorem cut_ev_inv (hC : S.C.RespectsCosetLabels S.o) (χ : ℝ → ℝ) {m : ℕ} {x : Word} (hx : x ∈ Homog m) :
    InvCoef (G := G) (cut χ m (S.ev x)) := by
  intro L hL γ
  funext w
  simp only [cut, ev_inv S hC hx hL γ]

omit [Countable X] in
theorem cut_ev_coef {χ : ℝ → ℝ} (hχ : Cutoff χ) {m : ℕ} {x : Word} (hx : x ∈ Homog m)
    (hB : ∀ J, ∃ M, ∀ L w, FiniteJumps L → MonoTo m w → ‖cut χ m (S.ev x) L w J‖ ≤ M) :
    Coef m 3 (cut χ m (S.ev x)) where
  lab L L' h := funext fun w => by simp only [cut, ev_label_eq S hx h]
  supp L w _ h := by simp only [cut, chiT, hχ.zero _ h.le, zero_smul]
  cont L hL := (gcd1_cut_ev S hχ m x hL).of_le (by simp)
  bdd := hB

omit [Countable X] in
theorem cut_integrand_low {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 1) → Gh)
    {f : Setting.Form X D} {n : WithTop ℕ∞} (hf : Setting.InputForm n f) {x : Word} (hx : x ∈ Homog m) (χ : ℝ → ℝ) :
    LowEq (m : ℤ) (S.integrand m (cut χ m (S.ev x)) f b g) := by
  intro v w h
  have hz := z_past S b g h
  have he := ev_time_past S hx (jumps_ext S hb g) h
  have hcut : chiT χ m v = chiT χ m w := by simp only [chiT, h _ le_rfl, h 0 (by omega)]
  have hp : f (S.col b g) (v ∘ Reidx.shift m) = f (S.col b g) (w ∘ Reidx.shift m) :=
    hf.past _ _ _ fun i hi => h (i + m) (by omega)
  simp only [Setting.integrand, Setting.transport, cut, hz, he, hcut, pull, hp]

omit [Countable X] in
theorem cut_integrand_top {b : ℤ → X} {m : ℕ} (g : Fin (m + 1) → Gh) {f : Setting.Form X D}
    {x : Word} {χ : ℝ → ℝ} (hχ : Cutoff χ) {v : ℤ → ℝ} {U : ℝ} (hU : v 0 + 3 ≤ U) :
    0 < m → ∀ w, w 0 = v 0 → S.integrand m (cut χ m (S.ev x)) f b g (update w (m : ℤ) U) = 0 := by
  intro hm w hw
  have hz : chiT χ m (update w (m : ℤ) U) = 0 := by
    rw [chiT, update_self, update_of_ne (by omega : (0 : ℤ) ≠ m), hw]
    exact hχ.zero _ (by linarith)
  simp only [Setting.integrand, cut, hz, zero_smul, smul_zero, _root_.map_zero, zero_mul]

omit [Countable X] in
theorem cut_w_bar {χ : ℝ → ℝ} (m : ℕ) (L : ℤ → X) (hL : FiniteJumps L) {w : ℤ → ℝ} (hw : OpenCuts w) :
    bar (cut χ m (S.coeffW m) L w) = (-1 : ℤ) ^ (m + 1) • cut χ m (S.coeffW m) L w := by
  have h := (Kernel.degree_W S.C (tame_lift S hL) w m 0).parity
  rw [← S.coeffW_zero_eq m L hw (tame_lift S hL)] at h
  ext I
  simp only [cut, bar_apply, Gr.smul_apply]
  have h' := congrArg (fun z : Gr ℝ => z I) h
  simp only [bar_apply, Gr.smul_apply] at h'
  rw [smul_comm ((-1 : ℤ) ^ I.card), h', smul_comm (chiT χ m w)]

omit [Countable X] in
theorem interior_cut {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) (x : Word)
    (hx : x ∈ Homog m) (L : ℤ → X) (hL : FiniteJumps L) {w : ℤ → ℝ} (hw : OpenCuts w) :
    S.interior m (cut χ m (S.ev x)) L w = chiT χ m w • S.ev (Word.d₀ x) L w +
      (-1 : ℤ) ^ m • (dchiT χ m w * S.ev x L w) := by
  have hc : CD 1 (chiT χ m) := CD.comp (g := χ) (f := fun v => v (m : ℤ) - v 0) (hχ.smooth.of_le (by simp))
    ((CD.coord _).sub (CD.coord _))
  have ha := (S.gcd_ev x L (tame_lift S hL)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hd : oneForm (fun i => algebraMap ℝ ℝ (pd i (chiT χ m) w)) = dchiT χ m w := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, d_scalar] using d_chiT (hχ.smooth.differentiable (by simp)) m w
  rw [← S.interior_ev hx L w (tame_lift S hL) hw]
  change (-1 : ℤ) ^ m • (d (fun v => chiT χ m v • S.ev x L v) w -
    S.C.y (S.lift L) 0 m w * (chiT χ m w • S.ev x L w)) =
      chiT χ m w • ((-1 : ℤ) ^ m • (d (S.ev x L) w - S.C.y (S.lift L) 0 m w * S.ev x L w)) +
        (-1 : ℤ) ^ m • (dchiT χ m w * S.ev x L w)
  rw [d_smul hc ha, hd, mul_smul_comm, add_sub_assoc, ← smul_sub, smul_add,
    smul_comm ((-1 : ℤ) ^ m)]
  abel


omit [Countable X] in
theorem twist_cutW (i j : ℕ) (χ : ℝ → ℝ) (L : ℤ → X) (hL : FiniteJumps L) {w : ℤ → ℝ}
    (hw : OpenCuts w) :
    twist j (cut χ i (S.coeffW i)) L w = (-1 : ℤ) ^ (j * (i + 1)) • cut χ i (S.coeffW i) L w := by
  rcases Nat.even_or_odd j with hj | hj
  · ext J
    simp only [twist, tw, Gr.mk_apply, pow_mul, hj.neg_one_pow, one_pow, one_smul]
  · have h := cut_w_bar S i L hL hw (χ := χ)
    ext J
    have hJ := congrArg (fun f : Gr ℝ => f J) h
    simpa only [twist, tw, Gr.mk_apply, Gr.smul_apply, pow_mul, hj.neg_one_pow, bar_apply] using hJ

omit [Countable X] in
theorem concat_twist_cutW (i j : ℕ) (χ : ℝ → ℝ) (L : ℤ → X) (hL : FiniteJumps L) {w : ℤ → ℝ}
    (hw : OpenCuts w) :
    (-1 : ℤ) ^ (j * i) • concat i (twist j (cut χ i (S.coeffW i))) (cut χ j (S.coeffW j)) L w =
      (-1 : ℤ) ^ j • concat i (cut χ i (S.coeffW i)) (cut χ j (S.coeffW j)) L w := by
  simp only [concat]
  rw [twist_cutW S i j χ _ (jumps_trunc hL i) hw, smul_mul_assoc, smul_smul, ← pow_add,
    show j * i + j * (i + 1) = j + 2 * (j * i) by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

omit [Countable X] in
theorem T_zsmul (m : ℕ) (B : ℝ) (r : ℤ) (a : Setting.Form X ℝ) (f : Setting.Form X D) :
    S.T m B (r • a) f = r • S.T m B a f := by
  funext b v
  ext I
  have he (g : Fin (m + 1) → Gh) : S.integrand m (r • a) f b g = fun w => r • S.integrand m a f b g w := by
    funext w
    simp only [Setting.integrand, Pi.smul_apply, smul_comm (S.transport _ _ _), map_zsmul, smul_mul_assoc]
  change (∫ᵛ g, simplex (v 0 + B) m (S.integrand m (r • a) f b g) v I ∂[rowMul; S.W.P (m+1)]) =
    r • (∫ᵛ g, simplex (v 0 + B) m (S.integrand m a f b g) v I ∂[rowMul; S.W.P (m+1)])
  have hsimplex (g : Fin (m + 1) → Gh) : simplex (v 0 + B) m (S.integrand m (r • a) f b g) v I =
      r • simplex (v 0 + B) m (S.integrand m a f b g) v I := by
    rw [he]
    change (-1 : ℤ) ^ (m * I.card) • simplexRaw (v 0+B) m (fun w => r • S.integrand m a f b g w) v I = _
    rw [simplexRaw_zsmul, Gr.smul_apply, smul_comm ((-1 : ℤ) ^ (m * I.card))]
    rfl
  simp_rw [hsimplex]
  simp_rw [← Int.cast_smul_eq_zsmul ℝ r, VectorMeasure.integral_fun_smul]

omit [Countable X] in
theorem T_congr_open (m : ℕ) {B : ℝ} (hB : 0 < B) {a a' : Setting.Form X ℝ} {f : Setting.Form X D}
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hnext : v 0 + B ≤ v ((m + 1 : ℕ) : ℤ))
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) (he : ∀ L w, FiniteJumps L → OpenCuts w → a L w = a' L w) :
    S.T m B a f b v I = S.T m B a' f b v I := by
  change (∫ᵛ g, simplex (v 0 + B) m (S.integrand m a f b g) v I ∂[rowMul; S.W.P (m+1)]) =
    (∫ᵛ g, simplex (v 0 + B) m (S.integrand m a' f b g) v I ∂[rowMul; S.W.P (m+1)])
  apply VectorMeasure.integral_congr_ae
  refine ae_of_all _ fun g => ?_
  change (-1 : ℤ) ^ (m * I.card) • simplexRaw (v 0 + B) m _ v I = (-1 : ℤ) ^ (m * I.card) • simplexRaw (v 0 + B) m _ v I
  congr 1
  refine simplexRaw_congr_strict (show v 0 < v 0 + B by linarith) hI m _ _ fun w K hch hs hw _ => ?_
  simp only [Setting.integrand, he _ w (jumps_ext S hb g) (openCuts_strict_chain hv hch hs hw hnext)]

omit [Countable X] in
theorem T_fixed_cut {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) (x : Word) (f : Setting.Form X D)
    (b : ℤ → X) (v : ℤ → ℝ) {U B : ℝ} (hU : v 0 + 3 ≤ U) (hB : 3 ≤ B) :
    S.T m B (cut χ m (S.ev x)) f b v = S.W.vint (fun g => simplex U m (S.integrand m (cut χ m (S.ev x)) f b g) v) := by
  ext I
  change (∫ᵛ g, simplex (v 0 + B) m _ v I ∂[rowMul; S.W.P (m+1)]) =
    (∫ᵛ g, simplex U m _ v I ∂[rowMul; S.W.P (m+1)])
  apply VectorMeasure.integral_congr_ae
  refine ae_of_all _ fun g => congrArg (fun a : Gr D => a I) ?_
  refine simplex_congr_top (β := v 0 + 3) (B := v 0 + B) (B' := U) (F := S.integrand m (cut χ m (S.ev x)) f b g)
    (by linarith) (by linarith) hU m ?_
  intro w hw hW
  have hz : chiT χ m w = 0 := by
    rw [chiT, Chain.zero_eq hw]
    exact hχ.zero _ (by linarith)
  simp only [Setting.integrand, cut, hz, zero_smul, smul_zero, _root_.map_zero, zero_mul]

omit [CompleteSpace D] in
theorem simplex_finset_sum {ι : Type*} (s : Finset ι) (F : ι → (ℤ → ℝ) → Gr D)
    (hF : ∀ i ∈ s, GCD 0 (F i)) (U : ℝ) (m : ℕ) (v : ℤ → ℝ) :
    simplex U m (fun w => ∑ i ∈ s, F i w) v = ∑ i ∈ s, simplex U m (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have he : simplexRaw U m (fun _ => (0 : Gr D)) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        change simplexRaw U m (step U m fun _ => (0 : Gr D)) = 0
        rw [show step U m (fun _ => (0 : Gr D)) = fun _ => 0 from by
          funext w; ext J; simp [step]]
        exact ih
    ext I
    simp [simplex, he]
  | @insert i s hi ih =>
    have hi' : GCD 0 (F i) := hF i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, GCD 0 (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    ext I
    change (-1 : ℤ) ^ (m * I.card) • simplexRaw U m (fun w => F i w + ∑ j ∈ s, F j w) v I = _
    rw [simplexRaw_add' U m hi' (GCD.sum hs), Gr.add_apply, smul_add]
    have hh := congrArg (fun a : Gr D => a I) (ih hs)
    rw [Gr.add_apply, ← hh]
    rfl

theorem T_finset_sum (hS : Good S) {ι : Type*} (s : Finset ι) (a : ι → Setting.Form X ℝ)
    (m : ℕ) (B : ℝ) {f : Setting.Form X D} (hf : Inp f)
    (ha : ∀ i ∈ s, ∀ L, FiniteJumps L → GCD 0 (a i L)) {b : ℤ → X} (hb : FiniteJumps b)
    (v : ℤ → ℝ) (I : Finset ℤ)
    (hBd : ∀ i ∈ s, ∃ M, ∀ g : Fin (m + 1) → Gh, ‖simplex (v 0 + B) m (S.integrand m (a i) f b g) v I‖ ≤ M) :
    S.T m B (∑ i ∈ s, a i) f b v I = ∑ i ∈ s, S.T m B (a i) f b v I := by
  classical
  let F := fun i (y : (ℤ → X) × (ℤ → X)) => simplex (v 0 + B) m (igr S m (a i) f y) v I
  have he (g : Fin (m + 1) → Gh) : S.integrand m (∑ i ∈ s, a i) f b g = fun w => ∑ i ∈ s, S.integrand m (a i) f b g w := by
    funext w
    simp only [Setting.integrand, Finset.sum_apply, Finset.smul_sum, map_sum, Finset.sum_mul]
  have hh (g : Fin (m + 1) → Gh) : simplex (v 0 + B) m (S.integrand m (∑ i ∈ s, a i) f b g) v I = ∑ i ∈ s, F i (lab S b g) := by
    rw [he]
    have hF : ∀ i ∈ s, GCD 0 (S.integrand m (a i) f b g) := fun i hi =>
      gcd_igr S m (y := lab S b g) (jumps_ext S hb g) (ha i hi _ (jumps_ext S hb g)) (hf.cont _ (jumps_col S hb g))
    have h := simplex_finset_sum s _ hF (v 0 + B) m v
    rw [h, Gr.sum_apply]
    rfl
  have hs : ∀ i ∈ s, HasSum (fun y : range (lab S b (n := m)) => S.W.P (m+1) (lab S b (n := m) ⁻¹' {y.val}) * F i y.val)
      (S.T m B (a i) f b v I) := by
    intro i hi
    obtain ⟨M,hM⟩ := hBd i hi
    exact hasSum_vint_lab S hS hb m (F i) hM
  have hR := hasSum_sum hs
  have hBB : ∀ g : Fin (m+1) → Gh, ‖∑ i ∈ s, F i (lab S b g)‖ ≤ ∑ i ∈ s, if hi : i ∈ s then (hBd i hi).choose else 0 := by
    intro g
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [dite_eq_left hi]
    exact (hBd i hi).choose_spec g
  have hL := hasSum_vint_lab S hS hb m (fun y => ∑ i ∈ s, F i y) hBB
  simp only [Finset.mul_sum] at hL
  have he' : S.T m B (∑ i ∈ s, a i) f b v I = ∫ᵛ g, (∑ i ∈ s, F i (lab S b g)) ∂[rowMul; S.W.P (m+1)] := by
    change (∫ᵛ g, simplex (v 0 + B) m (S.integrand m (∑ i ∈ s, a i) f b g) v I ∂[rowMul; S.W.P (m+1)]) = _
    exact VectorMeasure.integral_congr_ae (ae_of_all _ hh)
  rw [he']
  exact hL.unique hR

omit [Countable X] in
theorem T_zero_curvature (hC : S.C.RespectsCosetLabels S.o) {f : Setting.Form X D} {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : OpenCuts v) (B : ℝ) (I : Finset ℤ) :
    S.T 0 B (S.ev (Word.gen .o) - 1) f b v I =
    S.P (fun L w => (mapHom (algebraMap ℝ D) (S.C.omega (S.lift L) 0 w) - 1) * f L w) b v I := by
  rw [P_apply]
  simp only [Setting.T, Increments.vint, simplex, simplexRaw, zero_mul, pow_zero, one_smul]
  change (∫ᵛ g, S.integrand 0 (S.ev (Word.gen .o) - 1) f b g v I ∂[rowMul; S.W.P 1]) = _
  apply VectorMeasure.integral_congr_ae
  refine ae_of_all _ fun g => ?_
  have hform := form_col_shift S hC hb (m := 0) g
  rw [show (Reidx.shift (0 : ℕ)) = Reidx.shift 0 from rfl] at hform
  have hform' : S.C.form (S.lift (S.col b g)) 0 = S.C.form (S.lift (S.ext b g)) 0 := by
    funext w
    exact (pull_shift_zero _ w).symm.trans (congrFun hform w)
  have hω : S.C.omega (S.lift (S.col b g)) 0 = S.C.omega (S.lift (S.ext b g)) 0 := by
    unfold Conn.omega
    rw [hform']
  simp only [Setting.integrand, Setting.transport, Conn.z, Conn.logZ, Nat.cast_zero, intervalIntegral.integral_same,
    Real.exp_zero, one_smul, Pi.sub_apply, Pi.one_apply, _root_.map_sub, map_one, pull_shift_zero, S.ev_gen_o, hω]
  rw [hv.omega S.C (tame_lift S (jumps_ext S hb g)) (tame_lift S (jumps_trunc (jumps_ext S hb g) 0))
    (fun i hi => by simp only [Setting.lift, comp_apply, trunc, Nat.cast_zero, min_eq_left hi]) (m := 0) le_rfl le_rfl]

theorem stronglyMeasurable_lab (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    (Φ : (ℤ → X) × (ℤ → X) → D) : StronglyMeasurable (fun g : Fin (m + 1) → Gh => Φ (lab S b g)) := by
  let L := range (lab S b (n := m))
  have : Countable L := (countable_range_lab S hb m).to_subtype
  let : MeasurableSpace L := ⊤
  have : MeasurableSingletonClass L := ⟨fun _ => by trivial⟩
  let : MeasurableSpace D := borel D
  have : BorelSpace D := ⟨rfl⟩
  let Λ : (Fin (m+1) → Gh) → L := fun g => ⟨lab S b g, mem_range_self g⟩
  have hΛ : Measurable Λ := measurable_to_countable' fun z => by
    have he : Λ ⁻¹' {z} = lab S b (n := m) ⁻¹' {z.val} := by
      ext g; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [he]
    exact meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z.val
  have hΦ : Measurable (fun z : L => Φ z.val) := measurable_of_countable _
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨hΦ.comp hΛ, ?_⟩
  exact ((countable_range_lab S hb m).image Φ).isSeparable.mono (by rintro _ ⟨g,rfl⟩; exact ⟨_,mem_range_self g,rfl⟩)

theorem hasSum_vint_simplex (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U)
    {ι : Type*} [Countable ι] (F : ι → (ℤ → X) × (ℤ → X) → (ℤ → ℝ) → Gr D)
    (Fs : (ℤ → X) × (ℤ → X) → (ℤ → ℝ) → Gr D) (u : Finset ℤ → ι → ℝ)
    (hu : ∀ K, Summable (u K)) (hu₀ : ∀ K i, 0 ≤ u K i)
    (hF : ∀ i (g : Fin (m+1) → Gh), GCD 0 (F i (lab S b g)))
    (hBd : ∀ i (g : Fin (m+1) → Gh) w K, Chain m v w → w m ≤ U → ‖F i (lab S b g) w K‖ ≤ u K i)
    (hSum : ∀ (g : Fin (m+1) → Gh) w K, Chain m v w → w m ≤ U → HasSum (fun i => F i (lab S b g) w K) (Fs (lab S b g) w K))
    (I : Finset ℤ) : HasSum (fun i => S.W.vint (fun g : Fin (m+1) → Gh => simplex U m (F i (lab S b g)) v) I)
      (S.W.vint (fun g : Fin (m+1) → Gh => simplex U m (Fs (lab S b g)) v) I) := by
  let C := (U - v 0) ^ m / m.factorial
  have hBu (i : ι) (g : Fin (m+1) → Gh) : ‖simplex U m (F i (lab S b g)) v I‖ ≤ u (iterIns m I) i * C := by
    have h := simplex_norm_le' hv le_rfl m (F i (lab S b g)) (fun K => u K i) (fun K => hu₀ K i) (hBd i g) I
    simpa only [C, mul_div_assoc] using h
  have hs (g : Fin (m+1) → Gh) : HasSum (fun i => simplex U m (F i (lab S b g)) v I) (simplex U m (Fs (lab S b g)) v I) :=
    (Concat.hasSum_simplexRaw (ι := ι) hv m (fun i => F i (lab S b g)) (Fs (lab S b g)) u hu hu₀ (fun i => hF i g) (fun i => hBd i g)
      (hSum g) I).const_smul ((-1 : ℤ) ^ (m * I.card))
  exact VectorMeasure.hasSum_integral_of_dominated_convergence (μ := S.W.P (m+1)) (B := rowMul)
    (fun i _ => u (iterIns m I) i * C)
    (fun i => (stronglyMeasurable_lab S hS hb m (fun z => simplex U m (F i z) v I)).aestronglyMeasurable)
    (fun i => ae_of_all _ (hBu i)) (ae_of_all _ fun _ => (hu _).mul_right C) (integrable_const _) (ae_of_all _ hs)

theorem T_hasSum_input (hS : Good S) {ι : Type*} [Countable ι] (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (a : Setting.Form X ℝ) (hA : ∀ L, FiniteJumps L → GCD 0 (a L))
    (F : ι → Setting.Form X D) (Fs : Setting.Form X D)
    (hF : ∀ i L, FiniteJumps L → GCD 0 (F i L)) {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ)
    (u : Finset ℤ → ι → ℝ) (hu : ∀ K, Summable (u K)) (hu₀ : ∀ K i, 0 ≤ u K i)
    (hBd : ∀ i (g : Fin (m+1) → Gh) w K, Chain m v w → w m ≤ v 0 + B → ‖S.integrand m a (F i) b g w K‖ ≤ u K i)
    (hSum : ∀ (g : Fin (m+1) → Gh) w K, Chain m v w → w m ≤ v 0 + B →
      HasSum (fun i => F i (S.col b g) (w ∘ Reidx.shift m) K) (Fs (S.col b g) (w ∘ Reidx.shift m) K))
    (I : Finset ℤ) : HasSum (fun i => S.T m B a (F i) b v I) (S.T m B a Fs b v I) := by
  refine hasSum_vint_simplex S hS hb m (show v 0 ≤ v 0+B by linarith) (fun i => igr S m a (F i))
    (igr S m a Fs) u hu hu₀ (fun i g => gcd_igr S m (y := lab S b g) (jumps_ext S hb g) (hA _ (jumps_ext S hb g)) (hF i _ (jumps_col S hb g)))
    hBd ?_ I
  intro g w K hw hwU
  simp only [igr, Gr.mul_apply, pull, push_shift_apply, lab]
  exact hasSum_sum fun J _ => ((hSum g w _ hw hwU).mul_left _).const_smul _

theorem hasSum_pair_antidiagonal {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : ℕ × ℕ → V) (hf : Summable f) {g : ℕ → V} {a : V}
    (hg : ∀ i, HasSum (fun j => f (i,j)) (g i)) (ha : HasSum g a) (h0l : ∀ j, f (0,j) = 0) (h0r : ∀ i, f (i,0) = 0) :
    HasSum (fun m => ∑ i ∈ Finset.Ioo 0 m, f (i,m-i)) a := by
  have hf' := hf.hasSum.prod_fiberwise hg
  have haa := hf'.unique ha
  have h : HasSum f a := haa ▸ hf.hasSum
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have h' := e.hasSum_iff.mpr h
  have hs := h'.sigma (fun n => hasSum_fintype (fun i : Finset.HasAntidiagonal.antidiagonal n => f i.val))
  have he : ∀ m, (∑ i : Finset.HasAntidiagonal.antidiagonal m, f i.val) = ∑ i ∈ Finset.Ioo 0 m, f (i,m-i) := by
    intro m
    rw [Finset.sum_coe_sort (s := Finset.HasAntidiagonal.antidiagonal m) (f := fun i => f i),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i,j)) m]
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hi; omega)) ?_
    intro i hi hni
    simp only [Finset.mem_Ioo, not_and_or, not_lt] at hni
    rcases hni with h | h
    · rw [show i = 0 by omega, h0l]
    · rw [show m-i = 0 by omega, h0r]
  simpa only [he] using hs

theorem T_cutW_T (hS : Good S) {χ : ℝ → ℝ} (hχ : Cutoff χ) (i j : ℕ)
    (hBi : ∀ K, ∃ M, ∀ L w, FiniteJumps L → MonoTo i w → ‖cut χ i (S.coeffW i) L w K‖ ≤ M)
    (hBj : ∀ K, ∃ M, ∀ L w, FiniteJumps L → MonoTo j w → ‖cut χ j (S.coeffW j) L w K‖ ≤ M)
    {f : Setting.Form X D} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v)
    (hnext : v 0 + 9 ≤ v ((i + j + 1 : ℕ) : ℤ)) {I : Finset ℤ} (hI : ∀ k ∈ I, k ≤ 0) :
    S.T i 9 (cut χ i (S.coeffW i)) (S.T j 9 (cut χ j (S.coeffW j)) f) b v I =
    (-1 : ℤ) ^ j • S.T (i + j) 9 (concat i (cut χ i (S.coeffW i)) (cut χ j (S.coeffW j))) f b v I := by
  have hi : Coef i 3 (cut χ i (S.coeffW i)) := cut_ev_coef S hχ (Setting.w_homog i) hBi
  have hj : Coef j 3 (cut χ j (S.coeffW j)) := cut_ev_coef S hχ (Setting.w_homog j) hBj
  have hp : Past i (cut χ i (S.coeffW i)) := cut_ev_past S χ (Setting.w_homog i)
  have hInv : InvCoef (G := G) (cut χ j (S.coeffW j)) := cut_ev_inv S hS.coset χ (Setting.w_homog j)
  rw [T_T S hS (B := 9) (B' := 9) (B'' := 9) (show (0 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 3 by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hi hp hj hInv hf hb (adm_of_openCuts hv) hI]
  let U := v 0 + 9
  have he (g : Fin ((i + j) + 1) → Gh) :
      (-1 : ℤ) ^ (j * i) • simplex U (i + j) (S.integrand (i + j) (concat i (twist j (cut χ i (S.coeffW i)))
        (cut χ j (S.coeffW j))) f b g) v I =
      (-1 : ℤ) ^ j • simplex U (i + j) (S.integrand (i + j) (concat i (cut χ i (S.coeffW i))
        (cut χ j (S.coeffW j))) f b g) v I := by
    let F := S.integrand (i + j) (concat i (twist j (cut χ i (S.coeffW i))) (cut χ j (S.coeffW j))) f b g
    let H := S.integrand (i + j) (concat i (cut χ i (S.coeffW i)) (cut χ j (S.coeffW j))) f b g
    have hraw : simplexRaw U (i + j) (fun w => (-1 : ℤ) ^ (j * i) • F w) v I =
        simplexRaw U (i + j) (fun w => (-1 : ℤ) ^ j • H w) v I := by
      refine simplexRaw_congr_strict (show v 0 < U by dsimp [U]; linarith) hI _ _ _ fun w K hw hs hU _ => ?_
      have hw' := openCuts_strict_chain hv hw hs hU hnext
      have hcoef := concat_twist_cutW S i j χ (S.ext b g) (jumps_ext S hb g) hw'
      have h' : (-1 : ℤ) ^ (j * i) • F w = (-1 : ℤ) ^ j • H w := by
        simp only [F,H,Setting.integrand, ← smul_mul_assoc, ← map_zsmul, smul_comm ((-1 : ℤ) ^ (j * i)),
          smul_comm ((-1 : ℤ) ^ j), hcoef]
      exact congrArg (fun a : Gr D => a K) h'
    rw [simplexRaw_zsmul, simplexRaw_zsmul, Gr.smul_apply, Gr.smul_apply] at hraw
    change (-1 : ℤ) ^ (j * i) • ((-1 : ℤ) ^ ((i + j) * I.card) • simplexRaw U (i+j) F v I) =
      (-1 : ℤ) ^ j • ((-1 : ℤ) ^ ((i + j) * I.card) • simplexRaw U (i+j) H v I)
    rw [smul_comm ((-1 : ℤ) ^ (j * i)), smul_comm ((-1 : ℤ) ^ j), hraw]
  simp only [Setting.T, Increments.vint]
  change (-1 : ℤ) ^ (j * i) • (∫ᵛ g, simplex U (i+j) (S.integrand (i+j) _ f b g) v I ∂[rowMul; S.W.P (i+j+1)]) =
    (-1 : ℤ) ^ j • (∫ᵛ g, simplex U (i+j) (S.integrand (i+j) _ f b g) v I ∂[rowMul; S.W.P (i+j+1)])
  simp_rw [← Int.cast_smul_eq_zsmul ℝ, ← VectorMeasure.integral_fun_smul, Int.cast_smul_eq_zsmul]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ he)

omit [Countable X] in
theorem cut_identity {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) (L : ℤ → X) (hL : FiniteJumps L)
    {w : ℤ → ℝ} (hw : OpenCuts w) :
    (if m = 0 then S.ev (Word.gen .o) L w - 1 else 0) +
      (S.interior m (cut χ m (S.coeffW m)) L w + cut χ m (S.ev (Word.d₁ (Ser.w (m + 1)))) L w) +
      ∑ i ∈ Finset.Ioo 0 m, (-1 : ℤ) ^ (m - i) •
        concat i (cut χ i (S.coeffW i)) (cut χ (m - i) (S.coeffW (m - i))) L w = S.coeffC χ m L w := by
  have h := congrFun (congrFun (S.ev_identity m) L) w
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
  have hzero : S.coeffW 0 = 0 := by rw [Setting.coeffW, show Ser.w 0 = 0 from rfl, S.ev_zero]
  have hsum : (∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, (-1 : ℤ) ^ i.2 • concat i.1 (S.coeffW i.1) (S.coeffW i.2) L w) =
      ∑ i ∈ Finset.Ioo 0 m, (-1 : ℤ) ^ (m - i) • concat i (S.coeffW i) (S.coeffW (m - i)) L w := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (-1 : ℤ) ^ j • concat i (S.coeffW i) (S.coeffW j) L w) m]
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hi; omega)) fun i hi hni => ?_
    simp only [Finset.mem_Ioo, not_and_or, not_lt] at hni
    rcases hni with h0 | hm
    · rw [show i = 0 by omega, hzero, concat_zero_left, Pi.zero_apply, Pi.zero_apply, smul_zero]
    · rw [show m - i = 0 by omega, hzero, concat_zero_right, Pi.zero_apply, Pi.zero_apply, smul_zero]
  have hbase : (if m = 0 then S.ev (Word.gen .o) - (fun _ _ => 1) else (0 : Setting.Form X ℝ)) L w =
      if m = 0 then S.ev (Word.gen .o) L w - 1 else 0 := by split_ifs <;> rfl
  rw [hbase, hsum] at h
  have hcut : chiT χ m w • (if m = 0 then S.ev (Word.gen .o) L w - 1 else 0) =
      if m = 0 then S.ev (Word.gen .o) L w - 1 else 0 := by
    split_ifs with hm
    · subst m
      rw [chiT, Nat.cast_zero, sub_self, hχ.one 0 (by norm_num), one_smul]
    · exact smul_zero _
  have hc := congrArg (fun a : Gr ℝ => chiT χ m w • a) h
  simp only [smul_add, hcut, Finset.smul_sum, smul_comm (chiT χ m w), smul_zero] at hc
  rw [show S.interior m (cut χ m (S.coeffW m)) L w = _ from interior_cut S hχ m _ (Setting.w_homog m) L hL hw]
  simp only [cut, Setting.coeffC]
  simp_rw [concat_cut]
  have hd : ∀ i ∈ Finset.Ioo 0 m, (i + (m - i) : ℕ) = m := fun i hi => Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le
  rw [Finset.sum_congr rfl (fun i hi => by rw [hd i hi])]
  have hdiff := Finset.sum_sub_distrib (s := Finset.Ioo 0 m)
    (f := fun i => (-1 : ℤ) ^ (m-i) • ((χ (w i - w 0) * χ (w m - w i)) • concat i (S.coeffW i) (S.coeffW (m-i)) L w))
    (g := fun i => (-1 : ℤ) ^ (m-i) • (chiT χ m w • concat i (S.coeffW i) (S.coeffW (m-i)) L w))
  simp_rw [sub_smul, smul_sub]
  rw [hdiff]
  have hc' : (if m = 0 then S.ev (Word.gen .o) L w - 1 else 0) +
      (chiT χ m w • S.ev (Word.d₀ (Ser.w m)) L w + chiT χ m w • S.ev (Word.d₁ (Ser.w (m + 1))) L w) =
      -(∑ x ∈ Finset.Ioo 0 m, (-1 : ℤ) ^ (m - x) • chiT χ m w • concat x (S.coeffW x) (S.coeffW (m - x)) L w) := by
    apply eq_neg_of_add_eq_zero_left
    exact hc
  change _ + (_ + _) + _ = _
  rw [show S.ev (Ser.w m) L w = S.coeffW m L w from rfl]
  rw [show (if m = 0 then S.ev (Word.gen .o) L w - 1 else 0) +
      (chiT χ m w • S.ev (Word.d₀ (Ser.w m)) L w + (-1 : ℤ)^m • (dchiT χ m w * S.coeffW m L w) +
        chiT χ m w • S.ev (Word.d₁ (Ser.w (m+1))) L w) =
      ((if m = 0 then S.ev (Word.gen .o) L w - 1 else 0) +
        (chiT χ m w • S.ev (Word.d₀ (Ser.w m)) L w + chiT χ m w • S.ev (Word.d₁ (Ser.w (m + 1))) L w)) +
      (-1 : ℤ)^m • (dchiT χ m w * S.coeffW m L w) by abel, hc']
  abel

def cutIdentityCoeff (χ : ℝ → ℝ) (m : ℕ) : Fin 3 ⊕ ℕ → Setting.Form X ℝ := fun
  | Sum.inl j => ![if m = 0 then S.ev (Word.gen .o) - 1 else 0,
      S.interior m (cut χ m (S.coeffW m)), cut χ m (S.ev (Word.d₁ (Ser.w (m + 1))))] j
  | Sum.inr i => (-1 : ℤ) ^ (m-i) • concat i (cut χ i (S.coeffW i)) (cut χ (m-i) (S.coeffW (m-i)))

omit [Countable X] in
private theorem sum_cutIdentityCoeff (χ : ℝ → ℝ) (m : ℕ) :
    ∑ j ∈ (Finset.univ : Finset (Fin 3)).disjSum (Finset.Ioo 0 m), cutIdentityCoeff S χ m j =
      ((if m = 0 then S.ev (Word.gen .o) - 1 else 0) + S.interior m (cut χ m (S.coeffW m)) +
      cut χ m (S.ev (Word.d₁ (Ser.w (m + 1))))) +
      ∑ i ∈ Finset.Ioo 0 m, (-1 : ℤ) ^ (m-i) • concat i (cut χ i (S.coeffW i)) (cut χ (m-i) (S.coeffW (m-i))) := by
  rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map, Fin.sum_univ_three]
  rfl

omit [Countable X] in
theorem gcd_cutIdentityCoeff {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) (j : Fin 3 ⊕ ℕ) {L : ℤ → X} (hL : FiniteJumps L) :
    GCD 0 (cutIdentityCoeff S χ m j L) := by
  cases j with
  | inl j =>
    fin_cases j
    · change GCD 0 ((if m = 0 then S.ev (Word.gen .o) - 1 else 0) L)
      split_ifs with hm
      · exact ((S.gcd_ev (Word.gen .o) L (tame_lift S hL)).of_le (by simp)).sub (GCD.const _)
      · exact GCD.const _
    · let a := cut χ m (S.coeffW m)
      have hA : GCD 1 (a L) := gcd1_cut_ev S hχ m _ hL
      exact ((hA.d (by norm_num)).sub (((gcd_y S.C (tame_lift S hL) 0 m).of_le (by simp)).mul (hA.of_le (by norm_num)))).zsmul _
    · exact (gcd1_cut_ev S hχ m _ hL).of_le (by norm_num)
  | inr i =>
    change GCD 0 (fun w => (-1 : ℤ) ^ (m - i) •
      (cut χ i (S.coeffW i) (trunc i L) w * pull (Reidx.shift i) (cut χ (m-i) (S.coeffW (m-i)) (drop i L)) w))
    exact (((gcd1_cut_ev S hχ i _ (jumps_trunc hL i)).of_le (by norm_num)).mul
      (((gcd1_cut_ev S hχ (m-i) _ (jumps_drop hL i)).of_le (by norm_num)).pull _)).zsmul _

omit [Countable X] in
theorem gcd_faceL (k : ℕ) (u : List Letter) {L : ℤ → X} (hL : FiniteJumps L) : GCD ∞ (S.faceL k u L) := by
  induction u generalizing k L with
  | nil => exact GCD.const _
  | cons l u ih =>
    have hletter : GCD ∞ (S.letterForm l (trunc (letterLen l) L)) := S.gcd_letter l _ (tame_lift S (jumps_trunc hL _))
    have hconcat (k' : ℕ) : GCD ∞ (concat (letterLen l) (S.letterForm l) (S.faceL k' u) L) :=
      hletter.mul ((ih k' (jumps_drop hL _)).pull _)
    cases l with
    | h =>
      rw [Setting.faceL]
      split_ifs with hk
      · exact (S.gcd_evList u L (tame_lift S hL)).zsmul _
      · exact (hconcat _).zsmul _
    | y =>
      rw [Setting.faceL]
      split_ifs with hk
      · exact GCD.const _
      · exact (hconcat _).zsmul _
    | o => exact (hconcat _).zsmul _

omit [Countable X] in
theorem gcd_faceE (k : ℕ) (x : Word) {L : ℤ → X} (hL : FiniteJumps L) : GCD ∞ (S.faceE k x L) := by
  unfold Setting.faceE
  exact GCD.sum fun i _ => (gcd_faceL S k _ hL).zsmul _

theorem T_faceSum (hS : Good S) {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) {x : Word} (hx : x ∈ Homog (m + 1))
    {f : Setting.Form X D} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ) (I : Finset ℤ)
    (hFace : ∀ k : Fin (m + 1), ∃ M, ∀ g : Fin (m + 1) → Gh, ‖simplex (v 0 + 9) m
      (S.integrand m (cut χ m (S.faceE (k + 1) x)) f b g) v I‖ ≤ M) :
    (-1 : ℤ) ^ (m + 1) • ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) •
      S.T m 9 (cut χ m (S.faceE (k+1) x)) f b v I = S.T m 9 (cut χ m (S.ev (Word.d₁ x))) f b v I := by
  let a : Fin (m+1) → Setting.Form X ℝ := fun k => (-1 : ℤ) ^ (k : ℕ) • cut χ m (S.faceE (k+1) x)
  have hsum : (∑ k, a k) = (-1 : ℤ) ^ (m+1) • cut χ m (S.ev (Word.d₁ x)) := by
    have he := S.faceSum_ev hx
    rw [← Fin.sum_univ_eq_sum_range] at he
    have h' : (∑ k : Fin (m+1), (-1 : ℤ) ^ (k : ℕ) • S.faceE (k+1) x) = (-1 : ℤ) ^ (m+1) • S.ev (Word.d₁ x) := by
      have hneg : (-1 : ℤ) • (∑ k : Fin (m+1), (-1 : ℤ) ^ (k : ℕ) • S.faceE (k+1) x) = -((-1 : ℤ) ^ (m+1) • S.ev (Word.d₁ x)) := by
        rw [Finset.smul_sum]
        simp only [smul_smul, ← pow_succ', ← neg_smul] at he ⊢
        exact he
      simpa only [neg_one_zsmul, neg_inj] using hneg
    funext L w
    have he' := congrFun (congrFun h' L) w
    simp only [Finset.sum_apply, Pi.smul_apply] at he'
    simp only [a, Finset.sum_apply, Pi.smul_apply, cut, smul_comm ((-1 : ℤ) ^ _), ← Finset.smul_sum, he']
  have hA : ∀ k ∈ (Finset.univ : Finset (Fin (m+1))), ∀ L, FiniteJumps L → GCD 0 (a k L) := by
    intro k _ L hL
    have hc : CD 0 (chiT χ m) := CD.comp (g := χ) (f := fun w => w (m : ℤ) - w 0) (hχ.smooth.of_le (by simp))
      ((CD.coord _).sub (CD.coord _))
    exact (GCD.smul hc ((gcd_faceE S (k+1) x hL).of_le (by simp))).zsmul _
  have hB : ∀ k ∈ (Finset.univ : Finset (Fin (m+1))), ∃ M, ∀ g : Fin (m+1) → Gh,
      ‖simplex (v 0+9) m (S.integrand m (a k) f b g) v I‖ ≤ M := by
    intro k _
    obtain ⟨M,hM⟩ := hFace k
    refine ⟨M,fun g => ?_⟩
    have he : S.integrand m (a k) f b g = fun w => (-1 : ℤ) ^ (k : ℕ) • S.integrand m (cut χ m (S.faceE (k+1) x)) f b g w := by
      funext w
      simp only [a, Setting.integrand, Pi.smul_apply, smul_comm (S.transport _ _ _), map_zsmul, smul_mul_assoc]
    change ‖(-1 : ℤ) ^ (m * I.card) • simplexRaw (v 0 + 9) m (S.integrand m (a k) f b g) v I‖ ≤ M
    rw [he, simplexRaw_zsmul, Gr.smul_apply, smul_comm ((-1 : ℤ) ^ (m*I.card)), norm_zsmul_neg_one_pow]
    exact hM g
  have h := T_finset_sum S hS Finset.univ a m 9 hf hA hb v I hB
  rw [hsum, T_zsmul S] at h
  simp only [a, T_zsmul S, Pi.smul_apply, Gr.smul_apply] at h
  rw [← h, smul_smul, ← pow_add, Even.neg_one_pow ⟨m+1,rfl⟩, one_smul]

theorem T_cut_identity (hS : Good S) {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) {f : Setting.Form X D} (hf : Inp f)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hnext : v 0 + 9 ≤ v ((m+1 : ℕ) : ℤ))
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hBd : ∀ j ∈ (Finset.univ : Finset (Fin 3)).disjSum (Finset.Ioo 0 m), ∃ M, ∀ g : Fin (m+1) → Gh,
      ‖simplex (v 0 + 9) m (S.integrand m (cutIdentityCoeff S χ m j) f b g) v I‖ ≤ M) :
    S.T m 9 (S.coeffC χ m) f b v I =
      (S.T m 9 (if m = 0 then S.ev (Word.gen .o) - 1 else 0) f b v I +
      S.T m 9 (S.interior m (cut χ m (S.coeffW m))) f b v I +
      S.T m 9 (cut χ m (S.ev (Word.d₁ (Ser.w (m + 1))))) f b v I) +
      ∑ i ∈ Finset.Ioo 0 m, (-1 : ℤ) ^ (m-i) • S.T m 9 (concat i (cut χ i (S.coeffW i)) (cut χ (m-i) (S.coeffW (m-i)))) f b v I := by
  let s := (Finset.univ : Finset (Fin 3)).disjSum (Finset.Ioo 0 m)
  have he : ∀ L w, FiniteJumps L → OpenCuts w → S.coeffC χ m L w = (∑ j ∈ s, cutIdentityCoeff S χ m j) L w := by
    intro L w hL hw
    dsimp only [s]
    rw [sum_cutIdentityCoeff]
    have hb : (if m = 0 then S.ev (Word.gen .o) - 1 else 0) L w = if m = 0 then S.ev (Word.gen .o) L w - 1 else 0 := by split_ifs <;> rfl
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hb]
    rw [← cut_identity S hχ m L hL hw]
    abel
  rw [T_congr_open S m (by norm_num) hb hv hnext hI he, T_finset_sum S hS s _ m 9 hf (fun j _ L hL => gcd_cutIdentityCoeff S hχ m j hL) hb v I hBd]
  dsimp only [s]
  rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map, Fin.sum_univ_three]
  change (S.T m 9 (if m = 0 then S.ev (Word.gen .o) - 1 else 0) f b v I +
      S.T m 9 (S.interior m (cut χ m (S.coeffW m))) f b v I +
      S.T m 9 (cut χ m (S.ev (Word.d₁ (Ser.w (m + 1))))) f b v I) +
      ∑ i ∈ Finset.Ioo 0 m, S.T m 9 ((-1 : ℤ) ^ (m-i) • concat i (cut χ i (S.coeffW i)) (cut χ (m-i) (S.coeffW (m-i)))) f b v I = _
  simp only [T_zsmul S, Pi.smul_apply, Gr.smul_apply]

theorem cov_cutW_succ (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    {f : Setting.Form X D} (hf : Setting.InputForm 1 f) {χ : ℝ → ℝ} (hχ : Cutoff χ)
    {v : ℤ → ℝ} (hv : OpenCuts v) {U : ℝ} (hU : v 0 + 3 ≤ U)
    (hnext : U ≤ v ((m + 1 : ℕ) : ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hBd : ∀ K i, ∃ ε > 0, ∃ M, ∀ (g : Fin (m + 2) → Gh) t, t ∈ Metric.ball (v i) ε →
      ‖simplex U (m + 1) (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1))) f b g) (update v i t) K‖ ≤ M ∧
      ‖pd i (fun w => simplex U (m + 1) (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1))) f b g) w K) (update v i t)‖ ≤ M)
    (hE : ∃ M, ∀ g : Fin (m + 2) → Gh, ‖simplex U (m + 1) (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1)))
      (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g) v I‖ ≤ M)
    (hG : ∃ M, ∀ g : Fin (m + 2) → Gh, ‖simplex U (m + 1) (S.integrand (m + 1)
      (S.interior (m + 1) (cut χ (m + 1) (S.coeffW (m + 1)))) f b g) v I‖ ≤ M)
    (hFace : ∀ k : Fin (m + 1), ∃ M, ∀ g : Fin (m + 1) → Gh, ‖simplex U m (S.integrand m
      (cut χ m (S.faceE (k + 1) (Ser.w (m + 1)))) f b g) v I‖ ≤ M) :
    cov (S.C.liftForm D (S.lift b) 0) (fun w => S.W.vint (fun g => simplex U (m + 1)
      (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1))) f b g) w)) v I +
    S.W.vint (fun g => simplex U (m + 1) (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1)))
      (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g) v) I =
    S.W.vint (fun g => simplex U (m + 1) (S.integrand (m + 1)
      (S.interior (m + 1) (cut χ (m + 1) (S.coeffW (m + 1)))) f b g) v) I +
      (-1 : ℤ) ^ (m + 1) • ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • S.W.vint (fun g => simplex U m
        (S.integrand m (cut χ m (S.faceE (k + 1) (Ser.w (m + 1)))) f b g) v) I := by
  let N := m + 1
  let a := cut χ N (S.coeffW N)
  let A₀ := S.C.liftForm D (S.lift b) 0
  let Φ := fun y : (ℤ → X) × (ℤ → X) => simplex U N (igr S N a f y)
  let E := fun y : (ℤ → X) × (ℤ → X) => simplex U N (igr S N a
    (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) y) v I
  let G' := fun y : (ℤ → X) × (ℤ → X) => simplex U N (igr S N (S.interior N a) f y) v I
  let B := fun (k : Fin N) (y : (ℤ → X) × (ℤ → X)) => simplex U m
    (pull (Reidx.degen ((k : ℤ) + 1)) (igr S N a f y)) v I
  have hφ : ∀ g : Fin (N + 1) → Gh, GCD 1 (Φ (lab S b g)) := by
    intro g K
    exact ((gcd1_simplexRaw U N (((GCD.smul ((S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 N).of_le (by simp))
      (gcd1_cut_ev S hχ N (Ser.w N) (jumps_ext S hb g))).mapHom _ (continuous_algebraMap ℝ D)).mul
        ((hf.smooth _ (jumps_col S hb g)).pull _))) K).zsmul _
  have ha' : Central (A₀ v) := central_mapHom _
  have hCov := cov_vint_lab S hS hb N Φ A₀ v hφ ha' hBd I
  have hpoint : ∀ g : Fin (N + 1) → Gh, cov A₀ (Φ (lab S b g)) v I + E (lab S b g) =
      G' (lab S b g) + (-1 : ℤ) ^ N • ∑ k : Fin N, (-1 : ℤ) ^ (k : ℕ) • B k (lab S b g) := by
    intro g
    have hs := cov_simplex_integrand S hS.coset hb N g (gcd1_cut_ev S hχ N (Ser.w N) (jumps_ext S hb g))
      (hf.smooth _ (jumps_col S hb g)) hv (show v 0 < U by linarith) hI
      (cut_integrand_low S hb g hf (Setting.w_homog N) χ) (cut_integrand_top S g hχ hU)
      (fun w hch hstrict hW => cut_w_bar S N _ (jumps_ext S hb g) (openCuts_strict_chain hv hch hstrict hW
        (hnext.trans (hv.strict.monotone (by dsimp [N]; omega)))) )
    simpa only [Φ, E, G', B, A₀, a, N, Setting.coeffW, integrand_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range] using hs
  obtain ⟨ME,hME⟩ := hE
  obtain ⟨MG,hMG⟩ := hG
  have hBC : ∀ k : Fin N, ∃ M, ∀ g : Fin (N + 1) → Gh, ‖B k (lab S b g)‖ ≤ M := by
    intro k
    obtain ⟨M,hM⟩ := hFace k
    refine ⟨M,fun g => ?_⟩
    change ‖simplex U m (pull (Reidx.degen ((k : ℤ) + 1))
      (S.integrand N a f b g)) v I‖ ≤ M
    change ‖simplex U m (pull (Reidx.degen ((k : ℤ) + 1)) (S.integrand (m + 1) (cut χ (m + 1) (S.ev (Ser.w (m + 1)))) f b g)) v I‖ ≤ M
    rw [simplex_merge_face S hb g k hv (show v 0 < U by linarith) hnext hI hf (Setting.w_homog N) χ]
    exact hM (mergeAt k g)
  choose MB hMB using hBC
  have hCV : ∃ M, ∀ g : Fin (N + 1) → Gh, ‖cov A₀ (Φ (lab S b g)) v I‖ ≤ M := by
    choose ε hε M hM using hBd
    refine ⟨(∑ i ∈ I, M (I.erase i) i) + ∑ J ∈ I.powerset, ‖A₀ v J‖ * M (I \ J) 0, fun g => ?_⟩
    simp only [cov, Gr.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [d_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_zsmul_neg_one_pow]
      simpa only [Φ, a, N, integrand_eq, update_eq_self] using (hM (I.erase i) i g (v i) (Metric.mem_ball_self (hε _ _))).2
    · refine (norm_mul_apply_le _ _ _).trans (Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simpa only [Φ, a, N, integrand_eq, update_eq_self] using (hM (I \ J) 0 g (v 0) (Metric.mem_ball_self (hε _ _))).1
  obtain ⟨MCV,hMCV⟩ := hCV
  have hL := (hasSum_vint_lab S hS hb N (fun y => cov A₀ (Φ y) v I) hMCV).add
    (hasSum_vint_lab S hS hb N E hME)
  let K : Fin N → D := fun k => S.W.vint (fun g : Fin (m + 1) → Gh => simplex U m
    (S.integrand m (cut χ m (S.faceE (k + 1) (Ser.w (m + 1)))) f b g) v) I
  have hBK (k : Fin N) : HasSum (fun y : range (lab S b (n := N)) => S.W.P (N + 1) (lab S b (n := N) ⁻¹' {y.val}) * B k y.val)
      (K k) := by
    have hs := hasSum_vint_lab S hS hb N (B k) (hMB k)
    obtain ⟨M,hM⟩ := hFace k
    have he := vint_simplex_merge_face S hS hb k hv (show v 0 < U by linarith) hnext hI hf (Setting.w_homog N) χ hM
    change HasSum _ (S.W.vint (fun g => simplex U m (S.integrand m (cut χ m (S.faceE (k + 1) (Ser.w N))) f b g) v) I)
    rw [← he]
    exact hs
  have hR := (hasSum_vint_lab S hS hb N G' hMG).add ((hasSum_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) =>
    (hBK k).const_smul ((-1 : ℤ) ^ (k : ℕ))).const_smul ((-1 : ℤ) ^ N))
  have hEq : (fun y : range (lab S b (n := N)) => S.W.P (N + 1) (lab S b (n := N) ⁻¹' {y.val}) * cov A₀ (Φ y.val) v I +
      S.W.P (N + 1) (lab S b (n := N) ⁻¹' {y.val}) * E y.val) =
    (fun y : range (lab S b (n := N)) => S.W.P (N + 1) (lab S b (n := N) ⁻¹' {y.val}) * G' y.val +
      (-1 : ℤ) ^ N • ∑ k : Fin N, (-1 : ℤ) ^ (k : ℕ) • (S.W.P (N + 1) (lab S b (n := N) ⁻¹' {y.val}) * B k y.val)) := by
    funext y
    obtain ⟨g,hg⟩ := y.property
    rw [← mul_add, ← hg, hpoint g, mul_add, mul_smul_comm, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm]
  rw [hEq] at hL
  change cov A₀ (fun w => S.W.vint (fun g => Φ (lab S b g) w)) v I + _ = _
  rw [hCov]
  exact hL.unique hR

theorem cov_T_cutW_succ (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    {f : Setting.Form X D} (hf : Setting.InputForm 1 f) (hf' : Inp f) {χ : ℝ → ℝ} (hχ : Cutoff χ)
    {v : ℤ → ℝ} (hv : OpenCuts v) (hnext : v 0 + 9 ≤ v ((m + 1 : ℕ) : ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hBd : ∀ K i, ∃ ε > 0, ∃ M, ∀ (g : Fin (m + 2) → Gh) t, t ∈ Metric.ball (v i) ε →
      ‖simplex (v 0 + 9) (m + 1) (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1))) f b g) (update v i t) K‖ ≤ M ∧
      ‖pd i (fun w => simplex (v 0 + 9) (m + 1) (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1))) f b g) w K) (update v i t)‖ ≤ M)
    (hE : ∃ M, ∀ g : Fin (m + 2) → Gh, ‖simplex (v 0 + 9) (m + 1) (S.integrand (m + 1) (cut χ (m + 1) (S.coeffW (m + 1)))
      (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g) v I‖ ≤ M)
    (hG : ∃ M, ∀ g : Fin (m + 2) → Gh, ‖simplex (v 0 + 9) (m + 1) (S.integrand (m + 1)
      (S.interior (m + 1) (cut χ (m + 1) (S.coeffW (m + 1)))) f b g) v I‖ ≤ M)
    (hFace : ∀ k : Fin (m + 1), ∃ M, ∀ g : Fin (m + 1) → Gh, ‖simplex (v 0 + 9) m (S.integrand m
      (cut χ m (S.faceE (k + 1) (Ser.w (m + 1)))) f b g) v I‖ ≤ M) :
    cov (S.C.liftForm D (S.lift b) 0) (S.T (m + 1) 9 (cut χ (m + 1) (S.coeffW (m + 1))) f b) v I +
      S.T (m + 1) 9 (cut χ (m + 1) (S.coeffW (m + 1))) (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b v I =
    S.T (m + 1) 9 (S.interior (m + 1) (cut χ (m + 1) (S.coeffW (m + 1)))) f b v I +
      S.T m 9 (cut χ m (S.ev (Word.d₁ (Ser.w (m + 1))))) f b v I := by
  let a := cut χ (m+1) (S.coeffW (m+1))
  let F := fun w => S.W.vint (fun g => simplex (v 0+9) (m+1) (S.integrand (m+1) a f b g) w)
  have hF : ∀ w, w 0 + 3 ≤ v 0 + 9 → S.T (m+1) 9 a f b w = F w := fun w hw =>
    T_fixed_cut S hχ (m+1) (Ser.w (m+1)) f b w hw (by norm_num)
  have hFv := hF v (by linarith)
  have hloc (i : ℤ) : ∀ᶠ t in 𝓝 (v i), S.T (m+1) 9 a f b (update v i t) = F (update v i t) := by
    filter_upwards [Metric.ball_mem_nhds (v i) (show (0 : ℝ) < 1 by norm_num)] with t ht
    apply hF
    by_cases h : i = 0
    · subst i
      rw [update_self]
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      linarith [ht.2]
    · rw [update_of_ne (Ne.symm h)]
      linarith
  have hcov : cov (S.C.liftForm D (S.lift b) 0) (S.T (m+1) 9 a f b) v I =
      cov (S.C.liftForm D (S.lift b) 0) F v I := by
    simp only [cov, Gr.add_apply, hFv, add_left_inj]
    simp only [d_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (EventuallyEq.deriv_eq ?_)
    filter_upwards [hloc i] with t ht
    exact congrArg (fun z : Gr D => z (I.erase i)) ht
  have h := cov_cutW_succ S hS hb m hf hχ hv (show v 0 + 3 ≤ v 0 + 9 by linarith) hnext hI hBd hE hG hFace
  have hFaceSum := T_faceSum S hS hχ m (Setting.w_homog (m+1)) hf' hb v I hFace
  change cov (S.C.liftForm D (S.lift b) 0) (S.T (m+1) 9 a f b) v I + _ = _
  rw [hcov]
  exact h.trans (congrArg (_ + ·) hFaceSum)

theorem P_D (hS : Good S) {f : Setting.Form X D}
    (hf : Inp (S.covPast f))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.P (S.D f) b v I = S.D f b v I :=
  P_P S hS hf hb hv hI

theorem D_T_corner (hS : Good S) {m : ℕ} {B B₀ : ℝ} {a : Setting.Form X ℝ}
    (hB₀ : 0 ≤ B₀) (hB : B₀ ≤ B) (ha : Coef m B₀ a) (hpa : Past m a) (hInv : InvCoef (G := G) a)
    {f : Setting.Form X D} (hf : Inp f) (hTf : Inp (S.T m B a f))
    (hT1 : ∀ L, FiniteJumps L → GCD 1 (S.T m B a f L))
    (hTd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => S.T m B a f L w K) w‖ ≤ M)
    (hCov : Inp (S.covPast f)) {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : OpenCuts v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.D (S.T m B a f) b v I = cov (S.C.liftForm D (S.lift b) 0) (S.T m B a f b) v I ∧
      S.T m B a (S.D f) b v I = S.T m B a (S.covPast f) b v I := by
  constructor
  · rw [← cov_P S hS hTf hT1 hTd hb hv]
    simp only [cov, Gr.add_apply]
    congr 1
    · simp only [d_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (EventuallyEq.deriv_eq ?_)
      filter_upwards [hv.perturb i] with t ht
      exact P_T S hS hB₀ hB ha hInv hf hb (adm_of_openCuts ht) (fun j hj => hI _ (Finset.erase_subset _ _ hj))
    · exact Gr.mul_congr (fun _ _ => rfl) (fun J hJ => P_T S hS hB₀ hB ha hInv hf hb (adm_of_openCuts hv) (fun j hj => hI _ (hJ hj)))
  · exact T_P S hS hB₀ hB ha hpa hCov hb (adm_of_openCuts hv) hI

theorem D_D (hS : Good S) {f : Setting.Form X D} (hf : ∀ L, FiniteJumps L → GCD 2 (f L))
    (hcov : Inp (S.covPast f))
    (hcov1 : ∀ L, FiniteJumps L → GCD 1 (S.covPast f L))
    (hcovd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w →
      ‖pd i (fun w => S.covPast f L w K) w‖ ≤ M)
    (hD : Inp (S.D f))
    (hD1 : ∀ L, FiniteJumps L → GCD 1 (S.D f L))
    (hdD : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => S.D f L w K) w‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.D (S.D f) b v I = S.P (fun c w => mapHom (algebraMap ℝ D) (S.C.omega (S.lift c) 0 w) * f c w) b v I := by
  rw [← cov_P S hS hD hD1 hdD hb hv]
  have he : cov (S.C.liftForm D (S.lift b) 0) (S.P (S.D f) b) v I =
      cov (S.C.liftForm D (S.lift b) 0) (S.D f b) v I := by
    simp only [cov, Gr.add_apply]
    congr 1
    · simp only [d_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (Filter.EventuallyEq.deriv_eq ?_)
      filter_upwards [hv.perturb i] with t ht
      exact P_D S hS hcov hb (adm_of_openCuts ht) (fun j hj => hI _ (Finset.erase_subset _ _ hj))
    · exact Gr.mul_congr (fun _ _ => rfl) (fun J hJ => P_D S hS hcov hb (adm_of_openCuts hv) (fun j hj => hI _ (hJ hj)))
  rw [he]
  change cov (S.C.liftForm D (S.lift b) 0) (S.P (S.covPast f) b) v I = _
  rw [cov_P S hS hcov hcov1 hcovd hb hv]
  rw [S.D_eq_P_covPast, P_apply, P_apply]
  congr 1
  funext g
  have hJ := jumps_col S hb g
  have hTr := tame_lift S (jumps_trunc hJ 0)
  have hOmega := hv.omega S.C hTr (tame_lift S hJ) (m := 0)
    (fun i hi => by simp only [Setting.lift,Function.comp_apply,trunc,Nat.cast_zero,min_eq_left hi]) le_rfl le_rfl
  simp only [Setting.covPast]
  have hSq := S.C.cov_square hTr 0 (hf _ hJ) v
  dsimp only at hSq
  rw [hOmega] at hSq
  exact congrArg (fun z : Gr D => z I) hSq

theorem D_D_base (hS : Good S) {f : Setting.Form X D} (hf : Inp f) (hf2 : ∀ L, FiniteJumps L → GCD 2 (f L))
    (hcov : Inp (S.covPast f))
    (hcov1 : ∀ L, FiniteJumps L → GCD 1 (S.covPast f L))
    (hcovd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w →
      ‖pd i (fun w => S.covPast f L w K) w‖ ≤ M)
    (hD : Inp (S.D f))
    (hD1 : ∀ L, FiniteJumps L → GCD 1 (S.D f L))
    (hdD : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => S.D f L w K) w‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hOmega : ∃ M, ∀ g : Fin 1 → Gh, ‖(mapHom (algebraMap ℝ D) (S.C.omega (S.lift (S.col b g)) 0 v) * f (S.col b g) v) I‖ ≤ M) :
    S.D (S.D f) b v I - S.P f b v I = S.T 0 9 (S.ev (Word.gen .o) - 1) f b v I := by
  rw [D_D S hS hf2 hcov hcov1 hcovd hD hD1 hdD hb hv hI, T_zero_curvature S hS.coset hb hv]
  simp only [P_apply]
  obtain ⟨M,hM⟩ := hOmega
  have hL := hasSum_P_gen S hS hb (fun L => (mapHom (algebraMap ℝ D) (S.C.omega (S.lift L) 0 v) * f L v) I) hM
  have hF := hasSum_P S hS hf hb (adm_of_openCuts hv).1 I
  obtain ⟨M',hM'⟩ := hf.bdd I
  have hR := hasSum_P_gen S hS hb (fun L => ((mapHom (algebraMap ℝ D) (S.C.omega (S.lift L) 0 v) - 1) * f L v) I)
    (M := M + M') (fun g => by
      rw [sub_mul, one_mul, Gr.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (hM g) (hM' _ _ (jumps_col S hb g) (adm_of_openCuts hv).1)))
  have h := hL.sub hF
  have he : (fun y : range (lab S b (n := 0)) => S.W.P 1 (lab S b (n := 0) ⁻¹' {y.val}) *
    (mapHom (algebraMap ℝ D) (S.C.omega (S.lift y.val.2) 0 v) * f y.val.2 v) I -
      S.W.P 1 (lab S b (n := 0) ⁻¹' {y.val}) * f y.val.2 v I) =
    (fun y : range (lab S b (n := 0)) => S.W.P 1 (lab S b (n := 0) ⁻¹' {y.val}) *
      ((mapHom (algebraMap ℝ D) (S.C.omega (S.lift y.val.2) 0 v) - 1) * f y.val.2 v) I) := by
    funext y
    rw [sub_mul, one_mul, Gr.sub_apply, mul_sub]
  rw [he] at h
  simpa only [P_apply] using h.unique hR

def Wpart (m : ℕ) : Setting.Form X ℝ := cut Kernel.cut m (S.coeffW m)
def Wsum (f : Setting.Form X D) := S.series 9 (Wpart S) f

theorem cov_hasSum_local {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {ι : Type*} (F : ι → (ℤ → ℝ) → Gr A) (Fs a : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ)
    (hF : ∀ j, GCD 1 (F j)) (hs : ∀ K, HasSum (fun j => F j v K) (Fs v K))
    (hLocal : ∀ K i, ∃ ε > 0, ∃ u : ι → ℝ, Summable u ∧
      (∀ j t, t ∈ Metric.ball (v i) ε → ‖pd i (fun w => F j w K) (update v i t)‖ ≤ u j) ∧
      (∀ t ∈ Metric.ball (v i) ε, HasSum (fun j => F j (update v i t) K) (Fs (update v i t) K)))
    (I : Finset ℤ) : HasSum (fun j => cov a (F j) v I) (cov a Fs v I) := by
  have hpd (K : Finset ℤ) (i : ℤ) : HasSum (fun j => pd i (fun w => F j w K) v) (pd i (fun w => Fs w K) v) := by
    obtain ⟨ε,hε,u,hu,hBd,hSum⟩ := hLocal K i
    have h₀ := Metric.mem_ball_self hε (x := v i)
    have hDeriv := hasDerivAt_tsum_of_isPreconnected (y := v i)
      (g := fun j t => F j (update v i t) K)
      (g' := fun j t => pd i (fun w => F j w K) (update v i t))
      hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun j t _ => (hF j K).hasDerivAt_update le_rfl i v t)
      hBd h₀ (by simpa only [update_eq_self] using (hs K).summable) h₀
    have heq : (fun t => Fs (update v i t) K) =ᶠ[𝓝 (v i)] fun t => ∑' j, F j (update v i t) K := by
      filter_upwards [Metric.ball_mem_nhds _ hε] with t ht
      exact (hSum t ht).tsum_eq.symm
    rw [show pd i (fun w => Fs w K) v = deriv (fun t => Fs (update v i t) K) (v i) from rfl,
      (hDeriv.congr_of_eventuallyEq heq).deriv]
    simp only [update_eq_self]
    exact (Summable.of_norm_bounded hu fun j => by simpa only [update_eq_self] using hBd j (v i) h₀).hasSum
  simp only [cov, Gr.add_apply]
  refine HasSum.add ?_ ?_
  · simp only [d_apply]
    exact hasSum_sum fun i _ => (hpd _ i).const_smul _
  · simp only [mul_apply]
    exact hasSum_sum fun J _ => ((hs _).mul_left _).const_smul _

theorem D_hasSum_of_bounds (hS : Good S) {ι : Type*} [Countable ι]
    (F : ι → Setting.Form X D) (Fs : Setting.Form X D)
    (hF : ∀ j L, FiniteJumps L → GCD 2 (F j L))
    {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ)
    (hSum : ∀ g : Fin 1 → Gh, ∀ K, HasSum (fun j => F j (S.col b g) v K) (Fs (S.col b g) v K))
    (hLocal : ∀ g : Fin 1 → Gh, ∀ K i, ∃ ε > 0, ∃ u : ι → ℝ, Summable u ∧
      (∀ j t, t ∈ Metric.ball (v i) ε → ‖pd i (fun w => F j (S.col b g) w K) (update v i t)‖ ≤ u j) ∧
      (∀ t ∈ Metric.ball (v i) ε, HasSum (fun j => F j (S.col b g) (update v i t) K) (Fs (S.col b g) (update v i t) K)))
    (u : Finset ℤ → ι → ℝ) (hu : ∀ K, Summable (u K))
    (hBd : ∀ j (g : Fin 1 → Gh) K,
      ‖cov (S.C.liftForm D (S.lift (trunc 0 (S.col b g))) 0) (F j (S.col b g)) v K‖ ≤ u K j)
    (I : Finset ℤ) : HasSum (fun j => S.D (F j) b v I) (S.D Fs b v I) := by
  simp only [S.D_eq_P_covPast, P_apply, Setting.covPast]
  exact VectorMeasure.hasSum_integral_of_dominated_convergence (μ := S.W.P 1) (B := rowMul)
    (fun j _ => u I j)
    (fun j => (stronglyMeasurable_lab S hS hb 0 (fun z => cov (S.C.liftForm D (S.lift (trunc 0 z.2)) 0) (F j z.2) v I)).aestronglyMeasurable)
    (fun j => ae_of_all _ fun g => hBd j g I) (ae_of_all _ fun _ => hu _) (integrable_const _)
    (ae_of_all _ fun g => cov_hasSum_local (fun j => F j (S.col b g)) (Fs (S.col b g)) _ v
      (fun j => (hF j _ (jumps_col S hb g)).of_le (by norm_num)) (hSum g) (hLocal g) I)

theorem D_add (hS : Good S) {f f' : Setting.Form X D} (hf : ∀ L, FiniteJumps L → GCD 1 (f L))
    (hf' : ∀ L, FiniteJumps L → GCD 1 (f' L)) {b : ℤ → X} (hb : FiniteJumps b)
    (v : ℤ → ℝ) (I : Finset ℤ) (hBd : ∃ M, ∀ g : Fin 1 → Gh,
      ‖cov (S.C.liftForm D (S.lift (trunc 0 (S.col b g))) 0) (f (S.col b g)) v I‖ ≤ M ∧
      ‖cov (S.C.liftForm D (S.lift (trunc 0 (S.col b g))) 0) (f' (S.col b g)) v I‖ ≤ M) :
    S.D (f+f') b v I = S.D f b v I + S.D f' b v I := by
  obtain ⟨M,hM⟩ := hBd
  simp only [S.D_eq_P_covPast, P_apply, Setting.covPast]
  have he (g : Fin 1 → Gh) : cov (S.C.liftForm D (S.lift (trunc 0 (S.col b g))) 0) ((f+f') (S.col b g)) v I =
      cov (S.C.liftForm D (S.lift (trunc 0 (S.col b g))) 0) (f (S.col b g)) v I +
      cov (S.C.liftForm D (S.lift (trunc 0 (S.col b g))) 0) (f' (S.col b g)) v I := by
    simp only [cov, Pi.add_apply, mul_add, Gr.add_apply]
    rw [show d (f (S.col b g) + f' (S.col b g)) v = d (f (S.col b g)) v + d (f' (S.col b g)) v from d_add (hf _ (jumps_col S hb g)) (hf' _ (jumps_col S hb g)) v, Gr.add_apply]
    abel
  rw [VectorMeasure.integral_congr_ae (ae_of_all _ he)]
  let A := fun L => cov (S.C.liftForm D (S.lift (trunc 0 L)) 0) (f L) v I
  let A' := fun L => cov (S.C.liftForm D (S.lift (trunc 0 L)) 0) (f' L) v I
  have hL := hasSum_P_gen S hS hb (fun L => A L + A' L) (M := M+M) fun g =>
    (norm_add_le _ _).trans (add_le_add (hM g).1 (hM g).2)
  have hR := (hasSum_P_gen S hS hb A (fun g => (hM g).1)).add (hasSum_P_gen S hS hb A' (fun g => (hM g).2))
  simp only [mul_add] at hL
  exact hL.unique hR

theorem P_hasSum_input (hS : Good S) {ι : Type*} [Countable ι]
    (F : ι → Setting.Form X D) (Fs : Setting.Form X D)
    {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ) (I : Finset ℤ)
    (u : ι → ℝ) (hu : Summable u)
    (hBd : ∀ j (g : Fin 1 → Gh), ‖F j (S.col b g) v I‖ ≤ u j)
    (hSum : ∀ g : Fin 1 → Gh, HasSum (fun j => F j (S.col b g) v I) (Fs (S.col b g) v I)) :
    HasSum (fun j => S.P (F j) b v I) (S.P Fs b v I) := by
  simp only [P_apply]
  exact VectorMeasure.hasSum_integral_of_dominated_convergence (μ := S.W.P 1) (B := rowMul)
    (fun j _ => u j) (fun j => (stronglyMeasurable_lab S hS hb 0 (fun z => F j z.2 v I)).aestronglyMeasurable)
    (fun j => ae_of_all _ (hBd j)) (ae_of_all _ fun _ => hu) (integrable_const _) (ae_of_all _ hSum)

theorem P_add (hS : Good S) {f f' : Setting.Form X D} {b : ℤ → X} (hb : FiniteJumps b)
    (v : ℤ → ℝ) (I : Finset ℤ) (hBd : ∃ M, ∀ g : Fin 1 → Gh,
      ‖f (S.col b g) v I‖ ≤ M ∧ ‖f' (S.col b g) v I‖ ≤ M) :
    S.P (f+f') b v I = S.P f b v I + S.P f' b v I := by
  obtain ⟨M,hM⟩ := hBd
  let F : Fin 2 → Setting.Form X D := ![f,f']
  have hBd' (i : Fin 2) (g : Fin 1 → Gh) : ‖F i (S.col b g) v I‖ ≤ M := by
    fin_cases i
    · exact (hM g).1
    · exact (hM g).2
  have hs (g : Fin 1 → Gh) : HasSum (fun i => F i (S.col b g) v I) ((f+f') (S.col b g) v I) := by
    simpa only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Gr.add_apply] using hasSum_fintype (fun i => F i (S.col b g) v I)
  have h := P_hasSum_input S hS F (f+f') hb v I (fun _ => M) (hasSum_fintype _).summable hBd' hs
  simpa only [tsum_fintype, F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h.tsum_eq.symm

theorem P_series (hS : Good S) {a : ℕ → Setting.Form X ℝ} {B₀ B : ℝ} (h₀ : 0 ≤ B₀) (hB : B₀ ≤ B)
    (hA : ∀ m, Coef m B₀ (a m)) (hInv : ∀ m, InvCoef (G := G) (a m))
    {f : Setting.Form X D} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (u : ℕ → ℝ) (hu : Summable u) (hBd : ∀ m (g : Fin 1 → Gh), ‖S.T m B (a m) f (S.col b g) v I‖ ≤ u m) :
    S.P (S.series B a f) b v I = S.series B a f b v I := by
  have hs := P_hasSum_input S hS (fun m => S.T m B (a m) f) (S.series B a f) hb v I u hu hBd
    (fun g => (hu.of_norm_bounded fun m => hBd m g).hasSum)
  simp_rw [P_T S hS h₀ hB (hA _) (hInv _) hf hb hv hI] at hs
  exact hs.tsum_eq.symm

theorem series_P (hS : Good S) {a : ℕ → Setting.Form X ℝ} {B₀ B : ℝ} (h₀ : 0 ≤ B₀) (hB : B₀ ≤ B)
    (hA : ∀ m, Coef m B₀ (a m)) (hPast : ∀ m, Past m (a m))
    {f : Setting.Form X D} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.series B a (S.P f) b v I = S.series B a f b v I := by
  change (∑' m, S.T m B (a m) (S.P f) b v I) = ∑' m, S.T m B (a m) f b v I
  exact tsum_congr fun m => T_P S hS h₀ hB (hA m) (hPast m) hf hb hv hI

theorem D_P (hS : Good S) {f : Setting.Form X D} (hf : Inp f)
    (hf1 : ∀ L, FiniteJumps L → GCD 1 (f L))
    (hfd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => f L w K) w‖ ≤ M)
    (hCov : Inp (S.covPast f))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.D (S.P f) b v I = S.D f b v I := by
  rw [← P_D S hS hCov hb (adm_of_openCuts hv) hI]
  simp only [S.D_eq_P_covPast, P_apply]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ fun g => by
    have hJ := jumps_col S hb g
    have he : S.covPast (S.P f) (S.col b g) v I = S.D f (S.col b g) v I := by
      rw [S.covPast_eq_cov_open (S.P f) hJ hv, cov_P S hS hf hf1 hfd hJ hv]
    simpa only [S.D_eq_P_covPast,P_apply] using he)

theorem Q_P (hS : Good S) {f : Setting.Form X D} (hf : Inp f)
    (hf1 : ∀ L, FiniteJumps L → GCD 1 (f L))
    (hfd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => f L w K) w‖ ≤ M)
    (hCov : Inp (S.covPast f))
    (hW : ∀ (m : ℕ) K, ∃ M, ∀ L w, FiniteJumps L → MonoTo m w → ‖Wpart S m L w K‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.Q (S.P f) b v I = S.Q f b v I := by
  change S.D (S.P f) b v I + S.series 9 (Wpart S) (S.P f) b v I = S.D f b v I + S.series 9 (Wpart S) f b v I
  rw [D_P S hS hf hf1 hfd hCov hb hv hI,
    series_P S hS (a := Wpart S) (B := 9) (B₀ := 3) (by norm_num) (by norm_num) (fun m => cut_ev_coef S cutoff_cut (Setting.w_homog m) (hW m))
      (fun m => cut_ev_past S Kernel.cut (Setting.w_homog m)) hf hb (adm_of_openCuts hv) hI]

theorem P_Q (hS : Good S) {f : Setting.Form X D} (hf : Inp f)
    (hCov : Inp (S.covPast f))
    (hW : ∀ (m : ℕ) K, ∃ M, ∀ L w, FiniteJumps L → MonoTo m w → ‖Wpart S m L w K‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hBd : ∃ M, ∀ g : Fin 1 → Gh, ‖S.D f (S.col b g) v I‖ ≤ M ∧ ‖Wsum S f (S.col b g) v I‖ ≤ M)
    (u : ℕ → ℝ) (hu : Summable u) (hWbd : ∀ m (g : Fin 1 → Gh), ‖S.T m 9 (Wpart S m) f (S.col b g) v I‖ ≤ u m) :
    S.P (S.Q f) b v I = S.Q f b v I := by
  change S.P (S.D f + Wsum S f) b v I = S.D f b v I + Wsum S f b v I
  rw [P_add S hS hb v I hBd, P_D S hS hCov hb hv hI]
  change S.D f b v I + S.P (S.series 9 (Wpart S) f) b v I = S.D f b v I + S.series 9 (Wpart S) f b v I
  rw [P_series S hS (a := Wpart S) (B := 9) (B₀ := 3) (by norm_num) (by norm_num) (fun m => cut_ev_coef S cutoff_cut (Setting.w_homog m) (hW m))
    (fun m => cut_ev_inv S hS.coset Kernel.cut (Setting.w_homog m)) hf hb hv hI u hu hWbd]

theorem Wsum_comp_of_bounds (hS : Good S) {f : Setting.Form X D}
    (hA : ∀ m L, FiniteJumps L → GCD 0 (Wpart S m L))
    (hF : ∀ m L, FiniteJumps L → GCD 0 (S.T m 9 (Wpart S m) f L))
    {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ) (I : Finset ℤ)
    (u : ℕ → Finset ℤ → ℕ → ℝ) (hu : ∀ m K, Summable (u m K)) (hu₀ : ∀ m K i, 0 ≤ u m K i)
    (hBd : ∀ m i (g : Fin (m+1) → Gh) w K, Chain m v w → w m ≤ v 0 + 9 →
      ‖S.integrand m (Wpart S m) (S.T i 9 (Wpart S i) f) b g w K‖ ≤ u m K i)
    (hSum : ∀ (m : ℕ) (g : Fin (m+1) → Gh) w K, Chain m v w → w m ≤ v 0 + 9 →
      Summable fun i => S.T i 9 (Wpart S i) f (S.col b g) (w ∘ Reidx.shift m) K)
    (hPair : Summable fun p : ℕ × ℕ => S.T p.1 9 (Wpart S p.1) (S.T p.2 9 (Wpart S p.2) f) b v I) :
    HasSum (fun m => ∑ i ∈ Finset.Ioo 0 m,
      S.T i 9 (Wpart S i) (S.T (m-i) 9 (Wpart S (m-i)) f) b v I) (Wsum S (Wsum S f) b v I) := by
  let F := fun p : ℕ × ℕ => S.T p.1 9 (Wpart S p.1) (S.T p.2 9 (Wpart S p.2) f) b v I
  let g := fun i => S.T i 9 (Wpart S i) (Wsum S f) b v I
  have hg (m : ℕ) : HasSum (fun j => F (m,j)) (g m) :=
    T_hasSum_input S hS m (by norm_num) (Wpart S m) (hA m) (fun j => S.T j 9 (Wpart S j) f) (Wsum S f)
      hF hb v (u m) (hu m) (hu₀ m) (hBd m) (fun g w K hw hwU => (hSum m g w K hw hwU).hasSum) I
  have h0 : Wpart S 0 = 0 := by funext L w; simp [Wpart, cut, S.coeffW_zero]
  have h0l : ∀ j, F (0,j) = 0 := fun j => by simp [F, h0, S.T_zero_coeff]
  have h0r : ∀ i, F (i,0) = 0 := by
    intro i
    simp only [F, h0, S.T_zero_coeff]
    rw [S.T_eq_zero i 9 _ _ (fun _ _ _ _ _ => by simp [Setting.integrand, pull])]
    rfl
  have hga : HasSum g (Wsum S (Wsum S f) b v I) := (hPair.hasSum.prod_fiberwise hg).summable.hasSum
  exact hasSum_pair_antidiagonal F hPair hg hga h0l h0r

omit [Countable X] in
theorem Q_square_of_sums {f : Setting.Form X D} (b : ℤ → X) (v : ℤ → ℝ) (I : Finset ℤ)
    (hBase : S.D (S.D f) b v I - S.P f b v I = S.T 0 9 (S.ev (Word.gen .o) - 1) f b v I)
    (hStokes : ∀ m : ℕ,
      S.D (S.T (m+1) 9 (Wpart S (m+1)) f) b v I + S.T (m+1) 9 (Wpart S (m+1)) (S.D f) b v I =
      S.T (m+1) 9 (S.interior (m+1) (Wpart S (m+1))) f b v I + S.T m 9 (cut Kernel.cut m (S.ev (Word.d₁ (Ser.w (m+1))))) f b v I)
    (hProd : ∀ i j : ℕ,
      S.T i 9 (Wpart S i) (S.T j 9 (Wpart S j) f) b v I =
      (-1 : ℤ) ^ j • S.T (i+j) 9 (concat i (Wpart S i) (Wpart S j)) f b v I)
    (hCoeff : ∀ m : ℕ, S.T m 9 (S.coeffC Kernel.cut m) f b v I =
      (S.T m 9 (if m = 0 then S.ev (Word.gen .o) - 1 else 0) f b v I +
        S.T m 9 (S.interior m (Wpart S m)) f b v I + S.T m 9 (cut Kernel.cut m (S.ev (Word.d₁ (Ser.w (m+1))))) f b v I) +
      ∑ i ∈ Finset.Ioo 0 m, (-1 : ℤ) ^ (m-i) • S.T m 9 (concat i (Wpart S i) (Wpart S (m-i))) f b v I)
    (hL : HasSum (fun m => S.D (S.T m 9 (Wpart S m) f) b v I) (S.D (Wsum S f) b v I))
    (hR : HasSum (fun m => S.T m 9 (Wpart S m) (S.D f) b v I) (Wsum S (S.D f) b v I))
    (hE : Summable fun m => S.T m 9 (S.interior m (Wpart S m)) f b v I)
    (hF : Summable fun m => S.T m 9 (cut Kernel.cut m (S.ev (Word.d₁ (Ser.w (m+1))))) f b v I)
    (hP : HasSum (fun m => ∑ i ∈ Finset.Ioo 0 m,
        S.T i 9 (Wpart S i) (S.T (m-i) 9 (Wpart S (m-i)) f) b v I) (Wsum S (Wsum S f) b v I))
    (hDadd : S.D (S.Q f) b v I = S.D (S.D f) b v I + S.D (Wsum S f) b v I)
    (hWadd : Wsum S (S.Q f) b v I = Wsum S (S.D f) b v I + Wsum S (Wsum S f) b v I) :
    S.Q (S.Q f) b v I = S.P f b v I - S.R f b v I := by
  let l := fun m => S.D (S.T m 9 (Wpart S m) f) b v I
  let r := fun m => S.T m 9 (Wpart S m) (S.D f) b v I
  let e := fun m => S.T m 9 (S.interior m (Wpart S m)) f b v I
  let t := fun m => S.T m 9 (cut Kernel.cut m (S.ev (Word.d₁ (Ser.w (m+1))))) f b v I
  let p := fun m => ∑ i ∈ Finset.Ioo 0 m, S.T i 9 (Wpart S i) (S.T (m-i) 9 (Wpart S (m-i)) f) b v I
  let c := fun m => S.T m 9 (S.coeffC Kernel.cut m) f b v I
  have ha0 : Wpart S 0 = 0 := by funext L w; simp [Wpart, cut, S.coeffW_zero]
  have hD0 : S.D (0 : Setting.Form X D) = 0 := by
    rw [S.D_eq_P_covPast]
    have he : S.covPast (0 : Setting.Form X D) = 0 := by
      funext L w
      change d (fun _ => (0 : Gr D)) w + S.C.liftForm D (S.lift (trunc 0 L)) 0 w * 0 = 0
      rw [d_const, mul_zero, add_zero]
    rw [he]
    exact S.T_eq_zero 0 0 1 0 (fun _ _ _ _ _ => by simp [Setting.integrand, pull])
  have he0 : S.interior 0 (Wpart S 0) = 0 := by rw [ha0]; funext L w; exact S.interior_zero 0 L w
  have hzero : l 0 = 0 ∧ r 0 = 0 ∧ e 0 = 0 := by
    refine ⟨?_,?_,?_⟩
    · simp only [l,ha0,S.T_zero_coeff,hD0,Pi.zero_apply,Gr.zero_apply]
    · simp only [r,ha0,S.T_zero_coeff,Pi.zero_apply,Gr.zero_apply]
    · simp only [e,he0,S.T_zero_coeff,Pi.zero_apply,Gr.zero_apply]
  have hcoeff : ∀ m, c m = (if m = 0 then S.D (S.D f) b v I - S.P f b v I else 0) + (e m + t m) + p m := by
    intro m
    have he : S.T m 9 (if m = 0 then S.ev (Word.gen .o) - 1 else 0) f b v I =
        if m = 0 then S.D (S.D f) b v I - S.P f b v I else 0 := by
      split_ifs with h
      · subst m; exact hBase.symm
      · rw [S.T_zero_coeff]; rfl
    have hp' : p m = ∑ i ∈ Finset.Ioo 0 m, (-1 : ℤ) ^ (m-i) • S.T m 9 (concat i (Wpart S i) (Wpart S (m-i))) f b v I := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hProd i (m-i), Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le]
    dsimp only [c]
    rw [hCoeff, he, hp']
    abel
  have h := sum_cut_coefficients _ _ _ c l r e t p hL hR hE hF hP hzero hStokes hcoeff
  have hsum := h.tsum_eq
  change S.D (S.Q f) b v I + Wsum S (S.Q f) b v I = S.P f b v I - -(∑' m, c m)
  rw [hDadd, hWadd, hsum]
  abel

theorem Q_square (hS : Good S) {f : Setting.Form X D} (hf : Setting.InputForm 2 f)
    (hCov : Inp (S.covPast f))
    (hCov1 : ∀ L, FiniteJumps L → GCD 1 (S.covPast f L))
    (hCovd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w →
      ‖pd i (fun w => S.covPast f L w K) w‖ ≤ M)
    (hD : Inp (S.D f)) (hD1 : ∀ L, FiniteJumps L → GCD 1 (S.D f L))
    (hDd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => S.D f L w K) w‖ ≤ M)
    (hW : ∀ (m : ℕ) K, ∃ M, ∀ L w, FiniteJumps L → MonoTo m w → ‖Wpart S m L w K‖ ≤ M)
    (hTf : ∀ m, Inp (S.T m 9 (Wpart S m) f))
    (hT1 : ∀ m L, FiniteJumps L → GCD 1 (S.T m 9 (Wpart S m) f L))
    (hTd : ∀ m K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w →
      ‖pd i (fun w => S.T m 9 (Wpart S m) f L w K) w‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hv₁ : v 0 + 9 ≤ v 1)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hOmega : ∃ M, ∀ g : Fin 1 → Gh, ‖(mapHom (algebraMap ℝ D) (S.C.omega (S.lift (S.col b g)) 0 v) * f (S.col b g) v) I‖ ≤ M)
    (hBd : ∀ m K i, ∃ ε > 0, ∃ M, ∀ (g : Fin (m + 2) → Gh) t, t ∈ Metric.ball (v i) ε →
      ‖simplex (v 0 + 9) (m + 1) (S.integrand (m + 1) (Wpart S (m + 1)) f b g) (update v i t) K‖ ≤ M ∧
      ‖pd i (fun w => simplex (v 0 + 9) (m + 1) (S.integrand (m + 1) (Wpart S (m + 1)) f b g) w K) (update v i t)‖ ≤ M)
    (hE : ∀ m, ∃ M, ∀ g : Fin (m + 2) → Gh, ‖simplex (v 0 + 9) (m + 1) (S.integrand (m + 1) (Wpart S (m + 1))
      (S.covPast f) b g) v I‖ ≤ M)
    (hG : ∀ m, ∃ M, ∀ g : Fin (m + 2) → Gh, ‖simplex (v 0 + 9) (m + 1) (S.integrand (m + 1)
      (S.interior (m + 1) (Wpart S (m + 1))) f b g) v I‖ ≤ M)
    (hFace : ∀ m (k : Fin (m + 1)), ∃ M, ∀ g : Fin (m + 1) → Gh, ‖simplex (v 0 + 9) m (S.integrand m
      (cut Kernel.cut m (S.faceE (k + 1) (Ser.w (m + 1)))) f b g) v I‖ ≤ M)
    (hCoeff : ∀ m, ∀ j ∈ (Finset.univ : Finset (Fin 3)).disjSum (Finset.Ioo 0 m), ∃ M, ∀ g : Fin (m+1) → Gh,
      ‖simplex (v 0 + 9) m (S.integrand m (cutIdentityCoeff S Kernel.cut m j) f b g) v I‖ ≤ M)
    (hL : HasSum (fun m => S.D (S.T m 9 (Wpart S m) f) b v I) (S.D (Wsum S f) b v I))
    (hR : Summable (fun m => S.T m 9 (Wpart S m) (S.D f) b v I))
    (hInterior : Summable fun m => S.T m 9 (S.interior m (Wpart S m)) f b v I)
    (hP : HasSum (fun m => ∑ i ∈ Finset.Ioo 0 m,
        S.T i 9 (Wpart S i) (S.T (m-i) 9 (Wpart S (m-i)) f) b v I) (Wsum S (Wsum S f) b v I))
    (hDadd : S.D (S.Q f) b v I = S.D (S.D f) b v I + S.D (Wsum S f) b v I)
    (hWadd : Wsum S (S.Q f) b v I = Wsum S (S.D f) b v I + Wsum S (Wsum S f) b v I) :
    S.Q (S.Q f) b v I = S.P f b v I - S.R f b v I := by
  have hInp : Inp f := ⟨hf.lab, fun L hL => (hf.smooth L hL).of_le (by norm_num), hf.bdd⟩
  have hInp1 : Setting.InputForm 1 f := ⟨fun L hL => (hf.smooth L hL).of_le (by norm_num), hf.lab, hf.past, hf.deg,
    hf.compat, hf.bdd, hf.bdd_pd⟩
  have hnext (m : ℕ) : v 0 + 9 ≤ v ((m+1 : ℕ) : ℤ) := hv₁.trans (hv.strict.monotone (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)))
  have hStokes (m : ℕ) :
      S.D (S.T (m+1) 9 (Wpart S (m+1)) f) b v I + S.T (m+1) 9 (Wpart S (m+1)) (S.D f) b v I =
        S.T (m+1) 9 (S.interior (m+1) (Wpart S (m+1))) f b v I +
          S.T m 9 (cut Kernel.cut m (S.ev (Word.d₁ (Ser.w (m+1))))) f b v I := by
    have hCorner := D_T_corner S hS (m := m+1) (B₀ := 3) (B := 9) (a := Wpart S (m+1)) (by norm_num) (by norm_num)
      (cut_ev_coef S cutoff_cut (Setting.w_homog (m+1)) (hW (m+1))) (cut_ev_past S Kernel.cut (Setting.w_homog (m+1)))
      (cut_ev_inv S hS.coset Kernel.cut (Setting.w_homog (m+1))) hInp (hTf (m+1)) (hT1 (m+1)) (hTd (m+1)) hCov hb hv hI
    rw [hCorner.1, hCorner.2]
    have hEq (g : Fin (m+2) → Gh) : S.integrand (m+1) (Wpart S (m+1)) (S.covPast f) b g =
        S.integrand (m+1) (Wpart S (m+1)) (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g := by
      funext w
      change _ * pull (Reidx.shift ((m+1 : ℕ):ℤ)) (S.covPast f (S.col b g)) w =
        _ * pull (Reidx.shift ((m+1 : ℕ):ℤ)) (cov (S.C.liftForm D (S.lift (S.col b g)) 0) (f (S.col b g))) w
      rw [S.covPast_col_of_pos f (Nat.zero_lt_succ m) b g]
    have hE' : ∃ M, ∀ g : Fin (m+2) → Gh, ‖simplex (v 0+9) (m+1) (S.integrand (m+1) (Wpart S (m+1))
        (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b g) v I‖ ≤ M := by
      simp_rw [← hEq]
      exact hE m
    have ht : S.T (m+1) 9 (Wpart S (m+1)) (S.covPast f) b v I = S.T (m+1) 9 (Wpart S (m+1))
        (fun L => cov (S.C.liftForm D (S.lift L) 0) (f L)) b v I := by
      simp only [Setting.T,hEq]
    rw [ht]
    exact cov_T_cutW_succ S hS hb m hInp1 hInp cutoff_cut hv (hnext m) hI (hBd m) hE' (hG m) (hFace m)
  have hBoundary : Summable fun m => S.T m 9 (cut Kernel.cut m (S.ev (Word.d₁ (Ser.w (m+1))))) f b v I := by
    have hl := ((hasSum_nat_add_iff' 1).mpr hL).summable
    have hr := ((hasSum_nat_add_iff' 1).mpr hR.hasSum).summable
    have he := ((hasSum_nat_add_iff' 1).mpr hInterior.hasSum).summable
    refine ((hl.add hr).sub he).congr fun m => ?_
    rw [hStokes m,add_sub_cancel_left]
  refine Q_square_of_sums S b v I
    (D_D_base S hS hInp hf.smooth hCov hCov1 hCovd hD hD1 hDd hb hv hI hOmega) hStokes ?_ ?_
    hL hR.hasSum hInterior hBoundary hP hDadd hWadd
  · intro i j
    exact T_cutW_T S hS cutoff_cut i j (hW i) (hW j) hInp hb hv (hnext (i+j)) hI
  · intro m
    exact T_cut_identity S hS cutoff_cut m hInp hb hv (hnext m) hI (hCoeff m)

end Setting

end Bost.Index
