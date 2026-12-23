module

public import Bost.KTheory.LaurentApproximation
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
open scoped BigOperators unitInterval
open Filter Topology

namespace Bost.KTheory.Toeplitz


section Radius

variable {A : Type*} [NormedRing A] [CompleteSpace A]

omit [CompleteSpace A] in
private theorem radius_of_le {r s : ℕ} {a : Laurent A} (ha : radius a r) (h : r ≤ s) : radius a s := by
  intro k hk
  apply ha k
  rcases hk with h'|h'
  · left; omega
  · right; omega

theorem radius_zero (r : ℕ) : radius (0 : Laurent A) r := by
  intro k _; rfl

omit [CompleteSpace A] in
theorem radius_one : radius (1 : Laurent A) 0 := by
  intro k hk
  have h : Multiplicative.ofAdd k ≠ 1 := by
    intro e
    have hz : k = 0 := e
    rcases hk with hk|hk <;> omega
  unfold coeff
  rw [Ell1.one_apply,ite_eq_right h]

theorem radius_add {a b : Laurent A} {r s : ℕ} (ha : radius a r) (hb : radius b s) : radius (a+b) (max r s) := by
  intro k hk
  change coeff a k + coeff b k = 0
  rw [(radius_of_le ha (le_max_left _ _)) k hk,(radius_of_le hb (le_max_right _ _)) k hk,add_zero]

theorem radius_neg {a : Laurent A} {r : ℕ} (ha : radius a r) : radius (-a) r := by
  intro k hk
  change -coeff a k=0
  rw [ha k hk,neg_zero]

theorem radius_sub {a b : Laurent A} {r s : ℕ} (ha : radius a r) (hb : radius b s) : radius (a-b) (max r s) := by
  simpa [sub_eq_add_neg] using radius_add ha (radius_neg hb)

omit [CompleteSpace A] in
theorem radius_mul {a b : Laurent A} {r s : ℕ} (ha : radius a r) (hb : radius b s) : radius (a*b) (r+s) := by
  intro k hk
  rw [coeff,Ell1.mul_apply]
  rw [show (0 : A) = ∑' (_ : Multiplicative ℤ), (0 : A) by simp]
  apply tsum_congr
  intro l
  change coeff a (Multiplicative.toAdd l) * coeff b (-Multiplicative.toAdd l+k) = 0
  by_cases hz : coeff a (Multiplicative.toAdd l) = 0
  · rw [hz,zero_mul]
  by_cases hz' : coeff b (-Multiplicative.toAdd l+k) = 0
  · rw [hz',mul_zero]
  have h1 := not_or.mp (fun e => hz (ha _ e))
  have h2 := not_or.mp (fun e => hz' (hb _ e))
  exfalso
  rcases hk with hk|hk <;> omega

theorem radius_pow {a : Laurent A} {r : ℕ} (ha : radius a r) (k : ℕ) : radius (a^k) (r*k) := by
  induction k with
  | zero => simpa using (radius_one (A := A))
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ]
    exact radius_mul ih ha

theorem radius_finset_sum {ι : Type*} (s : Finset ι) (a : ι → Laurent A) (r : ℕ)
    (h : ∀ i ∈ s, radius (a i) r) : radius (∑ i ∈ s, a i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (radius_zero (A := A) r)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using radius_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Radius

section Newton

variable {A : Type*} [NormedRing A] [CompleteSpace A]

def newtonInverse (a b : Laurent A) (k : ℕ) : Laurent A := b * ∑ i ∈ Finset.range k, (1-a*b)^i

private theorem geom_left {R : Type*} [Ring R] (x : R) (k : ℕ) :
    (1-x) * (∑ i ∈ Finset.range k, x^i) = 1-x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ']
    noncomm_ring

private theorem intertwine (a b : Laurent A) (k : ℕ) : b*(1-a*b)^k = (1-b*a)^k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc]
    rw [show b*(1-a*b)=(1-b*a)*b by noncomm_ring, ← mul_assoc]

theorem newton_left (a b : Laurent A) (k : ℕ) : a*newtonInverse a b k = 1-(1-a*b)^k := by
  unfold newtonInverse
  rw [← mul_assoc]
  exact (congrArg (fun t => t * ∑ i ∈ Finset.range k, (1-a*b)^i)
    (sub_sub_cancel 1 (a*b)).symm).trans (geom_left (1-a*b) k)

theorem newton_right (a b : Laurent A) (k : ℕ) : newtonInverse a b k*a = 1-(1-b*a)^k := by
  induction k with
  | zero => simp [newtonInverse]
  | succ k ih =>
    rw [newtonInverse,Finset.sum_range_succ,mul_add,add_mul,← newtonInverse,ih,intertwine,mul_assoc,pow_succ]
    noncomm_ring

theorem norm_newton_left (a b : Laurent A) (k : ℕ) :
    ‖a*newtonInverse a b k-1‖ = ‖(1-a*b)^k‖ := by
  rw [newton_left,show 1-(1-a*b)^k-1 = -((1-a*b)^k) by abel,norm_neg]

theorem norm_newton_right (a b : Laurent A) (k : ℕ) :
    ‖newtonInverse a b k*a-1‖ = ‖(1-b*a)^k‖ := by
  rw [newton_right,show 1-(1-b*a)^k-1 = -((1-b*a)^k) by abel,norm_neg]

theorem newton_eq_of_mul_eq_one {a b : Laurent A} (hab : a*b=1) {k : ℕ} (hk : 0<k) :
    newtonInverse a b k = b := by
  unfold newtonInverse
  rw [hab,sub_self,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; exact zero_pow hi
  · simp [hk]

theorem radius_newton {a b : Laurent A} {r s : ℕ} (ha : radius a r) (hb : radius b s) (k : ℕ) :
    radius (newtonInverse a b k) (s+(r+s)*k) := by
  unfold newtonInverse
  apply radius_mul hb
  apply radius_finset_sum
  intro i hi
  have hr : radius (1-a*b) (r+s) := by
    simpa using radius_sub (radius_one (A := A)) (radius_mul ha hb)
  exact radius_of_le (radius_pow hr i) (Nat.mul_le_mul_left _ (Finset.mem_range.mp hi).le)

theorem continuous_newton {Z : Type*} [TopologicalSpace Z] {a b : Z → Laurent A}
    (ha : Continuous a) (hb : Continuous b) (k : ℕ) :
    Continuous fun z => newtonInverse (a z) (b z) k := by
  exact hb.mul (continuous_finsetSum _ fun i _ => ((continuous_const (y := (1 : Laurent A))).sub (ha.mul hb)).pow i)

theorem norm_newton_le {a b : Laurent A} {M : ℝ} (hM : ‖b‖ ≤ M)
    (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (hsum : Summable C)
    (hpow : ∀ i, ‖(1-a*b)^i‖ ≤ C i) (k : ℕ) :
    ‖newtonInverse a b k‖ ≤ M*∑' i, C i := by
  unfold newtonInverse
  have hsum' : ‖∑ i ∈ Finset.range k, (1-a*b)^i‖ ≤ ∑' i, C i :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hpow i).trans
      (hsum.sum_le_tsum _ fun i _ => hC i))
  exact (norm_mul_le _ _).trans (mul_le_mul hM hsum' (norm_nonneg _) ((norm_nonneg _).trans hM))

theorem exists_newton_residual {Z : Type*} (a b : Z → Laurent A)
    (C : ℕ → ℝ) (hsum : Summable C)
    (hL : ∀ i z, ‖(1-a z*b z)^i‖ ≤ C i) (hR : ∀ i z, ‖(1-b z*a z)^i‖ ≤ C i)
    {ε : ℝ} (hε : 0<ε) :
    ∃ k, 0<k ∧ (∀ z, ‖a z*newtonInverse (a z) (b z) k-1‖ ≤ ε) ∧
      ∀ z, ‖newtonInverse (a z) (b z) k*a z-1‖ ≤ ε := by
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually_lt_const hε)
  refine ⟨k+1,Nat.zero_lt_succ _,?_,?_⟩
  · intro z; rw [norm_newton_left]; exact (hL _ z).trans (hk (k+1) (by omega)).le
  · intro z; rw [norm_newton_right]; exact (hR _ z).trans (hk (k+1) (by omega)).le

end Newton

section FourierEstimates

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

open scoped Classical

def powerBound (A : Type*) [NormedRing A] (r : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  max 1 ‖(1 : Laurent A)‖ * (2 * (r : ℝ) * k + 1) * δ^k

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem powerBound_nonneg (r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ powerBound A r δ k := by
  unfold powerBound
  positivity

omit [NormedAlgebra ℂ A] in
theorem summable_powerBound (r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    Summable (powerBound A r δ) := by
  have hg := summable_geometric_of_lt_one hδ hδ'
  have hn : Summable (fun k : ℕ => (k : ℝ)*δ^k) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := δ) (by rwa [Real.norm_of_nonneg hδ]))
  have hs := (hn.mul_left (2*(r : ℝ))).add hg
  refine (hs.mul_left (max 1 ‖(1 : Laurent A)‖)).congr fun k => ?_
  unfold powerBound
  ring

theorem norm_pow_le_powerBound {a : Laurent A} {r : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hr : radius a r) (h : ‖evalLaurent a‖ ≤ δ) (k : ℕ) :
    ‖a^k‖ ≤ powerBound A r δ k := by
  cases k with
  | zero => simp [powerBound]
  | succ k =>
    have hp : ‖evalLaurent (a^(k+1))‖ ≤ δ^(k+1) := by
      rw [evalLaurent_pow]
      exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
    have hb := norm_le_of_radius_eval (a^(k+1)) (radius_pow hr (k+1))
    have hm : (1:ℝ) ≤ max 1 ‖(1 : Laurent A)‖ := le_max_left _ _
    have hc : 2 * ((r*(k+1) : ℕ) : ℝ)+1 = 2*(r:ℝ)*((k:ℝ)+1)+1 := by
      push_cast
      ring
    rw [hc] at hb
    have hnonneg : 0 ≤ (2*(r:ℝ)*((k:ℝ)+1)+1)*δ^(k+1) := by positivity
    unfold powerBound
    push_cast
    calc
      _ ≤ (2*(r:ℝ)*((k:ℝ)+1)+1)*δ^(k+1) :=
        hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))
      _ ≤ max 1 ‖(1 : Laurent A)‖ * (2*(r:ℝ)*((k:ℝ)+1)+1)*δ^(k+1) := by
        rw [mul_assoc]
        simpa only [mul_assoc] using (le_mul_of_one_le_left hnonneg hm)

theorem exists_newtonUniform {Z : Type*} [TopologicalSpace Z] {a b : Z → Laurent A}
    (ha : Continuous a) (hb : Continuous b) (r : ℕ) (hra : ∀ z, radius (a z) r)
    (hrb : ∀ z, radius (b z) r) {δ M₀ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (hM₀ : 0 ≤ M₀)
    (hna : ∀ z, ‖a z‖ ≤ M₀) (hnb : ∀ z, ‖b z‖ ≤ M₀)
    (hL : ∀ z, ‖evalLaurent (1-a z*b z)‖ ≤ δ)
    (hR : ∀ z, ‖evalLaurent (1-b z*a z)‖ ≤ δ) :
    ∃ (R k : ℕ) (M ε : ℝ), 0<k ∧ 0 ≤ M ∧ 0 ≤ ε ∧ ε*errorFactor M < 1/2 ∧
      Continuous (fun z => newtonInverse (a z) (b z) k) ∧
      (∀ z, radius (a z) R) ∧ (∀ z, radius (newtonInverse (a z) (b z) k) R) ∧
      (∀ z, ‖a z‖ ≤ M) ∧ (∀ z, ‖newtonInverse (a z) (b z) k‖ ≤ M) ∧
      (∀ z, ‖a z*newtonInverse (a z) (b z) k-1‖ ≤ ε) ∧
      (∀ z, ‖newtonInverse (a z) (b z) k*a z-1‖ ≤ ε) := by
  let C := powerBound A (r+r) δ
  have hC (i) : 0 ≤ C i := powerBound_nonneg _ hδ _
  have hs : Summable C := summable_powerBound _ hδ hδ'
  have hPL (i z) : ‖(1-a z*b z)^i‖ ≤ C i :=
    norm_pow_le_powerBound hδ (by simpa using radius_sub (radius_one (A := A)) (radius_mul (hra z) (hrb z))) (hL z) i
  have hPR (i z) : ‖(1-b z*a z)^i‖ ≤ C i :=
    norm_pow_le_powerBound hδ (by simpa using radius_sub (radius_one (A := A)) (radius_mul (hrb z) (hra z))) (hR z) i
  let M := max M₀ (M₀*∑' i, C i)
  have hM : 0 ≤ M := hM₀.trans (le_max_left _ _)
  have hfactor : 0 ≤ errorFactor M := by unfold errorFactor; positivity
  let ε := 1/(4*(errorFactor M+1))
  have hε : 0 < ε := by positivity
  obtain ⟨k,hk,hkL,hkR⟩ := exists_newton_residual a b C hs hPL hPR hε
  let R := r+(r+r)*k
  refine ⟨R,k,M,ε,hk,hM,hε.le,?_,continuous_newton ha hb k,
    fun z => radius_of_le (hra z) (Nat.le_add_right _ _),
    fun z => radius_newton (hra z) (hrb z) k,
    fun z => (hna z).trans (le_max_left _ _),
    fun z => (norm_newton_le (hnb z) C hC hs (fun i => hPL i z) k).trans (le_max_right _ _),hkL,hkR⟩
  dsimp [ε]
  have hd : 0 < 4*(errorFactor M+1) := by positivity
  field_simp [hd.ne']
  linarith

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem norm_approxInverse_defect {f g a b : C(LoopCircle,A)} {N η : ℝ}
    (hfg : f*g=1) (hN : 0≤N) (hη : 0≤η) (hη₁ : η≤1)
    (hf : ‖f‖≤N) (hg : ‖g‖≤N) (ha : ‖a-f‖≤η) (hb : ‖b-g‖≤η) :
    ‖1-a*b‖ ≤ (2*N+1)*η := by
  have hbn : ‖b‖≤N+1 := by
    calc
      ‖b‖ = ‖(b-g)+g‖ := by rw [sub_add_cancel]
      _ ≤ ‖b-g‖+‖g‖ := norm_add_le _ _
      _ ≤ N+1 := by linarith
  have hfa : ‖f-a‖ ≤ η := by rwa [← norm_neg, neg_sub]
  have he : 1-a*b = (f-a)*b+f*(g-b) := by
    rw [sub_mul,mul_sub,hfg]
    abel
  rw [he]
  have hgb : ‖g-b‖ ≤ η := by rwa [← norm_neg, neg_sub]
  have h₁ := (norm_mul_le (f-a) b).trans (mul_le_mul hfa hbn (norm_nonneg _) hη)
  have h₂ := (norm_mul_le f (g-b)).trans (mul_le_mul hf hgb (norm_nonneg _) hN)
  exact (norm_add_le _ _).trans (by linarith)

theorem exists_newtonOfSupApprox {Z : Type*} [TopologicalSpace Z] {a b : Z → Laurent A}
    {f g : Z → C(LoopCircle,A)} (ha : Continuous a) (hb : Continuous b)
    (r : ℕ) (hra : ∀ z, radius (a z) r) (hrb : ∀ z, radius (b z) r)
    {N : ℝ} (hN : 0≤N) (hf : ∀ z, ‖f z‖≤N) (hg : ∀ z, ‖g z‖≤N)
    (hfg : ∀ z, f z*g z=1) (hgf : ∀ z, g z*f z=1)
    (hac : ∀ z, ‖evalLaurent (a z)-f z‖ ≤ 1/(8*(N+1)))
    (hbc : ∀ z, ‖evalLaurent (b z)-g z‖ ≤ 1/(8*(N+1))) :
    ∃ (R k : ℕ) (M ε : ℝ), 0<k ∧ 0 ≤ M ∧ 0 ≤ ε ∧ ε*errorFactor M < 1/2 ∧
      Continuous (fun z => newtonInverse (a z) (b z) k) ∧
      (∀ z, radius (a z) R) ∧ (∀ z, radius (newtonInverse (a z) (b z) k) R) ∧
      (∀ z, ‖a z‖ ≤ M) ∧ (∀ z, ‖newtonInverse (a z) (b z) k‖ ≤ M) ∧
      (∀ z, ‖a z*newtonInverse (a z) (b z) k-1‖ ≤ ε) ∧
      (∀ z, ‖newtonInverse (a z) (b z) k*a z-1‖ ≤ ε) := by
  let η := 1/(8*(N+1))
  have hη : 0≤η := by positivity
  have hden : 0<8*(N+1) := by positivity
  have hη₁ : η≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have heval (c : Laurent A) (u : C(LoopCircle,A)) (hu : ‖u‖≤N)
      (hc : ‖evalLaurent c-u‖≤η) : ‖evalLaurent c‖≤N+1 := by
    calc
      ‖evalLaurent c‖ = ‖(evalLaurent c-u)+u‖ := by rw [sub_add_cancel]
      _ ≤ ‖evalLaurent c-u‖+‖u‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  let M := (2*(r:ℝ)+1)*(N+1)
  have hM : 0≤M := by positivity
  have hna (z) : ‖a z‖≤M := (norm_le_of_radius_eval _ (hra z)).trans
    (mul_le_mul_of_nonneg_left (heval _ _ (hf z) (hac z)) (by positivity))
  have hnb (z) : ‖b z‖≤M := (norm_le_of_radius_eval _ (hrb z)).trans
    (mul_le_mul_of_nonneg_left (heval _ _ (hg z) (hbc z)) (by positivity))
  have hηδ : (2*N+1)*η≤1/2 := by
    dsimp [η]
    field_simp [hden.ne']
    linarith
  have hL (z) : ‖evalLaurent (1-a z*b z)‖≤1/2 := by
    rw [evalLaurent_sub, evalLaurent_one, evalLaurent_mul]
    exact (norm_approxInverse_defect (hfg z) hN hη hη₁ (hf z) (hg z) (hac z) (hbc z)).trans hηδ
  have hR (z) : ‖evalLaurent (1-b z*a z)‖≤1/2 := by
    rw [evalLaurent_sub, evalLaurent_one, evalLaurent_mul]
    exact (norm_approxInverse_defect (hgf z) hN hη hη₁ (hg z) (hf z) (hbc z) (hac z)).trans hηδ
  exact exists_newtonUniform ha hb r hra hrb (by norm_num) (by norm_num) hM hna hnb hL hR

theorem exists_relative_laurentInverseApprox {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f g : I×X → C(LoopCircle,A)} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ w, f w*g w=1) (hgf : ∀ w, g w*f w=1)
    {a₀ a₁ b₀ b₁ : X → Laurent A}
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (hb₀ : Continuous b₀) (hb₁ : Continuous b₁)
    (r₀ : ℕ) (hra₀ : ∀ x, radius (a₀ x) r₀) (hra₁ : ∀ x, radius (a₁ x) r₀)
    (hrb₀ : ∀ x, radius (b₀ x) r₀) (hrb₁ : ∀ x, radius (b₁ x) r₀)
    (hf₀ : ∀ x, f (0,x)=evalLaurent (a₀ x)) (hf₁ : ∀ x, f (1,x)=evalLaurent (a₁ x))
    (hg₀ : ∀ x, g (0,x)=evalLaurent (b₀ x)) (hg₁ : ∀ x, g (1,x)=evalLaurent (b₁ x)) :
    ∃ (R : ℕ) (M ε : ℝ) (a b : I×X → Laurent A), 0≤M ∧ 0≤ε ∧ ε*errorFactor M<1/2 ∧
      Continuous a ∧ Continuous b ∧ (∀ w, radius (a w) R) ∧ (∀ w, radius (b w) R) ∧
      (∀ w, ‖a w‖≤M) ∧ (∀ w, ‖b w‖≤M) ∧ (∀ w, ‖a w*b w-1‖≤ε) ∧
      (∀ w, ‖b w*a w-1‖≤ε) ∧ (∀ x, a (0,x)=a₀ x) ∧ (∀ x, a (1,x)=a₁ x) ∧
      (∀ x, b (0,x)=b₀ x) ∧ (∀ x, b (1,x)=b₁ x) ∧
      (∀ x y, (∀ s : I, f (s,x)=f (s,y)) → (∀ s : I, g (s,x)=g (s,y)) →
        ∀ s : I, a (s,x)=a (s,y) ∧ b (s,x)=b (s,y)) := by
  obtain ⟨Nf,hNf⟩ := (isCompact_range hf).isBounded.exists_norm_le
  obtain ⟨Ng,hNg⟩ := (isCompact_range hg).isBounded.exists_norm_le
  let N := max (max Nf Ng) 0
  have hN : 0≤N := le_max_right _ _
  have hfn (w) : ‖f w‖≤N := (hNf _ ⟨w,rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgn (w) : ‖g w‖≤N := (hNg _ ⟨w,rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hη : 0<1/(8*(N+1)) := by positivity
  obtain ⟨r,a,ha,hra,hac,ha0,ha1,harel⟩ :=
    exists_relative_laurentApprox hf ha₀ ha₁ r₀ hra₀ hra₁ hf₀ hf₁ hη
  obtain ⟨s,b,hb,hrb,hbc,hb0,hb1,hbrel⟩ :=
    exists_relative_laurentApprox hg hb₀ hb₁ r₀ hrb₀ hrb₁ hg₀ hg₁ hη
  let R₀ := max r s
  obtain ⟨R,k,M,ε,hk,hM,hε,hfactor,hcont,hRa,hRb,hMa,hMb,hL,hR⟩ :=
    exists_newtonOfSupApprox ha hb R₀
      (fun w => radius_of_le (hra w) (le_max_left _ _))
      (fun w => radius_of_le (hrb w) (le_max_right _ _))
      hN hfn hgn hfg hgf (fun w => (hac w).le) (fun w => (hbc w).le)
  let b' := fun w => newtonInverse (a w) (b w) k
  have hab₀ (x) : a₀ x*b₀ x=1 := by
    apply evalLaurent_injective
    rw [evalLaurent_mul, ←hf₀ x, ←hg₀ x, hfg (0,x), evalLaurent_one]
  have hab₁ (x) : a₁ x*b₁ x=1 := by
    apply evalLaurent_injective
    rw [evalLaurent_mul, ←hf₁ x, ←hg₁ x, hfg (1,x), evalLaurent_one]
  refine ⟨R,M,ε,a,b',hM,hε,hfactor,ha,hcont,hRa,hRb,hMa,hMb,hL,hR,ha0,ha1,?_,?_,?_⟩
  · intro x
    change newtonInverse (a (0,x)) (b (0,x)) k=b₀ x
    rw [ha0,hb0,newton_eq_of_mul_eq_one (hab₀ x) hk]
  · intro x
    change newtonInverse (a (1,x)) (b (1,x)) k=b₁ x
    rw [ha1,hb1,newton_eq_of_mul_eq_one (hab₁ x) hk]
  · intro x y hxf hxg t
    have haeq := harel x y hxf t
    have hbeq := hbrel x y hxg t
    exact ⟨haeq,by dsimp [b']; rw [haeq,hbeq]⟩

end FourierEstimates

section RealNewton

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
open Bost.KTheory

theorem complexifyLaurent_newton (a b : Laurent E) (k : ℕ) :
    complexifyLaurent (newtonInverse a b k) = newtonInverse (complexifyLaurent a) (complexifyLaurent b) k := by
  simp [newtonInverse, map_mul, map_sum, map_pow, map_sub]

theorem exists_relative_real_laurentInverseApprox {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f g : I×X → C(LoopCircle,Cplx E)} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ w, f w*g w=1) (hgf : ∀ w, g w*f w=1)
    (hfreal : ∀ w t, cplxConjugation (f w (-t)) = f w t)
    (hgreal : ∀ w t, cplxConjugation (g w (-t)) = g w t)
    {a₀ a₁ b₀ b₁ : X → Laurent E}
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (hb₀ : Continuous b₀) (hb₁ : Continuous b₁)
    (r₀ : ℕ) (hra₀ : ∀ x, radius (a₀ x) r₀) (hra₁ : ∀ x, radius (a₁ x) r₀)
    (hrb₀ : ∀ x, radius (b₀ x) r₀) (hrb₁ : ∀ x, radius (b₁ x) r₀)
    (hf₀ : ∀ x, f (0,x)=evalLaurent (complexifyLaurent (a₀ x)))
    (hf₁ : ∀ x, f (1,x)=evalLaurent (complexifyLaurent (a₁ x)))
    (hg₀ : ∀ x, g (0,x)=evalLaurent (complexifyLaurent (b₀ x)))
    (hg₁ : ∀ x, g (1,x)=evalLaurent (complexifyLaurent (b₁ x))) :
    ∃ (R : ℕ) (M ε : ℝ) (a b : I×X → Laurent E), 0≤M ∧ 0≤ε ∧ ε*errorFactor M<1/2 ∧
      Continuous a ∧ Continuous b ∧ (∀ w, radius (a w) R) ∧ (∀ w, radius (b w) R) ∧
      (∀ w, ‖a w‖≤M) ∧ (∀ w, ‖b w‖≤M) ∧ (∀ w, ‖a w*b w-1‖≤ε) ∧
      (∀ w, ‖b w*a w-1‖≤ε) ∧ (∀ x, a (0,x)=a₀ x) ∧ (∀ x, a (1,x)=a₁ x) ∧
      (∀ x, b (0,x)=b₀ x) ∧ (∀ x, b (1,x)=b₁ x) ∧
      (∀ x y, (∀ s : I, f (s,x)=f (s,y)) → (∀ s : I, g (s,x)=g (s,y)) →
        ∀ s : I, a (s,x)=a (s,y) ∧ b (s,x)=b (s,y)) := by
  obtain ⟨Nf,hNf⟩ := (isCompact_range hf).isBounded.exists_norm_le
  obtain ⟨Ng,hNg⟩ := (isCompact_range hg).isBounded.exists_norm_le
  let N := max (max Nf Ng) 0
  have hN : 0≤N := le_max_right _ _
  have hfn (w) : ‖f w‖≤N := (hNf _ ⟨w,rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgn (w) : ‖g w‖≤N := (hNg _ ⟨w,rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hη : 0<1/(8*(N+1)) := by positivity
  obtain ⟨r,a,ha,hra,himA,hac,ha0,ha1,harel⟩ :=
    exists_relative_real_laurentApprox hf hfreal (continuous_complexifyLaurent.comp ha₀)
      (continuous_complexifyLaurent.comp ha₁) r₀ (fun x => radius_complexifyLaurent (hra₀ x))
      (fun x => radius_complexifyLaurent (hra₁ x)) (fun _ _ => rfl) (fun _ _ => rfl) hf₀ hf₁ hη
  obtain ⟨s,b,hb,hrb,himB,hbc,hb0,hb1,hbrel⟩ :=
    exists_relative_real_laurentApprox hg hgreal (continuous_complexifyLaurent.comp hb₀)
      (continuous_complexifyLaurent.comp hb₁) r₀ (fun x => radius_complexifyLaurent (hrb₀ x))
      (fun x => radius_complexifyLaurent (hrb₁ x)) (fun _ _ => rfl) (fun _ _ => rfl) hg₀ hg₁ hη
  let R₀ := max r s
  obtain ⟨R,k,M,ε,hk,hM,hε,hfactor,hcont,hRa,hRb,hMa,hMb,hL,hR⟩ :=
    exists_newtonOfSupApprox ha hb R₀
      (fun w => radius_of_le (hra w) (le_max_left _ _))
      (fun w => radius_of_le (hrb w) (le_max_right _ _))
      hN hfn hgn hfg hgf (fun w => (hac w).le) (fun w => (hbc w).le)
  let u := fun w => realPartLaurent (a w)
  let v := fun w => newtonInverse (u w) (realPartLaurent (b w)) k
  have hu (w) : complexifyLaurent (u w)=a w := complexifyLaurent_realPartLaurent _ (himA w)
  have hv (w) : complexifyLaurent (v w)=newtonInverse (a w) (b w) k := by
    change complexifyLaurent (newtonInverse (u w) (realPartLaurent (b w)) k)=_
    rw [complexifyLaurent_newton,hu,complexifyLaurent_realPartLaurent _ (himB w)]
  have hab₀ (x) : a₀ x*b₀ x=1 := by
    apply complexifyLaurent_injective
    apply evalLaurent_injective
    rw [map_mul,map_one,evalLaurent_mul, ←hf₀ x, ←hg₀ x, hfg (0,x), evalLaurent_one]
  have hab₁ (x) : a₁ x*b₁ x=1 := by
    apply complexifyLaurent_injective
    apply evalLaurent_injective
    rw [map_mul,map_one,evalLaurent_mul, ←hf₁ x, ←hg₁ x, hfg (1,x), evalLaurent_one]
  have hu0 (x) : u (0,x)=a₀ x := by
    change realPartLaurent (a (0,x))=_
    rw [ha0,Function.comp_apply,realPartLaurent_complexifyLaurent]
  have hu1 (x) : u (1,x)=a₁ x := by
    change realPartLaurent (a (1,x))=_
    rw [ha1,Function.comp_apply,realPartLaurent_complexifyLaurent]
  have hucont : Continuous u := continuous_realPartLaurent.comp ha
  have hvcont : Continuous v := continuous_newton hucont (continuous_realPartLaurent.comp hb) k
  refine ⟨R,M,ε,u,v,hM,hε,hfactor,hucont,hvcont,fun w => radius_realPartLaurent (hRa w),?_,?_,?_,?_,?_,hu0,hu1,?_,?_,?_⟩
  · intro w
    have hv' := radius_realPartLaurent (hRb w)
    rw [← hv, realPartLaurent_complexifyLaurent] at hv'
    exact hv'
  · intro w
    exact (norm_realPartLaurent_le (a w)).trans (hMa w)
  · intro w
    have h := norm_le_complexifyLaurent (v w)
    rw [hv] at h
    exact h.trans (hMb w)
  · intro w
    have h := norm_le_complexifyLaurent (u w*v w-1)
    rw [map_sub,map_mul,map_one,hu,hv] at h
    exact h.trans (hL w)
  · intro w
    have h := norm_le_complexifyLaurent (v w*u w-1)
    rw [map_sub,map_mul,map_one,hu,hv] at h
    exact h.trans (hR w)
  · intro x
    change newtonInverse (u (0,x)) (realPartLaurent (b (0,x))) k=b₀ x
    rw [hu0,hb0,Function.comp_apply,realPartLaurent_complexifyLaurent,newton_eq_of_mul_eq_one (hab₀ x) hk]
  · intro x
    change newtonInverse (u (1,x)) (realPartLaurent (b (1,x))) k=b₁ x
    rw [hu1,hb1,Function.comp_apply,realPartLaurent_complexifyLaurent,newton_eq_of_mul_eq_one (hab₁ x) hk]
  · intro x y hxf hxg t
    have haeq := congrArg realPartLaurent (harel x y hxf t)
    have hbeq := congrArg realPartLaurent (hbrel x y hxg t)
    change u (t,x)=u (t,y) at haeq
    exact ⟨haeq,by dsimp [v]; rw [haeq,hbeq]⟩

end RealNewton

end Bost.KTheory.Toeplitz
