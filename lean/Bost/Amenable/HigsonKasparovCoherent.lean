module

public import Bost.Amenable.HigsonKasparovBottDirac
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem bosonForm_const (n : ℕ) (a b : H) :
    bosonForm (fun _ : Fin n => a) (fun _ => b)=n.factorial*⟪a,b⟫_ℝ^n := by
  have h (σ : Equiv.Perm (Fin n)) :
      ∏ i,pairing (fun _ : Fin n => a) (fun _ => b) (σ i) i=⟪a,b⟫_ℝ^n := by
    change ∏ _ : Fin n,⟪a,b⟫_ℝ=_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [bosonForm,Matrix.permanent]
  simp only [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

def coherentCoefficient (n : ℕ) : ℝ := ((n.factorial:ℝ)*Real.sqrt 2^n)⁻¹

theorem coherentCoefficient_pos (n : ℕ) : 0<coherentCoefficient n := by
  have : 0<Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  unfold coherentCoefficient
  have := n.factorial_pos
  positivity

def coherentTerm {l : ℕ} (a : H) (v : Fin l → H) (n : ℕ) : Fock H :=
  (coherentCoefficient n : ℂ) • monomial (fun _ : Fin n => a) v

theorem inner_coherentTerm {l : ℕ} (a b : H) (v w : Fin l → H) (n : ℕ) :
    ⟪coherentTerm a v n,coherentTerm b w n⟫_ℂ=
      (((⟪a,b⟫_ℝ/2)^n/n.factorial*fermionForm v w : ℝ) : ℂ) := by
  have h2 : Real.sqrt 2^n*Real.sqrt 2^n=2^n := by
    rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
  have hf : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hr : coherentCoefficient n*coherentCoefficient n*(n.factorial*⟪a,b⟫_ℝ^n*fermionForm v w)=
      (⟪a,b⟫_ℝ/2)^n/n.factorial*fermionForm v w := by
    have hs : (Real.sqrt 2)^n ≠ 0 := pow_ne_zero _ (Real.sqrt_ne_zero'.mpr two_pos)
    unfold coherentCoefficient
    rw [div_pow,← h2]
    field_simp
  rw [coherentTerm,coherentTerm,inner_smul_left,inner_smul_right,inner_monomial,bosonForm_const,
    Complex.conj_ofReal,← hr]
  push_cast
  ring

theorem inner_coherentTerm_ne {l k : ℕ} (a b : H) (v : Fin l → H) (w : Fin k → H) {n m : ℕ}
    (h : ¬(m=n ∧ k=l)) : ⟪coherentTerm a v n,coherentTerm b w m⟫_ℂ=0 := by
  rw [coherentTerm,coherentTerm,inner_smul_left,inner_smul_right,inner_monomial_ne _ _ _ _ h,
    mul_zero,mul_zero]

theorem summable_norm_coherentTerm {l : ℕ} (a : H) (v : Fin l → H) :
    Summable fun n => ‖coherentTerm a v n‖ := by
  let y : ℝ := ‖a‖/Real.sqrt 2
  let C : ℝ := Real.sqrt (Real.exp (4*y^2)*|fermionForm v v|)
  refine Summable.of_nonneg_of_le (f:=fun n => C*(1/2:ℝ)^n) (fun _ => norm_nonneg _)
    (fun n => ?_) (summable_geometric_two.mul_left C)
  have hn : ‖coherentTerm a v n‖^2=y^(2*n)/n.factorial*fermionForm v v := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),inner_coherentTerm]
    change (((⟪a,a⟫_ℝ/2)^n/n.factorial*fermionForm v v : ℝ) : ℂ).re=_
    rw [Complex.ofReal_re,real_inner_self_eq_norm_sq,pow_mul,div_pow ‖a‖,
      Real.sq_sqrt zero_le_two]
  have hb : y^(2*n)/n.factorial ≤ Real.exp (4*y^2)*(1/4:ℝ)^n := by
    have h := Real.pow_div_factorial_le_exp (4*y^2) (by positivity) n
    have he : y^(2*n)/n.factorial=(4*y^2)^n/n.factorial*(1/4:ℝ)^n := by
      have h₄ : (4*y^2)^n*(1/4:ℝ)^n=y^(2*n) := by
        rw [← mul_pow,pow_mul]
        congr 1
        ring
      rw [div_mul_eq_mul_div,h₄]
    rw [he]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hn,mul_pow,show C^2=Real.exp (4*y^2)*|fermionForm v v| from
    Real.sq_sqrt (by positivity),← pow_mul,mul_comm n 2,pow_mul (1/2:ℝ),
    show (1/2:ℝ)^2=1/4 by norm_num]
  calc
    _ ≤ y^(2*n)/n.factorial*|fermionForm v v| :=
      mul_le_mul_of_nonneg_left (le_abs_self _)
        (div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))
    _ ≤ Real.exp (4*y^2)*(1/4:ℝ)^n*|fermionForm v v| :=
      mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = _ := by ring

theorem summable_coherentTerm {l : ℕ} (a : H) (v : Fin l → H) : Summable (coherentTerm a v) :=
  Summable.of_norm (summable_norm_coherentTerm a v)

def coherent {l : ℕ} (a : H) (v : Fin l → H) : Fock H :=
  (Real.exp (-(‖a‖^2/4)) : ℂ) • ∑' n,coherentTerm a v n

theorem inner_coherentSum {l k : ℕ} (a b : H) (v : Fin l → H) (w : Fin k → H) (n : ℕ) :
    ⟪coherentTerm a v n,∑' m,coherentTerm b w m⟫_ℂ=⟪coherentTerm a v n,coherentTerm b w n⟫_ℂ := by
  change innerSL ℂ (coherentTerm a v n) (∑' m,coherentTerm b w m)=_
  rw [(innerSL ℂ (coherentTerm a v n)).map_tsum (summable_coherentTerm b w),tsum_eq_single n]
  · rfl
  · exact fun m hm => inner_coherentTerm_ne a b v w fun h => hm h.1

theorem inner_coherent {l : ℕ} (a b : H) (v w : Fin l → H) :
    ⟪coherent a v,coherent b w⟫_ℂ=((Real.exp (-(‖a-b‖^2/4))*fermionForm v w : ℝ) : ℂ) := by
  have h₁ : ⟪∑' n,coherentTerm a v n,∑' n,coherentTerm b w n⟫_ℂ=
      ((Real.exp (⟪a,b⟫_ℝ/2)*fermionForm v w : ℝ) : ℂ) := by
    have h₂ : HasSum (fun n => ⟪coherentTerm a v n,∑' m,coherentTerm b w m⟫_ℂ)
        ⟪∑' n,coherentTerm a v n,∑' m,coherentTerm b w m⟫_ℂ := by
      have h := (summable_coherentTerm a v).hasSum
      have h' := h.mapL ((innerSL ℂ (∑' m,coherentTerm b w m)))
      have h'' := h'.star
      simpa only [innerSL_apply_apply,RCLike.star_def,inner_conj_symm] using h''
    have h₃ : HasSum (fun n => (((⟪a,b⟫_ℝ/2)^n/n.factorial*fermionForm v w : ℝ) : ℂ))
        ((Real.exp (⟪a,b⟫_ℝ/2)*fermionForm v w : ℝ) : ℂ) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (⟪a,b⟫_ℝ/2)
      rw [← Real.exp_eq_exp_ℝ] at h
      exact (h.mul_right (fermionForm v w)).mapL Complex.ofRealCLM
    refine h₂.unique (h₃.congr_fun fun n => ?_)
    rw [inner_coherentSum,inner_coherentTerm]
  rw [coherent,coherent,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h₁,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← mul_assoc,← mul_assoc,← Real.exp_add,
    ← Real.exp_add,norm_sub_pow_two_real]
  congr 3
  ring_nf

theorem inner_coherent_ne {l k : ℕ} (a b : H) (v : Fin l → H) (w : Fin k → H) (h : k ≠ l) :
    ⟪coherent a v,coherent b w⟫_ℂ=0 := by
  have h₁ (n : ℕ) : ⟪coherentTerm a v n,∑' m,coherentTerm b w m⟫_ℂ=0 := by
    rw [inner_coherentSum,inner_coherentTerm_ne a b v w fun e => h e.2]
  have h₂ : ⟪∑' n,coherentTerm a v n,∑' n,coherentTerm b w n⟫_ℂ=0 := by
    have h := (summable_coherentTerm a v).hasSum.mapL ((innerSL ℂ (∑' m,coherentTerm b w m)))
    have h' := h.star
    simp only [innerSL_apply_apply,RCLike.star_def,inner_conj_symm,h₁] at h'
    exact h'.unique hasSum_zero
  rw [coherent,coherent,inner_smul_left,inner_smul_right,h₂,mul_zero,mul_zero]

theorem coefficient_eq_zero_of_hasSum (a : ℕ → ℂ) (ha : Summable fun n => ‖a n‖)
    (h : ∀ t : ℝ,|t| ≤ 1 → HasSum (fun n => (t:ℂ)^n*a n) 0) : ∀ n,a n=0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    let g (t : ℝ) : ℂ := ∑' n,(t:ℂ)^n*a (n+N)
    have hsum : Summable fun n => ‖a (n+N)‖ := (summable_nat_add_iff N).mpr ha
    have hb (n : ℕ) (t : ℝ) (ht : t ∈ Metric.closedBall (0:ℝ) 1) :
        ‖(t:ℂ)^n*a (n+N)‖ ≤ ‖a (n+N)‖ := by
      rw [norm_mul,norm_pow,Complex.norm_real]
      refine mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
      simpa using ht
    have hg : ContinuousOn g (Metric.closedBall (0:ℝ) 1) :=
      continuousOn_tsum (fun n => ((Complex.continuous_ofReal.pow n).mul
        continuous_const).continuousOn) hsum hb
    have hz (t : ℝ) (ht : |t| ≤ 1) (h0 : t ≠ 0) : g t=0 := by
      have h₁ := (hasSum_nat_add_iff' N).mpr (h t ht)
      rw [Finset.sum_eq_zero fun n hn => by rw [ih n (Finset.mem_range.mp hn),mul_zero],
        sub_zero] at h₁
      have h₂ : HasSum (fun n => (t:ℂ)^N*((t:ℂ)^n*a (n+N))) 0 :=
        h₁.congr_fun fun n => by rw [pow_add]; ring
      have h₃ : Summable fun n => (t:ℂ)^n*a (n+N) :=
        Summable.of_norm_bounded hsum fun n => hb n t (by simpa using ht)
      have h₄ := (h₃.hasSum.mul_left ((t:ℂ)^N)).unique h₂
      exact (mul_eq_zero.mp h₄).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h0))
    have h0 : g 0=a N := by
      change ∑' n,((0:ℝ):ℂ)^n*a (n+N)=_
      rw [tsum_eq_single 0 fun n hn => by rw [Complex.ofReal_zero,zero_pow hn,zero_mul],pow_zero,
        one_mul,zero_add]
    have hl : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := by
      have h := (hg.continuousAt (Metric.closedBall_mem_nhds 0 one_pos)).tendsto
      exact h.mono_left nhdsWithin_le_nhds
    have hl' : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0:ℝ) one_pos)]
        with t ht hb
      exact (hz t (by simpa using hb) ht).symm
    rw [← h0]
    exact tendsto_nhds_unique hl hl'

theorem coherentTerm_smul {l : ℕ} (t : ℝ) (a : H) (v : Fin l → H) (n : ℕ) :
    coherentTerm (t • a) v n=(t:ℂ)^n • coherentTerm a v n := by
  have h : monomial (fun _ : Fin n => t • a) v=(t:ℂ)^n • monomial (fun _ : Fin n => a) v := by
    have h := (bosonMap n v).map_smul_univ (fun _ => t) fun _ => a
    change monomial (fun _ : Fin n => t • a) v=(∏ _ : Fin n,t) • monomial (fun _ => a) v at h
    rw [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Complex.ofReal_pow,Complex.coe_smul]
  rw [coherentTerm,coherentTerm,h,smul_comm]

theorem inner_monomial_diagonal_eq_zero {l : ℕ} (ξ : Fock H) (a : H) (v : Fin l → H)
    (h : ∀ t : ℝ,⟪ξ,coherent (t • a) v⟫_ℂ=0) (n : ℕ) :
    ⟪ξ,monomial (fun _ : Fin n => a) v⟫_ℂ=0 := by
  let c (n : ℕ) : ℂ := ⟪ξ,coherentTerm a v n⟫_ℂ
  have hs : Summable fun n => ‖c n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_inner_le_norm _ _)
      (Summable.mul_left ‖ξ‖ ?_)
    exact summable_norm_coherentTerm a v
  have hc (t : ℝ) (_ : |t| ≤ 1) : HasSum (fun n => (t:ℂ)^n*c n) 0 := by
    have h₁ := (summable_coherentTerm (t • a) v).hasSum.mapL (innerSL ℂ ξ)
    have h₂ : ⟪ξ,∑' n,coherentTerm (t • a) v n⟫_ℂ=0 := by
      have h₃ := h t
      rw [coherent,inner_smul_right] at h₃
      exact (mul_eq_zero.mp h₃).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    change HasSum (fun n => ⟪ξ,coherentTerm (t • a) v n⟫_ℂ)
      ⟪ξ,∑' n,coherentTerm (t • a) v n⟫_ℂ at h₁
    rw [h₂] at h₁
    refine h₁.congr_fun fun n => ?_
    rw [coherentTerm_smul,inner_smul_right]
  have h₀ := coefficient_eq_zero_of_hasSum c hs hc n
  change ⟪ξ,(coherentCoefficient n : ℂ) • monomial (fun _ : Fin n => a) v⟫_ℂ=0 at h₀
  rw [inner_smul_right] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left
    (Complex.ofReal_ne_zero.mpr (coherentCoefficient_pos n).ne')

theorem symmetric_multilinear_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin n => H) M)
    (hs : ∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → H),f (u ∘ σ)=f u)
    (hd : ∀ a : H,f (fun _ => a)=0) (u : Fin n → H) : f u=0 := by
  classical
  have h₁ (S : Finset (Fin n)) :
      ∑ r : Fin n → Fin n with ∀ i,r i ∈ S,f (u ∘ r)=0 := by
    have h := f.map_sum_finset (fun _ j => u j) fun _ => S
    rw [hd] at h
    rw [h]
    refine Finset.sum_congr ?_ fun r _ => rfl
    ext r
    simp [Fintype.mem_piFinset]
  have h₂ : ∑ S : Finset (Fin n),(-1:ℤ)^(n-S.card) •
      ∑ r : Fin n → Fin n with ∀ i,r i ∈ S,f (u ∘ r)=
      ∑ r : Fin n → Fin n with Function.Surjective r,f (u ∘ r) := by
    simp only [Finset.sum_filter,Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h₃ : ∑ S : Finset (Fin n),(-1:ℤ)^(n-S.card) •
        (if ∀ i,r i ∈ S then f (u ∘ r) else 0)=
        (∑ S : Finset (Fin n) with Finset.univ.image r ⊆ S,(-1:ℤ)^(n-S.card)) • f (u ∘ r) := by
      rw [Finset.sum_filter,Finset.sum_smul]
      refine Finset.sum_congr rfl fun S _ => ?_
      have he : (∀ i,r i ∈ S) ↔ Finset.univ.image r ⊆ S := by
        simp [Finset.image_subset_iff]
      by_cases h : Finset.univ.image r ⊆ S
      · rw [ite_eq_left (he.mpr h),ite_eq_left h]
      · rw [ite_eq_right (mt he.mp h),ite_eq_right h,smul_zero,zero_smul]
    have h₄ : ∑ S : Finset (Fin n) with Finset.univ.image r ⊆ S,(-1:ℤ)^(n-S.card)=
        if Function.Surjective r then 1 else 0 := by
      have hc : ∑ S : Finset (Fin n) with Finset.univ.image r ⊆ S,(-1:ℤ)^(n-S.card)=
          ∑ T ∈ (Finset.univ.image r)ᶜ.powerset,(-1:ℤ)^T.card := by
        refine Finset.sum_bij' (fun S _ => Sᶜ) (fun T _ => Tᶜ) (fun S hS => ?_) (fun T hT => ?_)
          (fun S _ => compl_compl S) (fun T _ => compl_compl T) fun S _ => ?_
        · rw [Finset.mem_powerset,compl_le_compl_iff_le]
          exact (Finset.mem_filter.mp hS).2
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _,?_⟩
          exact le_compl_comm.mp (Finset.mem_powerset.mp hT)
        · rw [Finset.card_compl,Fintype.card_fin]
      rw [hc,Finset.sum_powerset_neg_one_pow_card]
      have he : (Finset.univ.image r)ᶜ=∅ ↔ Function.Surjective r := by
        rw [Finset.compl_eq_empty_iff,Finset.eq_univ_iff_forall]
        exact forall_congr' fun a => by simp
      exact ite_cond_congr (propext he)
    rw [h₃,h₄]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  have h₃ : ∑ r : Fin n → Fin n with Function.Surjective r,f (u ∘ r)=n.factorial • f u := by
    have h₄ : ∑ r : Fin n → Fin n with Function.Surjective r,f (u ∘ r)=
        ∑ σ : Equiv.Perm (Fin n),f (u ∘ σ) := by
      symm
      refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) (fun σ _ => ?_)
        (fun a _ b _ h => Equiv.coe_fn_injective h) (fun r hr => ?_) fun _ _ => rfl
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _,σ.surjective⟩
      · have h := (Finset.mem_filter.mp hr).2
        exact ⟨Equiv.ofBijective r (Finite.surjective_iff_bijective.mp h),Finset.mem_univ _,rfl⟩
    rw [h₄]
    simp only [hs]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [Finset.sum_eq_zero fun S _ => by rw [h₁ S,smul_zero]] at h₂
  have h₄ := h₂.trans h₃
  have h₅ : (n.factorial : ℝ) • f u=0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact h₄.symm
  exact (smul_eq_zero.mp h₅).resolve_left (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

abbrev CoherentIndex (H : Type*) := H × Σ l : ℕ,Fin l → H

def coherentVector (p : CoherentIndex H) : Fock H := coherent p.1 p.2.2

theorem dense_span_coherentVector :
    Dense (Submodule.span ℂ (range (coherentVector (H:=H))) : Set (Fock H)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro ξ hξ
  have h₀ (l : ℕ) (a : H) (v : Fin l → H) : ⟪ξ,coherent a v⟫_ℂ=0 :=
    inner_eq_zero_symm.mp (Submodule.mem_orthogonal _ _ |>.mp hξ _
      (Submodule.subset_span ⟨(a,⟨l,v⟩),rfl⟩))
  let L : Fock H →ₗ[ℝ] ℂ := (innerSL ℂ ξ).toLinearMap.restrictScalars ℝ
  have h₁ (k l : ℕ) (u : Fin k → H) (v : Fin l → H) : ⟪ξ,monomial u v⟫_ℂ=0 := by
    refine symmetric_multilinear_eq_zero (L.compMultilinearMap (bosonMap k v))
      (fun σ u => ?_) (fun a => ?_) u
    · change L (monomial (u ∘ σ) v)=L (monomial u v)
      rw [monomial_perm]
    · change ⟪ξ,monomial (fun _ : Fin k => a) v⟫_ℂ=0
      exact inner_monomial_diagonal_eq_zero ξ a v (fun t => h₀ l _ v) k
  refine eq_zero_of_inner (dense_span_vector (H:=H)) ?_
  rintro _ ⟨⟨k,l,u,v⟩,rfl⟩
  exact inner_eq_zero_symm.mp (h₁ k l u v)

theorem inner_coherentVector_add (b : H) (p q : CoherentIndex H) :
    ⟪coherentVector (p.1+b,p.2),coherentVector (q.1+b,q.2)⟫_ℂ=
      ⟪coherentVector p,coherentVector q⟫_ℂ := by
  obtain ⟨a,l,v⟩ := p
  obtain ⟨c,k,w⟩ := q
  by_cases h : k=l
  · subst h
    change ⟪coherent (a+b) v,coherent (c+b) w⟫_ℂ=⟪coherent a v,coherent c w⟫_ℂ
    rw [inner_coherent,inner_coherent,add_sub_add_right_eq_sub]
  · change ⟪coherent (a+b) v,coherent (c+b) w⟫_ℂ=⟪coherent a v,coherent c w⟫_ℂ
    rw [inner_coherent_ne _ _ _ _ h,inner_coherent_ne _ _ _ _ h]

def translationIsometry (b : H) : Fock H →ₗᵢ[ℂ] Fock H :=
  gramIsometry (u:=coherentVector) (v:=fun p => coherentVector (p.1+b,p.2))
    dense_span_coherentVector (inner_coherentVector_add b)

theorem translationIsometry_coherent (b a : H) {l : ℕ} (v : Fin l → H) :
    translationIsometry b (coherent a v)=coherent (a+b) v :=
  gramIsometry_apply (u:=coherentVector) (v:=fun p => coherentVector (p.1+b,p.2))
    dense_span_coherentVector (inner_coherentVector_add b) (a,⟨l,v⟩)

theorem coherent_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : Fock H →L[ℂ] F} (h : ∀ (l : ℕ) (a : H) (v : Fin l → H),
      S (coherent a v)=T (coherent a v)) : S=T := by
  refine ContinuousLinearMap.ext_on dense_span_coherentVector ?_
  rintro _ ⟨⟨a,l,v⟩,rfl⟩
  exact h l a v

theorem translationIsometry_comp (b c : H) (ξ : Fock H) :
    translationIsometry b (translationIsometry c ξ)=translationIsometry (c+b) ξ := by
  have h : (translationIsometry b).toContinuousLinearMap.comp
      (translationIsometry c).toContinuousLinearMap=
        (translationIsometry (c+b)).toContinuousLinearMap := by
    refine coherent_ext fun l a v => ?_
    change translationIsometry b (translationIsometry c (coherent a v))=
      translationIsometry (c+b) (coherent a v)
    rw [translationIsometry_coherent,translationIsometry_coherent,translationIsometry_coherent,
      add_assoc]
  exact congrArg (fun T : Fock H →L[ℂ] Fock H => T ξ) h

theorem translationIsometry_zero (ξ : Fock H) : translationIsometry 0 ξ=ξ := by
  have h : (translationIsometry (0:H)).toContinuousLinearMap=ContinuousLinearMap.id ℂ (Fock H) := by
    refine coherent_ext fun l a v => ?_
    change translationIsometry 0 (coherent a v)=coherent a v
    rw [translationIsometry_coherent,add_zero]
  exact congrArg (fun T : Fock H →L[ℂ] Fock H => T ξ) h

def translation (b : H) : Fock H ≃ₗᵢ[ℂ] Fock H where
  __ := (translationIsometry b).toLinearMap
  invFun := translationIsometry (-b)
  left_inv ξ := by
    change translationIsometry (-b) (translationIsometry b ξ)=ξ
    rw [translationIsometry_comp,add_neg_cancel,translationIsometry_zero]
  right_inv ξ := by
    change translationIsometry b (translationIsometry (-b) ξ)=ξ
    rw [translationIsometry_comp,neg_add_cancel,translationIsometry_zero]
  norm_map' := (translationIsometry b).norm_map

theorem translation_coherent (b a : H) {l : ℕ} (v : Fin l → H) :
    translation b (coherent a v)=coherent (a+b) v := translationIsometry_coherent b a v

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

theorem secondQuantization_coherent (U : H →ₗᵢ[ℝ] H') (a : H) {l : ℕ} (v : Fin l → H) :
    secondQuantization U (coherent a v)=coherent (U a) (U ∘ v) := by
  have h (n : ℕ) : secondQuantization U (coherentTerm a v n)=coherentTerm (U a) (U ∘ v) n := by
    rw [coherentTerm,map_smul,secondQuantization_monomial]
    rfl
  have h₁ : secondQuantization U (∑' n,coherentTerm a v n)=∑' n,coherentTerm (U a) (U ∘ v) n := by
    change (secondQuantization U).toContinuousLinearMap (∑' n,coherentTerm a v n)=_
    rw [(secondQuantization U).toContinuousLinearMap.map_tsum (summable_coherentTerm a v)]
    exact tsum_congr h
  rw [coherent,coherent,map_smul,h₁,U.norm_map]

theorem parity_coherent (a : H) {l : ℕ} (v : Fin l → H) :
    parity H (coherent a v)=(-1:ℂ)^l • coherent a v := by
  have h (n : ℕ) : parity H (coherentTerm a v n)=(-1:ℂ)^l • coherentTerm a v n := by
    rw [coherentTerm,map_smul,parity_monomial,smul_comm]
  have h₁ : parity H (∑' n,coherentTerm a v n)=(-1:ℂ)^l • ∑' n,coherentTerm a v n := by
    rw [(parity H).map_tsum (summable_coherentTerm a v),tsum_congr h]
    exact (summable_coherentTerm a v).tsum_const_smul _
  rw [coherent,map_smul,h₁,smul_comm]

theorem translation_parity (b : H) (ξ : Fock H) :
    translation b (parity H ξ)=parity H (translation b ξ) := by
  have h : (translationIsometry b).toContinuousLinearMap.comp (parity H)=
      (parity H).comp (translationIsometry b).toContinuousLinearMap := by
    refine coherent_ext fun l a v => ?_
    change translationIsometry b (parity H (coherent a v))=
      parity H (translationIsometry b (coherent a v))
    rw [parity_coherent,map_smul,translationIsometry_coherent,parity_coherent]
  exact congrArg (fun T : Fock H →L[ℂ] Fock H => T ξ) h

def affineAction (U : H ≃ₗᵢ[ℝ] H) (b : H) : Fock H ≃ₗᵢ[ℂ] Fock H :=
  (secondQuantizationEquiv U).trans (translation b)

theorem affineAction_coherent (U : H ≃ₗᵢ[ℝ] H) (b a : H) {l : ℕ} (v : Fin l → H) :
    affineAction U b (coherent a v)=coherent (U a+b) (U ∘ v) := by
  change translation b (secondQuantization U.toLinearIsometry (coherent a v))=_
  rw [secondQuantization_coherent,translation_coherent]
  rfl

theorem affineAction_mul (U V : H ≃ₗᵢ[ℝ] H) (b c : H) (ξ : Fock H) :
    affineAction U b (affineAction V c ξ)=affineAction (V.trans U) (U c+b) ξ := by
  let f (W : H ≃ₗᵢ[ℝ] H) (d : H) : Fock H →L[ℂ] Fock H :=
    (affineAction W d).toLinearIsometry.toContinuousLinearMap
  have h : (f U b).comp (f V c)=f (V.trans U) (U c+b) := by
    refine coherent_ext fun l a v => ?_
    change affineAction U b (affineAction V c (coherent a v))=
      affineAction (V.trans U) (U c+b) (coherent a v)
    rw [affineAction_coherent,affineAction_coherent,affineAction_coherent,map_add,add_assoc]
    rfl
  exact congrArg (fun T : Fock H →L[ℂ] Fock H => T ξ) h

end FockSpace

end Bost.Amenable.HigsonKasparov
