module

public import Bost.Amenable.HigsonKasparovCalculusModulus
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public noncomputable section

open Set Filter Topology Polynomial

namespace Bost.Amenable.HigsonKasparov

variable {B : Type*} [CStarAlgebra B] {ι : Type*} {l : Filter ι}

theorem aeval_sub_aeval_mem (I : Submodule ℂ B) (hl : ∀ x y : B, y ∈ I → x*y ∈ I)
    (hr : ∀ x y : B, x ∈ I → x*y ∈ I) {a b : B} (h : a-b ∈ I) (p : ℂ[X]) :
    aeval a p-aeval b p ∈ I := by
  have hn (n : ℕ) : a^n-b^n ∈ I := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero,sub_self]
      exact I.zero_mem
    | succ n ih =>
      have he : a^(n+1)-b^(n+1) = a^n*(a-b)+(a^n-b^n)*b := by
        rw [pow_succ,pow_succ,mul_sub,sub_mul,sub_add_sub_cancel]
      rw [he]
      exact I.add_mem (hl _ _ h) (hr _ _ ih)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact I.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial,aeval_monomial,← mul_sub]
    exact hl _ _ (hn n)

theorem cfc_sub_cfc_mem (I : Submodule ℂ B) (hI : IsClosed (I : Set B))
    (hl : ∀ x y : B, y ∈ I → x*y ∈ I) (hr : ∀ x y : B, x ∈ I → x*y ∈ I) {a b : B}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) {R : ℝ} (haR : ‖a‖ ≤ R) (hbR : ‖b‖ ≤ R)
    (h : a-b ∈ I) {g : ℂ → ℂ} (hg : Continuous g) : cfc g a-cfc g b ∈ I := by
  refine hI.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨p,hp⟩ := exists_polynomial_near (fun s : ℝ => g (s:ℂ)) (a:=-R) (b:=R)
    (hg.comp Complex.continuous_ofReal).continuousOn (show 0 < ε/3 by positivity)
  refine ⟨aeval a p-aeval b p,aeval_sub_aeval_mem I hl hr h p,?_⟩
  have h₁ := norm_cfc_sub_aeval_le ha haR hg p (by positivity) hp
  have h₂ := norm_cfc_sub_aeval_le hb hbR hg p (by positivity) hp
  have he : cfc g a-cfc g b-(aeval a p-aeval b p) =
      (cfc g a-aeval a p)-(cfc g b-aeval b p) := by abel
  rw [dist_eq_norm,he]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith

theorem tendsto_cfc_sub_cfc {a b : ι → B} {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, IsSelfAdjoint (a i)) (hb : ∀ i, IsSelfAdjoint (b i)) (haR : ∀ i, ‖a i‖ ≤ R)
    (hbR : ∀ i, ‖b i‖ ≤ R) (h : Tendsto (fun i => a i-b i) l (𝓝 0)) {g : ℂ → ℂ}
    (hg : Continuous g) : Tendsto (fun i => cfc g (a i)-cfc g (b i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hm⟩ := exists_cfc_modulus hg hR (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ] with i hi
  rw [dist_zero_right] at hi ⊢
  exact (hm B _ _ (ha i) (hb i) (haR i) (hbR i) hi.le).trans_lt (half_lt_self hε)

theorem tendsto_of_approximation {x : ι → B}
    (h : ∀ ε > 0, ∃ y : ι → B, Tendsto y l (𝓝 0) ∧ ∀ᶠ i in l, ‖x i-y i‖ ≤ ε) :
    Tendsto x l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := h (ε/3) (by positivity)
  filter_upwards [hxy,Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with i h₁ h₂
  rw [dist_zero_right] at h₂ ⊢
  have h₃ := norm_le_norm_add_norm_sub (y i) (x i)
  rw [norm_sub_rev] at h₃
  linarith

theorem tendsto_zero_mul_of_le {x y : ι → B} {M : ℝ} (hx : ∀ i, ‖x i‖ ≤ M)
    (hy : Tendsto y l (𝓝 0)) : Tendsto (fun i => x i*y i) l (𝓝 0) := by
  have h := hy.norm.const_mul M
  rw [norm_zero,mul_zero] at h
  exact squeeze_zero_norm (fun i => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))) h

theorem tendsto_mul_zero_of_le {x y : ι → B} {M : ℝ} (hx : Tendsto x l (𝓝 0))
    (hy : ∀ i, ‖y i‖ ≤ M) : Tendsto (fun i => x i*y i) l (𝓝 0) := by
  have h := hx.norm.mul_const M
  rw [norm_zero,zero_mul] at h
  exact squeeze_zero_norm (fun i => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _))) h

theorem norm_aeval_le_of_le (R : ℝ) (p : ℂ[X]) :
    ∃ M : ℝ, ∀ a : B, ‖a‖ ≤ R → ‖aeval a p‖ ≤ M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨M,hM⟩ := hp
    obtain ⟨N,hN⟩ := hq
    refine ⟨M+N,fun a ha => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hM a ha) (hN a ha))
  | monomial n c =>
    refine ⟨‖c‖*(‖(1:B)‖+R^n),fun a ha => ?_⟩
    rw [aeval_monomial,← Algebra.smul_def,norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    cases n with
    | zero => rw [pow_zero,pow_zero]; linarith
    | succ n =>
      exact ((norm_pow_le' a n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)).trans
        (le_add_of_nonneg_left (norm_nonneg _))

theorem tendsto_commutator_aeval {a : ι → B} {Q : B} {R : ℝ} (ha : ∀ i, ‖a i‖ ≤ R)
    (h : Tendsto (fun i => a i*Q-Q*a i) l (𝓝 0)) (p : ℂ[X]) :
    Tendsto (fun i => aeval (a i) p*Q-Q*aeval (a i) p) l (𝓝 0) := by
  induction p using Polynomial.induction_on with
  | C c =>
    have he (i : ι) : aeval (a i) (Polynomial.C c)*Q-Q*aeval (a i) (Polynomial.C c) = 0 := by
      rw [aeval_C,Algebra.commutes,sub_self]
    simp only [he]
    exact tendsto_const_nhds
  | add p q hp hq =>
    have h' := hp.add hq
    rw [add_zero] at h'
    refine h'.congr fun i => ?_
    rw [map_add,add_mul,mul_add]
    abel
  | monomial n c ih =>
    obtain ⟨M,hM⟩ := norm_aeval_le_of_le (B:=B) R (Polynomial.C c*X^n)
    have h' := (tendsto_zero_mul_of_le (fun i => hM (a i) (ha i)) h).add
      (tendsto_mul_zero_of_le ih ha)
    rw [add_zero] at h'
    refine h'.congr fun i => ?_
    have e : aeval (a i) (Polynomial.C c*X^(n+1)) = aeval (a i) (Polynomial.C c*X^n)*a i := by
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    rw [e,mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc]
    abel

theorem tendsto_commutator_cfc {a : ι → B} {Q : B} {R : ℝ}
    (hs : ∀ i, IsSelfAdjoint (a i)) (ha : ∀ i, ‖a i‖ ≤ R)
    (h : Tendsto (fun i => a i*Q-Q*a i) l (𝓝 0)) {g : ℂ → ℂ} (hg : Continuous g) :
    Tendsto (fun i => cfc g (a i)*Q-Q*cfc g (a i)) l (𝓝 0) := by
  refine tendsto_of_approximation fun ε hε => ?_
  have hn : (0:ℝ) < 2*(‖Q‖+1) := by positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near (fun s : ℝ => g (s:ℂ)) (a:=-R) (b:=R)
    (hg.comp Complex.continuous_ofReal).continuousOn (div_pos hε hn)
  refine ⟨_,tendsto_commutator_aeval ha h p,Eventually.of_forall fun i => ?_⟩
  have h₁ := norm_cfc_sub_aeval_le (hs i) (ha i) hg p (div_pos hε hn).le hp
  have he : cfc g (a i)*Q-Q*cfc g (a i)-(aeval (a i) p*Q-Q*aeval (a i) p) =
      (cfc g (a i)-aeval (a i) p)*Q-Q*(cfc g (a i)-aeval (a i) p) := by
    rw [sub_mul,mul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [mul_comm ‖Q‖,← add_mul]
  refine (mul_le_mul_of_nonneg_right (add_le_add h₁ h₁) (norm_nonneg _)).trans ?_
  rw [← two_mul,mul_assoc,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hn]
  nlinarith [norm_nonneg Q]

theorem tendsto_aeval_mul_of_unit {a : ι → B} {k : B} {R : ℝ} (ha : ∀ i, ‖a i‖ ≤ R)
    (h : Tendsto (fun i => a i*k) l (𝓝 k)) (p : ℂ[X]) :
    Tendsto (fun i => aeval (a i) p*k) l (𝓝 (p.eval 1 • k)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    have he (i : ι) : aeval (a i) (Polynomial.C c)*k = (Polynomial.C c).eval 1 • k := by
      rw [aeval_C,eval_C,← Algebra.smul_def]
    simp only [he]
    exact tendsto_const_nhds
  | add p q hp hq =>
    rw [eval_add,add_smul]
    refine (hp.add hq).congr fun i => ?_
    rw [map_add,add_mul]
  | monomial n c ih =>
    obtain ⟨M,hM⟩ := norm_aeval_le_of_le (B:=B) R (Polynomial.C c*X^n)
    have h₁ : Tendsto (fun i => a i*k-k) l (𝓝 0) := by
      have h' := h.sub_const k
      rwa [sub_self] at h'
    have h₂ := (tendsto_zero_mul_of_le (fun i => hM (a i) (ha i)) h₁).add ih
    rw [zero_add] at h₂
    have he : (Polynomial.C c*X^(n+1)).eval 1 = (Polynomial.C c*X^n).eval 1 := by
      simp only [eval_mul,eval_pow,eval_X,one_pow]
    rw [he]
    refine h₂.congr fun i => ?_
    have e : aeval (a i) (Polynomial.C c*X^(n+1)) = aeval (a i) (Polynomial.C c*X^n)*a i := by
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    rw [e,mul_sub,sub_add_cancel,mul_assoc]

theorem exists_slow_parameter {u : Ici (1:ℝ) → B} {d : Ici (1:ℝ) → B}
    (hu : ∀ t, ‖u t‖ ≤ 1) (hd : Continuous d) (M : Submodule ℂ B) (hdM : ∀ s, d s ∈ M)
    (ha : ∀ x ∈ M, Tendsto (fun t => u t*x) atTop (𝓝 x)) :
    ∃ s : Ici (1:ℝ) → Ici (1:ℝ), Continuous s ∧ Tendsto s atTop atTop ∧
      Tendsto (fun t => d (s t)-u t*d (s t)) atTop (𝓝 0) := by
  have hstep (n : ℕ) : ∃ T : ℝ, ∀ t : Ici (1:ℝ), T ≤ t → ∀ σ : Ici (1:ℝ), (σ:ℝ) ≤ n+2 →
      ‖d σ-u t*d σ‖ ≤ 1/(n+1:ℝ) := by
    let K : Set (Ici (1:ℝ)) := Subtype.val ⁻¹' Icc 1 (n+2:ℝ)
    have hK : IsCompact K :=
      (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
    have hε : (0:ℝ) < 1/(n+1:ℝ)/3 := by positivity
    obtain ⟨F,hF,hcover⟩ := Metric.finite_approx_of_totallyBounded
      (hK.image hd).totallyBounded _ hε
    have he : ∀ᶠ t in atTop, ∀ x ∈ F, ‖x-u t*x‖ ≤ 1/(n+1:ℝ)/3 := by
      refine hcover.1.eventually_all.mpr fun x hx => ?_
      obtain ⟨σ,_,rfl⟩ := hF hx
      filter_upwards [Metric.tendsto_nhds.mp (ha _ (hdM σ)) _ hε] with t ht
      rw [norm_sub_rev,← dist_eq_norm]
      exact ht.le
    obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp he
    refine ⟨t₀,fun t ht σ hσ => ?_⟩
    have hm : d σ ∈ d '' K := ⟨σ,⟨σ.property,hσ⟩,rfl⟩
    obtain ⟨x,hx,hxd⟩ := mem_iUnion₂.mp (hcover.2 hm)
    rw [Metric.mem_ball,dist_eq_norm] at hxd
    have h₁ := ht₀ t ht x hx
    have h₂ : ‖u t*(d σ-x)‖ ≤ ‖d σ-x‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu t))
    have he' : d σ-u t*d σ = (d σ-x)+(x-u t*x)-u t*(d σ-x) := by
      rw [mul_sub]
      abel
    rw [he']
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith
  choose T hT using hstep
  let S : ℕ → ℝ := fun n => Nat.rec (max (T 0) 1) (fun k r => max (max (T (k+1)) (r+1)) (k+2)) n
  have hS₁ (n : ℕ) : T n ≤ S n := by
    cases n with
    | zero => exact le_max_left _ _
    | succ n => exact (le_max_left _ _).trans (le_max_left _ _)
  have hS₂ (n : ℕ) : S n+1 ≤ S (n+1) := (le_max_right _ _).trans (le_max_left _ _)
  have hS₃ (n : ℕ) : (n:ℝ)+1 ≤ S n := by
    cases n with
    | zero =>
      rw [Nat.cast_zero,zero_add]
      exact le_max_right _ _
    | succ n =>
      rw [Nat.cast_succ,add_assoc,one_add_one_eq_two]
      exact le_max_right _ _
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by linarith [hS₂ n]
  let c : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 (t-S (k+1)))
  have hsupp : LocallyFinite fun k => Function.support (c k) := by
    intro t
    refine ⟨Iio (t+1),Iio_mem_nhds (lt_add_one t),?_⟩
    refine (finite_Iio (⌈t+1⌉₊)).subset fun k hk => ?_
    obtain ⟨r,hr₁,hr₂⟩ := hk
    have h₁ : S (k+1) < r := by
      by_contra h
      apply hr₁
      exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (not_lt.mp h)))
    have h₂ := hS₃ (k+1)
    rw [Nat.cast_succ] at h₂
    rw [mem_Iio] at hr₂
    exact Nat.lt_ceil.mpr (by linarith)
  have hsum : Continuous fun t => ∑ᶠ k, c k t :=
    continuous_finsum (fun k => continuous_const.max
      (continuous_const.min (continuous_id.sub continuous_const))) hsupp
  have h0 (t : ℝ) : 0 ≤ ∑ᶠ k, c k t := finsum_nonneg fun k => le_max_left _ _
  have hfin (t : ℝ) (n : ℕ) (ht : t ≤ S (n+1)) :
      ∑ᶠ k, c k t = ∑ k ∈ Finset.range n, c k t := by
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Finset.coe_range,mem_Iio]
    by_contra h
    apply hk
    have h' := hmono (Nat.succ_le_succ (not_lt.mp h))
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (ht.trans h')))
  have hlow (t : ℝ) (n : ℕ) (ht : S n ≤ t) : (n:ℝ) ≤ 1+∑ᶠ k, c k t := by
    cases n with
    | zero =>
      rw [Nat.cast_zero]
      linarith [h0 t]
    | succ n =>
      have h₁ : ∑ k ∈ Finset.range n, c k t = n := by
        have h (k : ℕ) (hk : k ∈ Finset.range n) : c k t = 1 := by
          have h₂ := hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
          have h₃ := hS₂ (k+1)
          have h₄ : S (k+1+1) ≤ t := (hmono (Nat.succ_le_succ (Finset.mem_range.mp hk))).trans ht
          have h₅ : (1:ℝ) ≤ t-S (k+1) := by linarith
          exact (congrArg (max 0) (min_eq_left h₅)).trans (max_eq_right zero_le_one)
        rw [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      have h₂ : ∑ k ∈ Finset.range n, c k t ≤ ∑ᶠ k, c k t := by
        have hf : (Function.support fun k => c k t).Finite := hsupp.point_finite t
        classical
        rw [finsum_eq_sum_of_support_subset (fun k => c k t)
          (s:=hf.toFinset ∪ Finset.range n) (by
            intro k hk
            rw [Finset.coe_union,Set.Finite.coe_toFinset]
            exact Or.inl hk)]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun k _ _ => le_max_left _ _
      rw [Nat.cast_succ]
      linarith
  let s : Ici (1:ℝ) → Ici (1:ℝ) := fun t =>
    ⟨1+∑ᶠ k, c k t,le_add_of_nonneg_right (h0 _)⟩
  have hs : Continuous s :=
    (continuous_const.add (hsum.comp continuous_subtype_val)).subtype_mk _
  have hbig (n : ℕ) : ∀ᶠ t : Ici (1:ℝ) in atTop, S n ≤ t := by
    filter_upwards [eventually_ge_atTop (⟨max (S n) 1,le_max_right _ _⟩ : Ici (1:ℝ))] with t ht
    exact (le_max_left _ _).trans ht
  refine ⟨s,hs,?_,?_⟩
  · refine tendsto_atTop.mpr fun r => ?_
    obtain ⟨n,hn⟩ := exists_nat_ge (r:ℝ)
    filter_upwards [hbig n] with t ht
    change (r:ℝ) ≤ 1+∑ᶠ k, c k t
    exact hn.trans (hlow t n ht)
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [hbig N] with t ht
    rw [dist_zero_right]
    have hex : ∃ m, (t:ℝ) < S m := by
      obtain ⟨m,hm⟩ := exists_nat_gt (t:ℝ)
      exact ⟨m,hm.trans_le ((le_add_of_nonneg_right zero_le_one).trans (hS₃ m))⟩
    let m := sInf {m : ℕ | (t:ℝ) < S m}
    have hm : (t:ℝ) < S m := Nat.sInf_mem (s:={m : ℕ | (t:ℝ) < S m}) hex
    have hNm : N < m := by
      by_contra h
      exact absurd (hm.trans_le (hmono (not_lt.mp h))) (not_lt.mpr ht)
    obtain ⟨n,hn⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
    have hnt : S n ≤ t := not_lt.mp
      (Nat.notMem_of_lt_sInf (s:={m : ℕ | (t:ℝ) < S m}) (by omega : n < m))
    have hsle : ((s t : Ici (1:ℝ)):ℝ) ≤ n+2 := by
      change 1+∑ᶠ k, c k t ≤ n+2
      rw [hfin t n (hn ▸ hm).le]
      have h : ∑ k ∈ Finset.range n, c k t ≤ ∑ k ∈ Finset.range n, (1:ℝ) :=
        Finset.sum_le_sum fun k _ => max_le zero_le_one (min_le_left _ _)
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
      linarith
    refine (hT n t ((hS₁ n).trans hnt) (s t) hsle).trans_lt (lt_of_le_of_lt ?_ hN)
    have h : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Bost.Amenable.HigsonKasparov
