module

public import Bost.Index.ConnDerivedJets
public import Bost.An.Scalar.Product

@[expose] public section

noncomputable section
open Set Function
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Scalar

def SmallForm (M : ℝ) (f : Gr ℝ) : Prop :=
  (∃ c : ℤ → ℝ, (∀ i, |c i| ≤ M) ∧ f = oneForm c) ∨
  (∃ N : ℤ → ℤ → ℝ, (∀ i j, N i j = -N j i) ∧ (∀ i j, |N i j| ≤ M) ∧ f = twoForm N)

theorem twoForm_commute (N : ℤ → ℤ → ℝ) (f : Gr ℝ) : Commute (twoForm N) f :=
  even_commute (f := twoForm N) (fun _ _ => Commute.all _ _) (bar_twoForm N) f

theorem smallForm_product (M : ℝ) (s : List (Gr ℝ)) (h : ∀ f ∈ s, SmallForm M f) :
    ∃ (cs : List (ℤ → ℝ)) (ms : List (ℤ → ℤ → ℝ)),
      (∀ c ∈ cs, ∀ i, |c i| ≤ M) ∧ (∀ N ∈ ms, (∀ i j, N i j = -N j i) ∧ ∀ i j, |N i j| ≤ M) ∧
      s.prod = (cs.map oneForm).prod * (ms.map twoForm).prod := by
  induction s with
  | nil => exact ⟨[],[],by simp,by simp,by simp⟩
  | cons f s ih =>
    obtain ⟨cs,ms,hcs,hms,he⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    rcases h f (by simp) with ⟨c,hc,rfl⟩|⟨N,hN,hM,rfl⟩
    · refine ⟨c::cs,ms,?_,hms,?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with rfl|ha; exact hc; exact hcs a ha
      · simp [he,mul_assoc]
    · refine ⟨cs,N::ms,hcs,?_,?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with rfl|ha; exact ⟨hN,hM⟩; exact hms a ha
      · simp only [List.prod_cons,he,List.map_cons]
        rw [← mul_assoc,(twoForm_commute N _).eq,mul_assoc]

def degreeBase (M : ℝ) (k : ℕ) := M*(1+(k:ℝ))^(3/4:ℝ)

theorem degreeBase_mono {M : ℝ} (hM : 0 ≤ M) : Monotone (degreeBase M) := by
  intro i j hij
  unfold degreeBase
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) hM

theorem oneForm_word_bound {M : ℝ} (hM : 1 ≤ M) (cs : List (ℤ → ℝ)) (hcs : ∀ c ∈ cs, ∀ i, |c i| ≤ M)
    (I : Finset ℤ) : |(cs.map oneForm).prod I| ≤ (degreeBase M I.card)^I.card := by
  by_cases h : I.card = cs.length
  · have hh := abs_wedge_le id cs I h (fun _ => M) (fun _ _ => zero_le_one.trans hM) hcs
    simp only [wedge,id_eq,List.map_const',List.prod_replicate,← h] at hh
    refine hh.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hM)
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num))
  · have hz : (cs.map oneForm).prod I = 0 := by
      by_contra he
      exact h (wedge_card id cs I he)
    rw [hz,abs_zero]
    unfold degreeBase
    positivity

theorem twoForm_word_bound {M : ℝ} (hM : 1 ≤ M) (ms : List (ℤ → ℤ → ℝ))
    (hms : ∀ N ∈ ms, (∀ i j, N i j = -N j i) ∧ ∀ i j, |N i j| ≤ M) (I : Finset ℤ) :
    |(ms.map twoForm).prod I| ≤ (degreeBase M I.card)^I.card := by
  by_cases h : I.card = 2*ms.length
  · have hh := Bost.An.abs_prod_raw_le ms I h id (fun _ => M) (fun _ => 1+(I.card:ℝ))
      (fun N hN i hi j hj => (hms N hN).1 i j) (fun N hN i hi j hj => (hms N hN).2 i j)
      (fun i _ => by positivity) (fun N hN i hi => by
        have h := Finset.card_filter_le I (fun j => N i j ≠ 0)
        have h' : ((I.filter fun j => N i j ≠ 0).card:ℝ) ≤ I.card := by exact_mod_cast h
        simpa only [id_eq] using h'.trans (le_add_of_nonneg_left zero_le_one))
    simp only [id_eq,Finset.prod_const] at hh
    refine hh.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h₁ : √M ≤ M := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hM,by nlinarith⟩
    have h₂ : √(I.card:ℝ) ≤ (1+(I.card:ℝ))^(1/2:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) (by norm_num)
    calc √(I.card:ℝ) * (√M*(1+(I.card:ℝ))^(1/4:ℝ))
      _ ≤ (1+(I.card:ℝ))^(1/2:ℝ)*(M*(1+(I.card:ℝ))^(1/4:ℝ)) :=
        mul_le_mul h₂ (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity) (by positivity)
      _ = _ := by unfold degreeBase; rw [mul_left_comm,← Real.rpow_add (by positivity)]; norm_num
  · rw [prod_twoForm_of_card_ne _ _ h,abs_zero]
    unfold degreeBase
    positivity

theorem smallForm_product_bound {M : ℝ} (hM : 1 ≤ M) (s : List (Gr ℝ))
    (hs : ∀ f ∈ s, SmallForm M f) (I : Finset ℤ) : |s.prod I| ≤ (2*degreeBase M I.card)^I.card := by
  obtain ⟨cs,ms,hcs,hms,he⟩ := smallForm_product M s hs
  rw [he]
  refine (abs_mul_apply_le _ _ I).trans ?_
  have hbase (J : Finset ℤ) (hJ : J ⊆ I) : degreeBase M J.card ≤ degreeBase M I.card :=
    degreeBase_mono (zero_le_one.trans hM) (Finset.card_le_card hJ)
  have ht (J : Finset ℤ) (hJ : J ∈ I.powerset) :
      |(cs.map oneForm).prod J| * |(ms.map twoForm).prod (I \ J)| ≤ (degreeBase M I.card)^I.card := by
    have hsub := Finset.mem_powerset.mp hJ
    have hc := (oneForm_word_bound hM cs hcs J).trans (pow_le_pow_left₀ (by unfold degreeBase; positivity) (hbase J hsub) _)
    have hm := (twoForm_word_bound hM ms hms (I \ J)).trans (pow_le_pow_left₀ (by unfold degreeBase; positivity) (hbase _ Finset.sdiff_subset) _)
    refine (mul_le_mul hc hm (abs_nonneg _) (by unfold degreeBase; positivity)).trans_eq ?_
    rw [← pow_add,add_comm J.card,Finset.card_sdiff_add_card_eq_card hsub]
  refine (Finset.sum_le_sum ht).trans_eq ?_
  rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]

abbrev GrassFunction := (ℤ → ℝ) → Gr ℝ

def grassJet (L : List ℤ) (f : GrassFunction) : GrassFunction := fun v => ⟨fun I => clockJet L (fun w => f w I) v⟩

@[simp] theorem grassJet_apply (L : List ℤ) (f : GrassFunction) (v : ℤ → ℝ) (I : Finset ℤ) :
    grassJet L f v I = clockJet L (fun w => f w I) v := rfl

theorem grassJet_nil (f : GrassFunction) : grassJet [] f = f := by funext v; ext I; rfl

theorem grassJet_append (L K : List ℤ) (f : GrassFunction) : grassJet (L++K) f = grassJet L (grassJet K f) := by
  funext v; ext I
  simp only [grassJet_apply,clockJet_append]

theorem grassJet_cd (L : List ℤ) {f : GrassFunction} (hf : GCD ∞ f) : GCD ∞ (grassJet L f) := fun I => clockJet_cd L (hf I)

theorem grassJet_add (L : List ℤ) {f g : GrassFunction} (hf : GCD ∞ f) (hg : GCD ∞ g) :
    grassJet L (f+g) = grassJet L f + grassJet L g := by
  funext v; ext I
  simp only [grassJet_apply,Pi.add_apply,Gr.add_apply,clockJet_add L (hf I) (hg I)]

theorem grassJet_neg (L : List ℤ) (f : GrassFunction) : grassJet L (-f) = -grassJet L f := by
  funext v; ext I
  simp only [grassJet_apply,Pi.neg_apply,Gr.neg_apply,clockJet_neg]

theorem grassJet_zero (L : List ℤ) : grassJet L 0 = 0 := by
  funext v; ext I
  exact abs_eq_zero.mp (le_antisymm ((clockJet_const_bound L 0 v).trans_eq (abs_zero)) (abs_nonneg _))

theorem listProduct_cd (s : List GrassFunction) (h : ∀ f ∈ s, GCD ∞ f) : GCD ∞ s.prod := by
  induction s with
  | nil => exact GCD.const _
  | cons f s ih => exact (h f (by simp)).mul (ih (fun g hg => h g (by simp [hg])))

theorem listSum_cd (s : List GrassFunction) (h : ∀ f ∈ s, GCD ∞ f) : GCD ∞ s.sum := by
  induction s with
  | nil => exact GCD.const _
  | cons f s ih => exact (h f (by simp)).add (ih (fun g hg => h g (by simp [hg])))

theorem grassJet_listSum (L : List ℤ) (s : List GrassFunction) (h : ∀ f ∈ s, GCD ∞ f) :
    grassJet L s.sum = (s.map (grassJet L)).sum := by
  induction s with
  | nil => exact grassJet_zero L
  | cons f s ih =>
    simp only [List.sum_cons,List.map_cons,grassJet_add L (h f (by simp)) (listSum_cd s (fun g hg => h g (by simp [hg]))),ih (fun g hg => h g (by simp [hg]))]

def derivativeWords (i : ℤ) : List GrassFunction → List (List GrassFunction)
  | [] => []
  | f::s => (grassJet [i] f :: s) :: (derivativeWords i s).map (List.cons f)

theorem derivativeWords_count (i : ℤ) (s : List GrassFunction) : (derivativeWords i s).length = s.length := by
  induction s with
  | nil => rfl
  | cons f s ih => simp [derivativeWords,ih]

theorem derivativeWords_length (i : ℤ) (s t : List GrassFunction) (ht : t ∈ derivativeWords i s) : t.length = s.length := by
  induction s generalizing t with
  | nil => simp [derivativeWords] at ht
  | cons f s ih =>
    simp only [derivativeWords,List.mem_cons,List.mem_map] at ht
    obtain rfl|⟨u,hu,rfl⟩ := ht
    · rfl
    · simp [ih u hu]

theorem derivativeWords_mem (i : ℤ) (s t : List GrassFunction) (ht : t ∈ derivativeWords i s) (f : GrassFunction) (hf : f ∈ t) :
    f ∈ s ∨ ∃ g ∈ s, f = grassJet [i] g := by
  induction s generalizing t with
  | nil => simp [derivativeWords] at ht
  | cons g s ih =>
    simp only [derivativeWords,List.mem_cons,List.mem_map] at ht
    obtain rfl|⟨u,hu,rfl⟩ := ht
    · rcases List.mem_cons.mp hf with rfl|hf
      · exact .inr ⟨g,by simp,rfl⟩
      · exact .inl (by simp [hf])
    · rcases List.mem_cons.mp hf with rfl|hf
      · exact .inl (by simp)
      · rcases ih u hu hf with hh|⟨q,hq,rfl⟩
        · exact .inl (by simp [hh])
        · exact .inr ⟨q,by simp [hq],rfl⟩

theorem grassJet_product_first (i : ℤ) (s : List GrassFunction) (h : ∀ f ∈ s, GCD ∞ f) :
    grassJet [i] s.prod = ((derivativeWords i s).map List.prod).sum := by
  induction s with
  | nil =>
    funext v; ext I
    simp [grassJet_apply,clockJet,pd_const,derivativeWords]
  | cons f s ih =>
    have h' : ∀ g ∈ s, GCD ∞ g := fun g hg => h g (by simp [hg])
    have hf := (h f (by simp)).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
    have hs := (listProduct_cd s h').of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
    have he : grassJet [i] (f*s.prod) = grassJet [i] f*s.prod + f*grassJet [i] s.prod := by
      funext v
      exact gpd_mul hf hs i v
    rw [List.prod_cons,he,ih h']
    simp only [derivativeWords,List.map_cons,List.sum_cons,List.prod_cons,List.map_map,Function.comp_def,← List.sum_map_mul_left]


theorem grassJet_product_bound (L : List ℤ) (s : List GrassFunction) (v : ℤ → ℝ) (I : Finset ℤ)
    {M : ℝ} (hM : 1 ≤ M) (h : ∀ f ∈ s, GCD ∞ f ∧
      ∀ K : List ℤ, K.length ≤ L.length → SmallForm M (grassJet K f v)) :
    |grassJet L s.prod v I| ≤ (s.length:ℝ)^L.length * (2*degreeBase M I.card)^I.card := by
  induction L using List.reverseRecOn generalizing s with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,grassJet_nil]
    have h' : ∀ f ∈ s.map (fun f => f v), SmallForm M f := by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      simpa only [grassJet_nil] using (h g hg).2 [] (by simp)
    have he (s : List GrassFunction) : s.prod v = (s.map (fun f => f v)).prod := by
      induction s with
      | nil => rfl
      | cons f s ih => simp only [List.prod_cons,List.map_cons,Pi.mul_apply,ih]
    rw [he]
    exact smallForm_product_bound hM _ h' I
  | append_singleton L i ih =>
    rw [grassJet_append,grassJet_product_first i s (fun f hf => (h f hf).1)]
    let T := derivativeWords i s
    have hT (t : List GrassFunction) (ht : t ∈ T) : ∀ f ∈ t, GCD ∞ f := by
      intro f hf
      rcases derivativeWords_mem i s t ht f hf with h₁|⟨g,hg,rfl⟩
      · exact (h f h₁).1
      · exact grassJet_cd _ (h g hg).1
    rw [grassJet_listSum L _ (fun f hf => by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
      exact listProduct_cd t (hT t ht))]
    have hb (t : List GrassFunction) (ht : t ∈ T) : |grassJet L t.prod v I| ≤ (s.length:ℝ)^L.length*(2*degreeBase M I.card)^I.card := by
      rw [← derivativeWords_length i s t ht]
      refine ih t (fun f hf => ⟨hT t ht f hf,fun K hK => ?_⟩)
      rcases derivativeWords_mem i s t ht f hf with h₁|⟨g,hg,rfl⟩
      · exact (h f h₁).2 K (by simp; omega)
      · rw [← grassJet_append]
        exact (h g hg).2 (K++[i]) (by simp; omega)
    have he : (((T.map List.prod).map (grassJet L)).sum) v = (T.map fun t => grassJet L t.prod v).sum := by
      simp only [List.map_map,Function.comp_def]
      induction T with
      | nil => rfl
      | cons f s ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    rw [he]
    refine (abs_list_sum_apply_le _ I (D := (s.length:ℝ)^L.length*(2*degreeBase M I.card)^I.card) ?_).trans_eq ?_
    · intro f hf
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
      exact hb t ht
    · rw [List.length_map,derivativeWords_count,List.length_append,List.length_singleton,pow_succ]
      ring

theorem SmallForm.of_one {M : ℝ} {f : Gr ℝ} (h : ∀ I, |f I| ≤ M)
    (hz : ∀ I, I.card ≠ 1 → f I = 0) : SmallForm M f := by
  refine .inl ⟨fun i => f {i},fun i => h {i},?_⟩
  ext I
  by_cases he : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
    rw [oneForm_singleton]
  · rw [hz I he,oneForm_of_card_ne _ he]

theorem SmallForm.of_two {M : ℝ} {f : Gr ℝ} (hM : 0 ≤ M) (h : ∀ I, |f I| ≤ M)
    (hz : ∀ I, I.card ≠ 2 → f I = 0) : SmallForm M f := by
  let N (i j : ℤ) := if i < j then f {i,j} else if j < i then -f {j,i} else 0
  have hN (i j : ℤ) : N i j = -N j i := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [N,hij,not_lt.mpr hij.le]
    · simp [N]
    · simp [N,hji,not_lt.mpr hji.le]
  have hb (i j : ℤ) : |N i j| ≤ M := by
    unfold N
    split_ifs <;> first | exact h _ | simpa only [abs_neg] using h _ | simpa only [abs_zero] using hM
  refine .inr ⟨N,hN,hb,?_⟩
  ext I
  by_cases he : I.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp he
    rcases lt_or_gt_of_ne hij with hh|hh
    · rw [twoForm_pair _ hh]
      simp [N,hh]
    · rw [Finset.pair_comm,twoForm_pair _ hh]
      simp [N,hh]
  · rw [hz I he,twoForm_of_card_ne _ he]

theorem grassJet_zeroCoeff (f : GrassFunction) (L : List ℤ) (v : ℤ → ℝ) (I : Finset ℤ)
    (h : ∀ w, f w I = 0) : grassJet L f v I = 0 := by
  simp only [grassJet_apply,h]
  exact abs_eq_zero.mp (le_antisymm ((clockJet_const_bound L 0 v).trans_eq abs_zero) (abs_nonneg _))

end Bost.Index
