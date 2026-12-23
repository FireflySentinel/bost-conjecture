module

public import Bost.Index.HaarRepresent
public import Bost.Ell1

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped ENNReal Matrix.Norms.Operator

namespace Bost.Index.Haar

open Bost.LocallyCompact Bost.LocallyCompact.HaarWords

abbrev NMeasure (Y : Type*) [MeasurableSpace Y] (D : Type*) [NormedRing D] := VectorMeasure Y D

abbrev NIntegrable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [NormedRing D] (f : Ω → D)
    (ν : Measure Ω) : Prop := Integrable f ν

abbrev NStronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [NormedRing D] (f : Ω → D) : Prop :=
  StronglyMeasurable f

section Entries

variable {κ R : Type*} [Fintype κ] [NormedRing R]

def entryLinear [NormedSpace ℝ R] (i j : κ) : Matrix κ κ R →ₗ[ℝ] R where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entryCLM [NormedSpace ℝ R] (i j : κ) :=
  (entryLinear (R := R) i j).mkContinuous 1 fun M => by
    rw [one_mul]
    exact Ell1.matrix_norm_entry_le M i j

variable [DecidableEq κ] {Z : Type*} [MeasurableSpace Z]

theorem stronglyMeasurable_of_entries {f : Z → Matrix κ κ R} (h : ∀ i j, StronglyMeasurable fun z => f z i j) :
    NStronglyMeasurable f := by
  have he : f = fun z => ∑ i, ∑ j, Matrix.single i j (f z i j) :=
    funext fun z => Matrix.matrix_eq_sum_single (f z)
  have hP : StronglyMeasurable f := by
    rw [he]
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
    have hc : Continuous fun a : R => (Matrix.single i j a : Matrix κ κ R) := by
      refine continuous_pi fun i' => continuous_pi fun j' => ?_
      by_cases hij : i = i' ∧ j = j'
      · simp only [Matrix.single_apply, hij, and_self, ite_true]
        exact continuous_id'
      · simp only [Matrix.single_apply, hij, ite_false]
        exact continuous_const
    exact hc.comp_stronglyMeasurable (h i j)
  exact hP

end Entries

section Matrices

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def matrixMeasure {Y E : Type*} [MeasurableSpace Y] [NormedRing E] (Q : κ → κ → VectorMeasure Y E) :
    NMeasure Y (Matrix κ κ E) where
  measureOf' S := Matrix.of fun i j => Q i j S
  empty' := by
    ext i j
    simp
  not_measurable' S hS := by
    ext i j
    simp [VectorMeasure.not_measurable _ hS]
  m_iUnion' f hf hd := Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j =>
    (Q i j).hasSum_of_disjoint_iUnion hf hd

end Matrices

section Fin

variable {G : Type*}

theorem exists_cons {n : ℕ} (u : Fin (n + 1) → HaarLabel G) : ∃ x w, u = Fin.cons x w :=
  ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩

section Meas

variable [MeasurableSpace G]

def consEquiv (n : ℕ) : HaarLabel G × (Fin n → HaarLabel G) ≃ᵐ (Fin (n + 1) → HaarLabel G) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => HaarLabel G) 0).symm

theorem consEquiv_apply (n : ℕ) (x : HaarLabel G) (w : Fin n → HaarLabel G) :
    consEquiv n (x, w) = Fin.cons x w := by
  simp [consEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem measurePreserving_consEquiv (ν : Measure (HaarLabel G)) [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (consEquiv n) ((ν).prod (wordMeasure ν n)) (wordMeasure ν (n + 1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm _

def cons2Equiv (n : ℕ) :
    (HaarLabel G × HaarLabel G) × (Fin n → HaarLabel G) ≃ᵐ (Fin (n + 2) → HaarLabel G) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (consEquiv n)).trans (consEquiv (n + 1)))

theorem cons2Equiv_apply (n : ℕ) (x y : HaarLabel G) (w : Fin n → HaarLabel G) :
    cons2Equiv n ((x, y), w) = Fin.cons x (Fin.cons y w) := by
  change consEquiv (n + 1) (x, consEquiv n (y, w)) = _
  rw [consEquiv_apply, consEquiv_apply]

theorem measurePreserving_cons2Equiv (ν : Measure (HaarLabel G)) [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (cons2Equiv n) (((ν).prod ν).prod (wordMeasure ν n)) (wordMeasure ν (n + 2)) :=
  ((measurePreserving_consEquiv ν (n + 1)).comp
    ((MeasurePreserving.id ν).prod (measurePreserving_consEquiv ν n))).comp
    (measurePreserving_prodAssoc ν ν (wordMeasure ν n))

def splitEquiv (n n' : ℕ) :
    (Fin (n + n') → HaarLabel G) ≃ᵐ (Fin n → HaarLabel G) × (Fin n' → HaarLabel G) :=
  (MeasurableEquiv.piCongrLeft (fun _ => HaarLabel G) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => HaarLabel G)

theorem measurePreserving_splitEquiv (ν : Measure (HaarLabel G)) [SigmaFinite ν] (n n' : ℕ) :
    MeasurePreserving (splitEquiv n n') (wordMeasure ν (n + n'))
      ((wordMeasure ν n).prod (wordMeasure ν n')) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n' => ν)).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin (n + n') => ν) finSumFinEquiv).symm _)

theorem measurableSet_joint {n n' : ℕ} {E : Set (Fin n → HaarLabel G)} {E' : Set (Fin n' → HaarLabel G)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') : MeasurableSet (joint E E') :=
  ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _) hE).inter
    ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _) hE')

theorem measurable_cons_left {n : ℕ} (w : Fin n → HaarLabel G) :
    Measurable fun z : HaarLabel G => (Fin.cons z w : Fin (n + 1) → HaarLabel G) := by
  refine measurable_pi_iff.mpr fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]
    exact measurable_id
  · simp only [Fin.cons_succ]
    exact measurable_const

theorem measurable_cons_right {n : ℕ} (x : HaarLabel G) :
    Measurable fun v : Fin n → HaarLabel G => (Fin.cons x v : Fin (n + 1) → HaarLabel G) := by
  refine measurable_pi_iff.mpr fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    exact measurable_pi_apply j

end Meas

variable [Group G]

theorem mergeAt_zero_cons {n : ℕ} (x y : HaarLabel G) (w : Fin n → HaarLabel G) :
    mergeAt (0 : Fin (n + 1)) (Fin.cons x (Fin.cons y w) : Fin (n + 2) → HaarLabel G) = Fin.cons (x * y) w := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [mergeAt]
  · simp [mergeAt]

theorem mergeAt_succ_cons {n : ℕ} (i : Fin (n + 1)) (x : HaarLabel G) (u : Fin (n + 2) → HaarLabel G) :
    mergeAt (Fin.succ i) (Fin.cons x u : Fin (n + 3) → HaarLabel G) = Fin.cons x (mergeAt i u) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [mergeAt]
  · simp only [mergeAt, Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, Fin.cons_succ,
      ← Fin.succ_castSucc]

theorem taggedEndpoint_cons {n : ℕ} (x : HaarLabel G) (w : Fin n → HaarLabel G) :
    taggedEndpoint (n + 1) (Fin.cons x w) = HaarLabel.mul x (taggedEndpoint n w) := by
  simp only [taggedEndpoint, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, endpoint]

theorem taggedEndpoint_mergeAt_zero {n : ℕ} (u : Fin (n + 2) → HaarLabel G) :
    taggedEndpoint (n + 1) (mergeAt 0 u) = taggedEndpoint (n + 2) u := by
  obtain ⟨x, u, rfl⟩ := exists_cons u
  obtain ⟨y, w, rfl⟩ := exists_cons u
  rw [mergeAt_zero_cons, taggedEndpoint_cons, taggedEndpoint_cons, taggedEndpoint_cons, labelMul_def,
    HaarLabel.mul_assoc]

theorem taggedEndpoint_mergeAt (n : ℕ) : ∀ (i : Fin (n + 1)) (u : Fin (n + 2) → HaarLabel G),
    taggedEndpoint (n + 1) (mergeAt i u) = taggedEndpoint (n + 2) u := by
  induction n with
  | zero =>
    intro i u
    refine Fin.cases ?_ (fun i => i.elim0) i
    exact taggedEndpoint_mergeAt_zero u
  | succ m ih =>
    intro i u
    refine Fin.cases ?_ (fun i => ?_) i
    · exact taggedEndpoint_mergeAt_zero u
    · obtain ⟨x, u, rfl⟩ := exists_cons u
      rw [mergeAt_succ_cons, taggedEndpoint_cons, taggedEndpoint_cons, ih]

theorem measurable_mergeAt [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [BorelSpace G] {n : ℕ} (i : Fin (n + 1)) :
    Measurable (mergeAt (Gh := HaarLabel G) i) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have h₁ : Measurable fun g : Fin (n + 2) → HaarLabel G => g j.castSucc := measurable_pi_apply _
  have h₂ : Measurable fun g : Fin (n + 2) → HaarLabel G => g j.succ := measurable_pi_apply _
  by_cases c₁ : (j : ℕ) < i
  · simp only [mergeAt, ite_eq_left c₁]
    exact h₁
  · by_cases c₂ : (j : ℕ) = i
    · simp only [mergeAt, ite_eq_right c₁, ite_eq_left c₂]
      exact HaarLabel.measurable_mul.comp (h₁.prodMk h₂)
    · simp only [mergeAt, ite_eq_right c₁, ite_eq_right c₂]
      exact h₂

end Fin

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "A₁" => BanachUnitization 𝕜 A

section Action

variable (α : IsometricAction 𝕜 G A)

def wordAction : IsometricAction 𝕜 G (Matrix κ κ A₁) where
  toMonoidHom :=
    { toFun := fun g => RingEquiv.mapMatrix (unitizationAction α g)
      map_one' := RingEquiv.ext fun M => Matrix.ext fun i j =>
        IsometricAction.one_apply (unitizationAction α) (M i j)
      map_mul' := fun g h => RingEquiv.ext fun M => Matrix.ext fun i j =>
        IsometricAction.mul_apply (unitizationAction α) g h (M i j) }
  norm_toMonoidHom g M := by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    congr 1
    apply congrArg (Finset.univ.sup)
    funext i
    apply Finset.sum_congr rfl
    intro j _
    exact Subtype.ext ((unitizationAction α).norm_apply g (M i j))
  smul_toMonoidHom g c M := Matrix.ext fun i j => (unitizationAction α).map_smul g c (M i j)

end Action

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

variable (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "ν" => HaarLabel.measure μ

def tagMatrix (p : Matrix κ κ B) (x : HaarLabel G) : Matrix κ κ A₁ :=
  Matrix.of fun i j => taggedCoefficient α (p i j) x

def word (p : Matrix κ κ B) (n : ℕ) : (Fin n → HaarLabel G) → Matrix κ κ A₁ :=
  wordCoeff (wordAction α) (tagMatrix α p) n

def scalarMatrix (p : Matrix κ κ B) : Matrix κ κ 𝕜 := Matrix.of fun i j => scalarQuotient 𝕜 (p i j)

variable {α}

instance : (wordAction (κ := κ) α).StronglyContinuous where
  continuous_orbit M := continuous_pi fun i => continuous_pi fun j =>
    IsometricAction.StronglyContinuous.continuous_orbit (α := unitizationAction α) (M i j)

theorem stronglyMeasurable_tagMatrix (p : Matrix κ κ B) : NStronglyMeasurable (tagMatrix α p) :=
  stronglyMeasurable_of_entries fun i j => stronglyMeasurable_taggedCoefficient α (p i j)

theorem integrable_norm_tagMatrix (p : Matrix κ κ B) : Integrable (fun x => ‖tagMatrix α p x‖) ν := by
  refine Integrable.mono' (g := fun x => ∑ i, ∑ j, ‖taggedCoefficient α (p i j) x‖)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      Integrable.norm (integrable_taggedCoefficient α (p i j)))
    (StronglyMeasurable.norm (stronglyMeasurable_tagMatrix p)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact Ell1.matrix_norm_le_sum _

theorem stronglyMeasurable_word (p : Matrix κ κ B) (n : ℕ) : NStronglyMeasurable (word α p n) := by
  have h := stronglyMeasurable_wordCoeff (wordAction α) (tagMatrix α p) (stronglyMeasurable_tagMatrix p) n
  exact h

theorem integrable_word (p : Matrix κ κ B) (n : ℕ) : NIntegrable (word α p n) (wordMeasure ν n) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact (integrable_zero _ _ _).congr (ae_of_all _ fun u => Matrix.ext fun i => isEmptyElim i)
  · have h := integrable_weighted_word (wordAction α) (tagMatrix α p) ν
      (stronglyMeasurable_tagMatrix p) (fun _ => (0:ℝ)) measurable_const 0
      (by simpa only [zero_mul, mul_zero, Real.exp_zero, one_mul] using integrable_norm_tagMatrix p) n
    simp only [zero_mul, Real.exp_zero, one_smul] at h
    exact h

theorem integrable_word_entry (p : Matrix κ κ B) (n : ℕ) (i j : κ) :
    Integrable (fun u => word α p n u i j) (wordMeasure ν n) :=
  (entryCLM i j).integrable_comp (integrable_word p n)

theorem stronglyMeasurable_word_entry (p : Matrix κ κ B) (n : ℕ) (i j : κ) :
    StronglyMeasurable (fun u => word α p n u i j) :=
  (entryCLM i j).continuous.comp_stronglyMeasurable (stronglyMeasurable_word p n)

theorem word_cons (p : Matrix κ κ B) {n : ℕ} (x : HaarLabel G) (w : Fin n → HaarLabel G) :
    word α p (n + 1) (Fin.cons x w) =
      tagMatrix α p x * wordAction α (HaarLabel.groupValue x) (word α p n w) := by
  simp only [word, wordCoeff, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, coefficient]

theorem word_cons_entry (p : Matrix κ κ B) {n : ℕ} (x : HaarLabel G) (w : Fin n → HaarLabel G) (a b : κ) :
    word α p (n + 1) (Fin.cons x w) a b =
      ∑ k, taggedCoefficient α (p a k) x * unitizationAction α (HaarLabel.groupValue x) (word α p n w k b) := by
  rw [word_cons, Matrix.mul_apply]
  rfl

theorem word_cons_cons_entry (p : Matrix κ κ B) {n : ℕ} (x y : HaarLabel G) (w : Fin n → HaarLabel G)
    (a b : κ) :
    word α p (n + 2) (Fin.cons x (Fin.cons y w)) a b =
      ∑ j, (∑ k, taggedPairCoefficient α (p a k) (p k j) (x, y)) *
        unitizationAction α (HaarLabel.groupValue (HaarLabel.mul x y)) (word α p n w j b) := by
  have h : word α p (n + 2) (Fin.cons x (Fin.cons y w)) =
      tagMatrix α p x * wordAction α (HaarLabel.groupValue x) (tagMatrix α p y) *
        wordAction α (HaarLabel.groupValue (HaarLabel.mul x y)) (word α p n w) := by
    rw [word_cons, word_cons, map_mul, mul_assoc, HaarLabel.groupValue_mul, IsometricAction.mul_apply]
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  rfl

theorem word_append (p : Matrix κ κ B) {n n' : ℕ} (u : Fin (n + n') → HaarLabel G) :
    word α p (n + n') u = word α p n (fun i => u (Fin.castAdd n' i)) *
      wordAction α (HaarLabel.groupValue (taggedEndpoint n fun i => u (Fin.castAdd n' i)))
        (word α p n' fun j => u (Fin.natAdd n j)) := by
  change coefficient (wordAction α) (tagMatrix α p) (List.ofFn u) = _
  rw [List.ofFn_add, coefficient_append]
  rfl

theorem word_star (p : Matrix κ κ B) (n : ℕ) :
    word α p n (fun _ => HaarLabel.star) =
      RingHom.mapMatrix (scalarSection 𝕜 (I := A) : 𝕜 →+* A₁) (scalarMatrix α p ^ n) := by
  induction n with
  | zero => simp [word, wordCoeff, coefficient]
  | succ n ih =>
    change coefficient (wordAction α) (tagMatrix α p) (List.ofFn fun _ : Fin (n + 1) => HaarLabel.star) = _
    rw [List.ofFn_succ, coefficient]
    change tagMatrix α p HaarLabel.star * wordAction α (HaarLabel.groupValue HaarLabel.star)
      (word α p n fun _ => HaarLabel.star) = _
    rw [ih, HaarLabel.groupValue_star, IsometricAction.one_apply, pow_succ', map_mul]
    rfl

theorem snd_word_star (p : Matrix κ κ B) (n : ℕ) (i j : κ) :
    (ofLp (word α p n (fun _ => HaarLabel.star) i j)).snd = 0 := by
  rw [word_star]
  have h := snd_tag (A := A) ((scalarMatrix α p ^ n) i j) 0
  rwa [map_zero, add_zero] at h

theorem quotient_word (p : Matrix κ κ B) : ∀ (n : ℕ) (u : Fin n → HaarLabel G),
    u ≠ (fun _ => HaarLabel.star) → ∀ i j, scalarQuotient 𝕜 (word α p n u i j) = 0
  | 0, u, hu, _, _ => absurd (funext fun k => k.elim0) hu
  | n + 1, u, hu, i, j => by
    obtain ⟨x, w, rfl⟩ := exists_cons u
    rw [word_cons_entry, _root_.map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, unitizationAction_quotient]
    by_cases hx : x = HaarLabel.star
    · subst hx
      have hw : w ≠ fun _ => HaarLabel.star := fun h => hu (by
        rw [h]
        exact Fin.cons_self_tail (fun _ : Fin (n + 1) => HaarLabel.star))
      rw [quotient_word p n w hw k j, mul_zero]
    · obtain ⟨g, rfl⟩ : ∃ g, x = HaarLabel.ofGroup g := by
        rcases x with ⟨⟩ | g
        · exact absurd rfl hx
        · exact ⟨g, rfl⟩
      change scalarQuotient 𝕜 (includeIdeal 𝕜 ((ofLp (p i k)).snd g)) * _ = 0
      rw [scalarQuotient_includeIdeal, zero_mul]

theorem represents_pair (a b : B) :
    Represents α μ (a * b) ((ν).prod ν) (fun z => HaarLabel.mul z.1 z.2) (taggedPairCoefficient α a b) :=
  fun _ hS => (setIntegral_taggedCoefficient α μ hS (a * b)).symm.trans (integral_taggedPair_set α a b hS)

omit [DecidableEq κ] in
theorem setIntegral_pair_merge (p : Matrix κ κ B) (hp : p * p = p) {S : Set (HaarLabel G)}
    (hS : MeasurableSet S) (c : Matrix κ κ A₁) (a b : κ) :
    (∫ q in (fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) ⁻¹' S,
        ∑ j, (∑ k, taggedPairCoefficient α (p a k) (p k j) q) *
          unitizationAction α (HaarLabel.groupValue (HaarLabel.mul q.1 q.2)) (c j b) ∂(ν).prod ν) =
      ∫ z in S, ∑ j, taggedCoefficient α (p a j) z * unitizationAction α (HaarLabel.groupValue z) (c j b) ∂ν := by
  have hm : Measurable (fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) := HaarLabel.measurable_mul
  have hsF (j : κ) : StronglyMeasurable (fun q : HaarLabel G × HaarLabel G =>
      ∑ k, taggedPairCoefficient α (p a k) (p k j) q) :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ => stronglyMeasurable_taggedPairCoefficient α (p a k) (p k j)
  have hiF (j : κ) : Integrable (fun q : HaarLabel G × HaarLabel G =>
      ∑ k, taggedPairCoefficient α (p a k) (p k j) q) ((ν).prod ν) :=
    integrable_finsetSum _ fun k _ => integrable_taggedPairCoefficient α (p a k) (p k j)
  have hR (j : κ) : Represents α μ (p a j) ((ν).prod ν) (fun q => HaarLabel.mul q.1 q.2)
      (fun q => ∑ k, taggedPairCoefficient α (p a k) (p k j) q) := by
    have h := Represents.sum Finset.univ (fun k _ => integrable_taggedPairCoefficient α (p a k) (p k j))
      (fun k _ => represents_pair (p a k) (p k j))
    have e : (p * p) a j = p a j := by rw [hp]
    rw [Matrix.mul_apply] at e
    rwa [e] at h
  have I₁ : ∀ j ∈ Finset.univ, Integrable (fun q : HaarLabel G × HaarLabel G =>
      (∑ k, taggedPairCoefficient α (p a k) (p k j) q) *
        unitizationAction α (HaarLabel.groupValue (HaarLabel.mul q.1 q.2)) (c j b))
      (((ν).prod ν).restrict ((fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) ⁻¹' S)) :=
    fun j _ => (integrable_mul_orbit (unitizationAction α) hm (hiF j) (hsF j) (c j b)).2.integrableOn
  have I₂ : ∀ j ∈ Finset.univ, Integrable (fun z =>
      taggedCoefficient α (p a j) z * unitizationAction α (HaarLabel.groupValue z) (c j b)) ((ν).restrict S) :=
    fun j _ => (integrable_mul_orbit (unitizationAction α) measurable_id' (integrable_taggedCoefficient α (p a j))
      (stronglyMeasurable_taggedCoefficient α (p a j)) (c j b)).2.integrableOn
  rw [integral_finsetSum _ I₁, integral_finsetSum _ I₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  let R : HaarLabel G → A₁ →L[ℝ] A₁ := fun x =>
    ((ContinuousLinearMap.mul 𝕜 A₁).flip (unitizationAction α (HaarLabel.groupValue x) (c j b))).restrictScalars ℝ
  refine ((hR j).setIntegral_operator hm (hiF j) hS R (fun y => ?_) (M := ‖c j b‖) (fun x => ?_)).symm
  · show Continuous fun x => y * unitizationAction α (HaarLabel.groupValue x) (c j b)
    exact continuous_const.mul ((IsometricAction.StronglyContinuous.continuous_orbit
      (α := unitizationAction α) (c j b)).comp HaarLabel.continuous_groupValue)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    show ‖y * unitizationAction α (HaarLabel.groupValue x) (c j b)‖ ≤ ‖c j b‖ * ‖y‖
    rw [mul_comm ‖c j b‖]
    exact (norm_mul_le _ _).trans_eq (by rw [(unitizationAction α).norm_apply])

theorem integral_cons_slice (p : Matrix κ κ B) (n : ℕ) (x : HaarLabel G)
    {T : Set (Fin (n + 1) → HaarLabel G)} (hT : MeasurableSet T) (a b : κ) :
    (∫ v, T.indicator (fun u => word α p (n + 1) u a b) (Fin.cons x v) ∂wordMeasure ν n) =
      ∑ k, taggedCoefficient α (p a k) x * unitizationAction α (HaarLabel.groupValue x)
        (∫ v in {v | (Fin.cons x v : Fin (n + 1) → HaarLabel G) ∈ T}, word α p n v k b ∂wordMeasure ν n) := by
  have hTx : MeasurableSet {v | (Fin.cons x v : Fin (n + 1) → HaarLabel G) ∈ T} := measurable_cons_right x hT
  let K : κ → A₁ →L[ℝ] A₁ := fun k =>
    ((ContinuousLinearMap.mul 𝕜 A₁ (taggedCoefficient α (p a k) x)).restrictScalars ℝ).comp
      (actionRCLM (unitizationAction α) (HaarLabel.groupValue x))
  have e : ∀ v, T.indicator (fun u => word α p (n + 1) u a b) (Fin.cons x v) =
      ∑ k, K k ({v | (Fin.cons x v : Fin (n + 1) → HaarLabel G) ∈ T}.indicator
        (fun v => word α p n v k b) v) := by
    intro v
    by_cases h : (Fin.cons x v : Fin (n + 1) → HaarLabel G) ∈ T
    · rw [indicator_of_mem h, word_cons_entry]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [indicator_of_mem (show v ∈ {v | (Fin.cons x v : Fin (n + 1) → HaarLabel G) ∈ T} from h)]
      rfl
    · rw [indicator_of_notMem h]
      simp only [indicator_of_notMem (show v ∉ {v | (Fin.cons x v : Fin (n + 1) → HaarLabel G) ∈ T} from h),
        map_zero, Finset.sum_const_zero]
  have hI : ∀ k ∈ Finset.univ, Integrable (fun v => K k ({v | (Fin.cons x v : Fin (n + 1) → HaarLabel G) ∈ T}.indicator
      (fun v => word α p n v k b) v)) (wordMeasure ν n) :=
    fun k _ => (K k).integrable_comp ((integrable_word_entry p n k b).indicator hTx)
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ hI]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(K k).integral_comp_comm ((integrable_word_entry p n k b).indicator hTx), integral_indicator hTx]
  rfl

theorem setIntegral_merge_zero (p : Matrix κ κ B) (hp : p * p = p) (n : ℕ)
    {T : Set (Fin (n + 1) → HaarLabel G)} (hT : MeasurableSet T) (a b : κ) :
    (∫ u in mergeAt (0 : Fin (n + 1)) ⁻¹' T, word α p (n + 2) u a b ∂wordMeasure ν (n + 2)) =
      ∫ v in T, word α p (n + 1) v a b ∂wordMeasure ν (n + 1) := by
  have hmT : MeasurableSet (mergeAt (0 : Fin (n + 1)) ⁻¹' T) := measurable_mergeAt 0 hT
  have I₃ : Integrable (fun z => (mergeAt (0 : Fin (n + 1)) ⁻¹' T).indicator (fun u => word α p (n + 2) u a b)
      (cons2Equiv n z)) (((ν).prod ν).prod (wordMeasure ν n)) :=
    ((measurePreserving_cons2Equiv ν n).integrable_comp_emb (cons2Equiv n).measurableEmbedding).mpr
      ((integrable_word_entry p (n + 2) a b).indicator hmT)
  have I₄ : Integrable (fun z => T.indicator (fun v => word α p (n + 1) v a b) (consEquiv n z))
      ((ν).prod (wordMeasure ν n)) :=
    ((measurePreserving_consEquiv ν n).integrable_comp_emb (consEquiv n).measurableEmbedding).mpr
      ((integrable_word_entry p (n + 1) a b).indicator hT)
  have key : ∀ w : Fin n → HaarLabel G,
      (∫ q, (mergeAt (0 : Fin (n + 1)) ⁻¹' T).indicator (fun u => word α p (n + 2) u a b)
        (cons2Equiv n (q, w)) ∂(ν).prod ν) =
      ∫ z, T.indicator (fun v => word α p (n + 1) v a b) (consEquiv n (z, w)) ∂ν := by
    intro w
    have hTw : MeasurableSet {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T} := measurable_cons_left w hT
    have hm : Measurable (fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) := HaarLabel.measurable_mul
    have e₁' : ∀ x y : HaarLabel G,
        (mergeAt (0 : Fin (n + 1)) ⁻¹' T).indicator (fun u => word α p (n + 2) u a b) (cons2Equiv n ((x, y), w)) =
        ((fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) ⁻¹'
            {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T}).indicator
          (fun q => ∑ j, (∑ k, taggedPairCoefficient α (p a k) (p k j) q) *
            unitizationAction α (HaarLabel.groupValue (HaarLabel.mul q.1 q.2)) (word α p n w j b)) (x, y) := by
      intro x y
      rw [cons2Equiv_apply]
      have hmem : (Fin.cons x (Fin.cons y w) : Fin (n + 2) → HaarLabel G) ∈ mergeAt (0 : Fin (n + 1)) ⁻¹' T ↔
          (Fin.cons (HaarLabel.mul x y) w : Fin (n + 1) → HaarLabel G) ∈ T := by
        rw [mem_preimage, mergeAt_zero_cons]
        rfl
      by_cases h : (Fin.cons (HaarLabel.mul x y) w : Fin (n + 1) → HaarLabel G) ∈ T
      · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem (show (x, y) ∈
          (fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) ⁻¹'
            {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T} from h), word_cons_cons_entry]
      · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem (show (x, y) ∉
          (fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) ⁻¹'
            {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T} from h)]
    have e₁ : ∀ q : HaarLabel G × HaarLabel G,
        (mergeAt (0 : Fin (n + 1)) ⁻¹' T).indicator (fun u => word α p (n + 2) u a b) (cons2Equiv n (q, w)) =
        ((fun q : HaarLabel G × HaarLabel G => HaarLabel.mul q.1 q.2) ⁻¹'
            {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T}).indicator
          (fun q => ∑ j, (∑ k, taggedPairCoefficient α (p a k) (p k j) q) *
            unitizationAction α (HaarLabel.groupValue (HaarLabel.mul q.1 q.2)) (word α p n w j b)) q :=
      fun q => e₁' q.1 q.2
    have e₂ : ∀ z, T.indicator (fun v => word α p (n + 1) v a b) (consEquiv n (z, w)) =
        {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T}.indicator (fun z => ∑ j, taggedCoefficient α (p a j) z *
          unitizationAction α (HaarLabel.groupValue z) (word α p n w j b)) z := by
      intro z
      rw [consEquiv_apply]
      by_cases h : (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T
      · rw [indicator_of_mem h,
          indicator_of_mem (show z ∈ {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T} from h),
          word_cons_entry]
      · rw [indicator_of_notMem h,
          indicator_of_notMem (show z ∉ {z | (Fin.cons z w : Fin (n + 1) → HaarLabel G) ∈ T} from h)]
    rw [integral_congr_ae (ae_of_all _ e₁), integral_congr_ae (ae_of_all _ e₂), integral_indicator (hm hTw),
      integral_indicator hTw]
    exact setIntegral_pair_merge p hp hTw (word α p n w) a b
  calc (∫ u in mergeAt (0 : Fin (n + 1)) ⁻¹' T, word α p (n + 2) u a b ∂wordMeasure ν (n + 2))
      = ∫ u, (mergeAt (0 : Fin (n + 1)) ⁻¹' T).indicator (fun u => word α p (n + 2) u a b) u
          ∂wordMeasure ν (n + 2) := (integral_indicator hmT).symm
    _ = ∫ z, (mergeAt (0 : Fin (n + 1)) ⁻¹' T).indicator (fun u => word α p (n + 2) u a b) (cons2Equiv n z)
          ∂((ν).prod ν).prod (wordMeasure ν n) :=
        ((measurePreserving_cons2Equiv ν n).integral_comp' _).symm
    _ = ∫ w, ∫ q, (mergeAt (0 : Fin (n + 1)) ⁻¹' T).indicator (fun u => word α p (n + 2) u a b)
          (cons2Equiv n (q, w)) ∂(ν).prod ν ∂wordMeasure ν n := integral_prod_symm _ I₃
    _ = ∫ w, ∫ z, T.indicator (fun v => word α p (n + 1) v a b) (consEquiv n (z, w)) ∂ν
          ∂wordMeasure ν n := integral_congr_ae (ae_of_all _ key)
    _ = ∫ z, T.indicator (fun v => word α p (n + 1) v a b) (consEquiv n z) ∂(ν).prod (wordMeasure ν n) :=
        (integral_prod_symm _ I₄).symm
    _ = ∫ v, T.indicator (fun v => word α p (n + 1) v a b) v ∂wordMeasure ν (n + 1) :=
        (measurePreserving_consEquiv ν n).integral_comp' _
    _ = ∫ v in T, word α p (n + 1) v a b ∂wordMeasure ν (n + 1) := integral_indicator hT

theorem setIntegral_merge_succ (p : Matrix κ κ B) {n : ℕ} (i : Fin (n + 1))
    (ih : ∀ T : Set (Fin (n + 1) → HaarLabel G), MeasurableSet T → ∀ a b : κ,
      (∫ u in mergeAt i ⁻¹' T, word α p (n + 2) u a b ∂wordMeasure ν (n + 2)) =
        ∫ v in T, word α p (n + 1) v a b ∂wordMeasure ν (n + 1))
    {T : Set (Fin (n + 2) → HaarLabel G)} (hT : MeasurableSet T) (a b : κ) :
    (∫ u in mergeAt i.succ ⁻¹' T, word α p (n + 3) u a b ∂wordMeasure ν (n + 3)) =
      ∫ v in T, word α p (n + 2) v a b ∂wordMeasure ν (n + 2) := by
  have hmT : MeasurableSet (mergeAt i.succ ⁻¹' T) := measurable_mergeAt i.succ hT
  have J₁ : Integrable (fun z => (mergeAt i.succ ⁻¹' T).indicator (fun u => word α p (n + 3) u a b)
      (consEquiv (n + 2) z)) ((ν).prod (wordMeasure ν (n + 2))) :=
    ((measurePreserving_consEquiv ν (n + 2)).integrable_comp_emb (consEquiv (n + 2)).measurableEmbedding).mpr
      ((integrable_word_entry p (n + 3) a b).indicator hmT)
  have J₂ : Integrable (fun z => T.indicator (fun v => word α p (n + 2) v a b) (consEquiv (n + 1) z))
      ((ν).prod (wordMeasure ν (n + 1))) :=
    ((measurePreserving_consEquiv ν (n + 1)).integrable_comp_emb (consEquiv (n + 1)).measurableEmbedding).mpr
      ((integrable_word_entry p (n + 2) a b).indicator hT)
  have key : ∀ x : HaarLabel G,
      (∫ u, (mergeAt i.succ ⁻¹' T).indicator (fun u => word α p (n + 3) u a b) (consEquiv (n + 2) (x, u))
        ∂wordMeasure ν (n + 2)) =
      ∫ v, T.indicator (fun v => word α p (n + 2) v a b) (consEquiv (n + 1) (x, v)) ∂wordMeasure ν (n + 1) := by
    intro x
    have hTx : MeasurableSet {v | (Fin.cons x v : Fin (n + 2) → HaarLabel G) ∈ T} := measurable_cons_right x hT
    have hset : {u | (Fin.cons x u : Fin (n + 3) → HaarLabel G) ∈ mergeAt i.succ ⁻¹' T} =
        mergeAt i ⁻¹' {v | (Fin.cons x v : Fin (n + 2) → HaarLabel G) ∈ T} := by
      ext u
      simp only [mem_ofPred_eq, mem_preimage, mergeAt_succ_cons]
    simp only [consEquiv_apply]
    rw [integral_cons_slice p (n + 2) x hmT a b, integral_cons_slice p (n + 1) x hT a b, hset]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih _ hTx k b]
  calc (∫ u in mergeAt i.succ ⁻¹' T, word α p (n + 3) u a b ∂wordMeasure ν (n + 3))
      = ∫ u, (mergeAt i.succ ⁻¹' T).indicator (fun u => word α p (n + 3) u a b) u ∂wordMeasure ν (n + 3) :=
        (integral_indicator hmT).symm
    _ = ∫ z, (mergeAt i.succ ⁻¹' T).indicator (fun u => word α p (n + 3) u a b) (consEquiv (n + 2) z)
          ∂(ν).prod (wordMeasure ν (n + 2)) :=
        ((measurePreserving_consEquiv ν (n + 2)).integral_comp' _).symm
    _ = ∫ x, ∫ u, (mergeAt i.succ ⁻¹' T).indicator (fun u => word α p (n + 3) u a b) (consEquiv (n + 2) (x, u))
          ∂wordMeasure ν (n + 2) ∂ν := integral_prod _ J₁
    _ = ∫ x, ∫ v, T.indicator (fun v => word α p (n + 2) v a b) (consEquiv (n + 1) (x, v))
          ∂wordMeasure ν (n + 1) ∂ν := integral_congr_ae (ae_of_all _ key)
    _ = ∫ z, T.indicator (fun v => word α p (n + 2) v a b) (consEquiv (n + 1) z)
          ∂(ν).prod (wordMeasure ν (n + 1)) := (integral_prod _ J₂).symm
    _ = ∫ v, T.indicator (fun v => word α p (n + 2) v a b) v ∂wordMeasure ν (n + 2) :=
        (measurePreserving_consEquiv ν (n + 1)).integral_comp' _
    _ = ∫ v in T, word α p (n + 2) v a b ∂wordMeasure ν (n + 2) := integral_indicator hT

theorem setIntegral_merge (p : Matrix κ κ B) (hp : p * p = p) (n : ℕ) : ∀ (i : Fin (n + 1))
    (T : Set (Fin (n + 1) → HaarLabel G)), MeasurableSet T → ∀ a b : κ,
    (∫ u in mergeAt i ⁻¹' T, word α p (n + 2) u a b ∂wordMeasure ν (n + 2)) =
      ∫ v in T, word α p (n + 1) v a b ∂wordMeasure ν (n + 1) := by
  induction n with
  | zero =>
    intro i
    refine Fin.cases ?_ (fun i => i.elim0) i
    exact fun T hT => setIntegral_merge_zero p hp 0 hT
  | succ m ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact fun T hT => setIntegral_merge_zero p hp (m + 1) hT
    · exact fun T hT => setIntegral_merge_succ p i (ih i) hT

variable [T2Space G]

theorem exists_entryMeasure (p : Matrix κ κ B) (n : ℕ) (i j : κ) :
    ∃ Q : VectorMeasure (Fin n → HaarLabel G) B,
      (∀ C, MeasurableSet C → Represents α μ (Q C) (wordMeasure ν n) (taggedEndpoint n)
        (C.indicator fun u => word α p n u i j)) ∧
      ∀ C, MeasurableSet C → ‖Q C‖ ≤ ∫ u in C, ‖word α p n u i j‖ ∂wordMeasure ν n :=
  exists_word_vectorMeasure n (fun u => word α p n u i j) (integrable_word_entry p n i j)
    (fun u hu => quotient_word p n u hu i j) (snd_word_star p n i j)

def pathMeasure (p : Matrix κ κ B) (n : ℕ) : NMeasure (Fin n → HaarLabel G) (Matrix κ κ B) :=
  matrixMeasure fun i j => (exists_entryMeasure p n i j).choose

theorem represents_pathMeasure (p : Matrix κ κ B) (n : ℕ) {C : Set (Fin n → HaarLabel G)}
    (hC : MeasurableSet C) (i j : κ) :
    Represents α μ (pathMeasure p n C i j) (wordMeasure ν n) (taggedEndpoint n)
      (C.indicator fun u => word α p n u i j) :=
  (exists_entryMeasure p n i j).choose_spec.1 C hC

theorem norm_pathMeasure_le (p : Matrix κ κ B) (n : ℕ) {C : Set (Fin n → HaarLabel G)}
    (hC : MeasurableSet C) :
    ‖pathMeasure p n C‖ ≤ ∫ u in C, ‖word α p n u‖ ∂wordMeasure ν n := by
  refine Ell1.matrix_norm_le (integral_nonneg fun _ => norm_nonneg _) fun i => ?_
  calc ∑ j, ‖pathMeasure p n C i j‖
      ≤ ∑ j, ∫ u in C, ‖word α p n u i j‖ ∂wordMeasure ν n :=
        Finset.sum_le_sum fun j _ => (exists_entryMeasure p n i j).choose_spec.2 C hC
    _ = ∫ u in C, ∑ j, ‖word α p n u i j‖ ∂wordMeasure ν n :=
        (integral_finsetSum _ fun j _ => (integrable_word_entry p n i j).norm.integrableOn).symm
    _ ≤ ∫ u in C, ‖word α p n u‖ ∂wordMeasure ν n :=
        setIntegral_mono (integrable_finsetSum _ fun j _ => (integrable_word_entry p n i j).norm).integrableOn
          (Integrable.norm (integrable_word p n)).integrableOn fun u => Ell1.matrix_row_sum_le _ i

theorem isFiniteMeasure_variation (p : Matrix κ κ B) (n : ℕ) :
    IsFiniteMeasure (VectorMeasure.variation (pathMeasure p n)) := by
  let ρ := (wordMeasure ν n).withDensity fun u => ‖word α p n u‖ₑ
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_iff.mpr
    (hasFiniteIntegral_iff_enorm.mp (Integrable.hasFiniteIntegral (integrable_word p n))).ne
  refine isFiniteMeasure_of_le ρ (VectorMeasure.variation_le_of_forall_enorm_le fun C hC => ?_)
  rw [← ofReal_norm, withDensity_apply _ hC,
    ← ofReal_integral_norm_eq_lintegral_enorm (Integrable.integrableOn (integrable_word p n))]
  exact ENNReal.ofReal_le_ofReal (norm_pathMeasure_le p n hC)

theorem pathMeasure_joint (p : Matrix κ κ B) (n n' : ℕ) {E : Set (Fin n → HaarLabel G)}
    {E' : Set (Fin n' → HaarLabel G)} (hE : MeasurableSet E) (hE' : MeasurableSet E') :
    pathMeasure p (n + n') (joint E E') = pathMeasure p n E * pathMeasure p n' E' := by
  ext i l
  refine Represents.unique (represents_pathMeasure p (n + n') (measurableSet_joint hE hE') i l) ?_
  have hk (k : κ) := Represents.mul (measurable_taggedEndpoint n) (measurable_taggedEndpoint n')
    ((integrable_word_entry p n i k).indicator hE) ((integrable_word_entry p n' k l).indicator hE')
    ((stronglyMeasurable_word_entry p n i k).indicator hE)
    ((stronglyMeasurable_word_entry p n' k l).indicator hE')
    (represents_pathMeasure p n hE i k) (represents_pathMeasure p n' hE' k l)
  have hs := Represents.sum Finset.univ (fun k _ => (pairProduct_integrable (unitizationAction α)
    (measurable_taggedEndpoint n) ((integrable_word_entry p n i k).indicator hE)
    ((integrable_word_entry p n' k l).indicator hE')
    ((stronglyMeasurable_word_entry p n i k).indicator hE)
    ((stronglyMeasurable_word_entry p n' k l).indicator hE')).2) (fun k _ => hk k)
  have h2 := hs.comp_equiv (splitEquiv n n') (measurePreserving_splitEquiv ν n n')
  have eh : ((fun z : (Fin n → HaarLabel G) × (Fin n' → HaarLabel G) =>
      HaarLabel.mul (taggedEndpoint n z.1) (taggedEndpoint n' z.2)) ∘ splitEquiv n n') =
      taggedEndpoint (n + n') := funext fun u => by
    change HaarLabel.mul (endpoint (List.ofFn fun i => u (Fin.castAdd n' i)))
      (endpoint (List.ofFn fun j => u (Fin.natAdd n j))) = endpoint (List.ofFn u)
    rw [List.ofFn_add, endpoint_append]
    rfl
  rw [eh] at h2
  rw [Matrix.mul_apply]
  refine fun S hS => (h2 S hS).trans (setIntegral_congr_fun (measurable_taggedEndpoint _ hS)
    fun u _ => ?_)
  change ∑ k, E.indicator (fun u => word α p n u i k) (fun i => u (Fin.castAdd n' i)) *
      unitizationAction α (HaarLabel.groupValue (taggedEndpoint n fun i => u (Fin.castAdd n' i)))
        (E'.indicator (fun u => word α p n' u k l) fun j => u (Fin.natAdd n j)) = _
  by_cases h1 : (fun i => u (Fin.castAdd n' i)) ∈ E
  · by_cases h3 : (fun j => u (Fin.natAdd n j)) ∈ E'
    · rw [indicator_of_mem (show u ∈ joint E E' from ⟨h1, h3⟩), word_append, Matrix.mul_apply]
      simp only [indicator_of_mem h1, indicator_of_mem h3]
      rfl
    · rw [indicator_of_notMem (show u ∉ joint E E' from fun h => h3 h.2)]
      simp only [indicator_of_notMem h3, map_zero, mul_zero, Finset.sum_const_zero]
  · rw [indicator_of_notMem (show u ∉ joint E E' from fun h => h1 h.1)]
    simp only [indicator_of_notMem h1, zero_mul, Finset.sum_const_zero]

theorem pathMeasure_merge (p : Matrix κ κ B) (hp : p * p = p) (n : ℕ) (i : Fin (n + 1))
    {E : Set (Fin (n + 1) → HaarLabel G)} (hE : MeasurableSet E) :
    pathMeasure p (n + 2) (mergeAt i ⁻¹' E) = pathMeasure p (n + 1) E := by
  ext a b
  refine Represents.unique (represents_pathMeasure p (n + 2) (measurable_mergeAt i hE) a b) fun S hS => ?_
  have hS' : MeasurableSet (taggedEndpoint (n + 1) ⁻¹' S ∩ E) := (measurable_taggedEndpoint (n + 1) hS).inter hE
  have hset : taggedEndpoint (n + 2) ⁻¹' S ∩ mergeAt i ⁻¹' E =
      mergeAt i ⁻¹' (taggedEndpoint (n + 1) ⁻¹' S ∩ E) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, taggedEndpoint_mergeAt]
  rw [represents_pathMeasure p (n + 1) hE a b S hS, setIntegral_indicator hE,
    setIntegral_indicator (measurable_mergeAt i hE), hset, setIntegral_merge p hp n i _ hS' a b]

def haarIncrements (p : Matrix κ κ B) (hp : p * p = p) [NormedAlgebra ℝ (Matrix κ κ B)] :
    Increments G (HaarLabel G) (Matrix κ κ B) where
  bar := labelBar G
  P := pathMeasure p
  finite := isFiniteMeasure_variation p
  prod _ _ _ _ hE hE' := pathMeasure_joint p _ _ hE hE'
  merge n i _ hE := pathMeasure_merge p hp n i hE

end Bost.Index.Haar
