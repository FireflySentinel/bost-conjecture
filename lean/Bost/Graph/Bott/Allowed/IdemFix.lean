module

public import Bost.Graph.Bott.Props

@[expose] public section


noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure WithLp Bost.LocallyCompact.HaarCrossedProduct

namespace Bost.Graph.Bott

universe u w

section Supp

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem supported_of_subset {S T : Set G} {a : LocallyCompact.HaarCrossedProduct α μ}
    (h : Supported S a) (hST : S ⊆ T) : Supported T a :=
  h.mono fun _ hg hgT => hg fun hgS => hgT (hST hgS)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] in
theorem supported_toMeasurable_iff {s : Set G} {a : LocallyCompact.HaarCrossedProduct α μ} :
    Supported (toMeasurable μ sᶜ)ᶜ a ↔ Supported s a := by
  refine ⟨fun h => supported_of_subset h fun g hg =>
    not_not.1 fun hgs => hg (subset_toMeasurable μ sᶜ hgs), fun h => ?_⟩
  have hm : MeasurableSet (Function.support fun g => a g) :=
    (Lp.stronglyMeasurable (show Lp A 1 μ from a)).measurableSet_support
  have h0 : μ (sᶜ ∩ Function.support fun g => a g) = 0 := by
    rw [Supported, ae_iff] at h
    exact measure_mono_null (fun g hg => not_imp.2 ⟨hg.1, hg.2⟩) h
  rw [Supported, ae_iff]
  refine measure_mono_null (fun g hg => ?_) ((measure_toMeasurable_inter_of_sfinite hm sᶜ).trans h0)
  obtain ⟨h1, h2⟩ := not_imp.1 hg
  exact ⟨not_not.1 h1, h2⟩

omit [IsScalarTower ℝ ℂ A] in
theorem isClosed_setOf_supported (s : Set G) :
    IsClosed {a : LocallyCompact.HaarCrossedProduct α μ | Supported s a} := by
  have he : {a : LocallyCompact.HaarCrossedProduct α μ | Supported s a} =
      {a | Supported (toMeasurable μ sᶜ)ᶜ a} :=
    Set.ext fun _ => supported_toMeasurable_iff.symm
  rw [he]
  exact isClosed_supported (measurableSet_toMeasurable μ sᶜ).compl

end Supp

section Alg

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] {X : Type*} [MulAction G X] {Q κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
  {z : κ → EFin X} {τ : Fin n → Q} {θ : ℝ} {x : Q → I}

local notation "L" => LocallyCompact.HaarCrossedProduct α μ
local notation "B" => Analytic.BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

theorem entry_add {S : Set G} {a b : B}
    (ha : ((ofLp a).fst ≠ 0 → (1 : G) ∈ S) ∧ Supported S (ofLp a).snd)
    (hb : ((ofLp b).fst ≠ 0 → (1 : G) ∈ S) ∧ Supported S (ofLp b).snd) :
    ((ofLp (a + b)).fst ≠ 0 → (1 : G) ∈ S) ∧ Supported S (ofLp (a + b)).snd := by
  rw [ofLp_add, Unitization.fst_add, Unitization.snd_add]
  refine ⟨fun h => ?_, supported_add ha.2 hb.2⟩
  by_cases h0 : (ofLp a).fst = 0
  · exact hb.1 (by rwa [h0, zero_add] at h)
  · exact ha.1 h0

omit [Fintype κ] [DecidableEq κ] in
theorem allowed_zero : Allowed α μ z τ θ x (0 : Matrix κ κ B) := fun _ _ => by
  rw [Matrix.zero_apply, ofLp_zero, Unitization.fst_zero, Unitization.snd_zero]
  exact ⟨fun h => (h rfl).elim, supported_zero _⟩

omit [Fintype κ] in
theorem allowed_one : Allowed α μ z τ θ x (1 : Matrix κ κ B) := fun i i' => by
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h
    rw [unitization_ofLp_one, Unitization.snd_one]
    exact ⟨fun _ => one_mem_matchSet_self z τ θ x i, supported_zero _⟩
  · rw [ofLp_zero, Unitization.fst_zero, Unitization.snd_zero]
    exact ⟨fun h => (h rfl).elim, supported_zero _⟩

omit [Fintype κ] [DecidableEq κ] in
theorem allowed_add {M N : Matrix κ κ B} (hM : Allowed α μ z τ θ x M)
    (hN : Allowed α μ z τ θ x N) : Allowed α μ z τ θ x (M + N) := fun i i' =>
  entry_add (hM i i') (hN i i')

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype κ] [DecidableEq κ] [IsScalarTower ℝ ℂ A] in
theorem allowed_neg {M : Matrix κ κ B} (hM : Allowed α μ z τ θ x M) :
    Allowed α μ z τ θ x (-M) := fun i i' => by
  rw [Matrix.neg_apply, ofLp_neg, Unitization.fst_neg, Unitization.snd_neg]
  have hs := supported_smul (-1 : ℂ) (hM i i').2
  rw [neg_one_smul] at hs
  exact ⟨fun h => (hM i i').1 (neg_ne_zero.1 h), hs⟩

omit [DecidableEq κ] in
theorem allowed_mul {M N : Matrix κ κ B} (hM : Allowed α μ z τ θ x M)
    (hN : Allowed α μ z τ θ x N) : Allowed α μ z τ θ x (M * N) := fun i i' => by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun b : B => ((ofLp b).fst ≠ 0 → (1 : G) ∈ matchSet z τ θ x i i') ∧
      Supported (matchSet z τ θ x i i') (ofLp b).snd) (fun _ _ => entry_add) ?_ fun k _ => ?_
  · rw [ofLp_zero, Unitization.fst_zero, Unitization.snd_zero]
    exact ⟨fun h => (h rfl).elim, supported_zero _⟩
  · rw [unitization_mul, Unitization.fst_mul, Unitization.snd_mul]
    refine ⟨fun h => ?_, supported_add (supported_add ?_ ?_) ?_⟩
    · obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
      simpa only [one_mul] using mul_mem_matchSet ((hM i k).1 ha) ((hN k i').1 hb)
    · by_cases ha : (ofLp (M i k)).fst = 0
      · rw [ha, zero_smul]
        exact supported_zero _
      · exact supported_smul _ (supported_of_subset (hN k i').2 fun g hg => by
          simpa only [one_mul] using mul_mem_matchSet ((hM i k).1 ha) hg)
    · by_cases hb : (ofLp (N k i')).fst = 0
      · rw [hb, zero_smul]
        exact supported_zero _
      · exact supported_smul _ (supported_of_subset (hM i k).2 fun g hg => by
          simpa only [mul_one] using mul_mem_matchSet hg ((hN k i').1 hb))
    · exact supported_mul (hM i k).2 (hN k i').2 fun _ hg _ hh => mul_mem_matchSet hg hh

variable (α μ z τ θ x) in
def allowedSubring : Subring (Matrix κ κ B) where
  carrier := {M | Allowed α μ z τ θ x M}
  mul_mem' := allowed_mul
  one_mem' := allowed_one
  add_mem' := allowed_add
  zero_mem' := allowed_zero
  neg_mem' := allowed_neg

omit [Fintype κ] [DecidableEq κ] in
theorem isClosed_allowed : IsClosed {M : Matrix κ κ B | Allowed α μ z τ θ x M} := by
  have hfst : Continuous fun b : B => (ofLp b).fst := (Analytic.scalarQuotient ℂ : B →A[ℂ] ℂ).continuous
  have hsnd : Continuous fun b : B => (ofLp b).snd :=
    continuous_snd.comp ((homeomorphProd 1 ℂ L).continuous.comp
      (uniformEquiv_unitization_addEquiv_prod ℂ L).continuous)
  simp only [Allowed, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun i => isClosed_iInter fun i' => IsClosed.inter ?_ ?_
  · by_cases h : (1 : G) ∈ matchSet z τ θ x i i'
    · simp only [h, imp_true_iff, Set.ofPred_true, isClosed_univ]
    · simp only [h, imp_false, not_not]
      exact isClosed_eq (hfst.comp (continuous_apply_apply i i')) continuous_const
  · exact (isClosed_setOf_supported _).preimage (hsnd.comp (continuous_apply_apply i i'))

theorem allowed_idemFix {M : Matrix κ κ B} (hM : Allowed α μ z τ θ x M) :
    Allowed α μ z τ θ x (idemFix M) := by
  let S := allowedSubring α μ z τ θ x
  have hM' : M ∈ S := hM
  have hy : M - M * M ∈ S := S.sub_mem hM' (S.mul_mem hM' hM')
  have ht : hT (M - M * M) ∈ S := by
    unfold hT
    show (∑' m, tc m • (M - M * M) ^ m) ∈ S
    by_cases hs : Summable fun m => tc m • (M - M * M) ^ m
    · exact isClosed_allowed.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s =>
        S.sum_mem fun m _ => S.nsmul_mem (S.pow_mem hy m) (tc m))
    · rw [tsum_eq_zero_of_not_summable hs]
      exact S.zero_mem
  exact S.add_mem hM' (S.mul_mem (S.sub_mem (S.add_mem hM' hM') S.one_mem) ht)

end Alg

theorem allowedIdemFix : AllowedIdemFix.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ α _ X _ κ _ _ Q n pos τ θ x M hM _
  exact allowed_idemFix hM

end Bost.Graph.Bott
