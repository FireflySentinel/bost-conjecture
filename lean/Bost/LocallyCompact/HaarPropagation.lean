module

public import Bost.LocallyCompact.HaarUnitizedTransport
public import Bost.LocallyCompact.FiniteCorrection
public import Bost.LocallyCompact.RelativeIndex
public import Mathlib.Topology.MetricSpace.IsometricSMul

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter WithLp Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def EntryPropagation (x y : X) (r : ℝ) (a : B) : Prop :=
  (scalarQuotient 𝕜 a = 0 ∨ dist x y ≤ r) ∧ Supported {g : G | dist x (g • y) ≤ r} (ofLp a).snd

def Propagates (z : ι → X) (r : ℝ) (M : Matrix ι ι B) : Prop :=
  ∀ i j, EntryPropagation (z i) (z j) r (M i j)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem supported_mono {S T : Set G} {a : HaarCrossedProduct α μ} (h : S ⊆ T) (ha : Supported S a) :
    Supported T a := ha.mono fun _ h₁ h₂ => h₁ fun h₃ => h₂ (h h₃)

omit [IsIsometricSMul G X] in
private theorem EntryPropagation.zero (x y : X) (r : ℝ) : EntryPropagation x y r (0 : B) :=
  ⟨Or.inl (map_zero _), supported_zero _⟩

omit [IsIsometricSMul G X] in
private theorem EntryPropagation.add {x y : X} {r : ℝ} {a b : B}
    (ha : EntryPropagation x y r a) (hb : EntryPropagation x y r b) : EntryPropagation x y r (a+b) := by
  refine ⟨?_, supported_add ha.2 hb.2⟩
  by_cases h : dist x y ≤ r
  · exact Or.inr h
  · exact Or.inl (by rw [map_add, ha.1.resolve_right h, hb.1.resolve_right h, add_zero])

private theorem EntryPropagation.mul {x y z : X} {r s : ℝ} {a b : B}
    (ha : EntryPropagation x y r a) (hb : EntryPropagation y z s b) : EntryPropagation x z (r+s) (a*b) := by
  constructor
  · rw [map_mul]
    rcases ha.1 with ha₀ | ha'
    · exact Or.inl (by rw [ha₀,zero_mul])
    rcases hb.1 with hb₀ | hb'
    · exact Or.inl (by rw [hb₀,mul_zero])
    · exact Or.inr ((dist_triangle _ _ _).trans (add_le_add ha' hb'))
  · change Supported {g : G | dist x (g • z) ≤ r+s} (((ofLp a) * (ofLp b)).snd)
    rw [Unitization.snd_mul]
    have h₁ : Supported {g : G | dist x (g • z) ≤ r+s} ((ofLp a).fst • (ofLp b).snd) := by
      rcases ha.1 with ha₀ | ha'
      · rw [show (ofLp a).fst = 0 from ha₀,zero_smul]
        exact supported_zero _
      · apply supported_smul
        exact supported_mono (fun g hg => (dist_triangle x y (g • z)).trans (add_le_add ha' hg)) hb.2
    have h₂ : Supported {g : G | dist x (g • z) ≤ r+s} ((ofLp b).fst • (ofLp a).snd) := by
      rcases hb.1 with hb₀ | hb'
      · rw [show (ofLp b).fst = 0 from hb₀,zero_smul]
        exact supported_zero _
      · apply supported_smul
        exact supported_mono (fun g hg => (dist_triangle x (g • y) (g • z)).trans
          (add_le_add hg (((isometry_smul X g).dist_eq y z).trans_le hb'))) ha.2
    have h₃ := supported_mul ha.2 hb.2 (u := {g : G | dist x (g • z) ≤ r+s}) (fun g hg h hh => by
      change dist x ((g*h) • z) ≤ r+s
      rw [mul_smul]
      exact (dist_triangle x (g • y) (g • (h • z))).trans
        (add_le_add hg (((isometry_smul X g).dist_eq y (h • z)).trans_le hh)))
    exact supported_add (supported_add h₁ h₂) h₃

theorem Propagates.mul {z : ι → X} {r s : ℝ} {M N : Matrix ι ι B}
    (hM : Propagates z r M) (hN : Propagates z s N) : Propagates z (r+s) (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  have hs (D : Finset ι) : EntryPropagation (z i) (z j) (r+s) (∑ k ∈ D, M i k*N k j) := by
    induction D using Finset.induction_on with
    | empty => simpa using EntryPropagation.zero (z i) (z j) (r+s)
    | insert k D hk ih =>
      rw [Finset.sum_insert hk]
      exact ((hM i k).mul (hN k j)).add ih
  exact hs Finset.univ

omit [Fintype ι] [DecidableEq ι] [IsIsometricSMul G X] in
theorem Propagates.mono {z : ι → X} {r s : ℝ} {M : Matrix ι ι B}
    (hM : Propagates z r M) (hrs : r ≤ s) : Propagates z s M := by
  intro i j
  exact ⟨(hM i j).1.imp_right (·.trans hrs), supported_mono (fun _ h => h.trans hrs) (hM i j).2⟩

omit [Fintype ι] [DecidableEq ι] [IsIsometricSMul G X] in
theorem Propagates.add {z : ι → X} {r : ℝ} {M N : Matrix ι ι B}
    (hM : Propagates z r M) (hN : Propagates z r N) : Propagates z r (M+N) :=
  fun i j => (hM i j).add (hN i j)

omit [Fintype ι] [DecidableEq ι] [IsIsometricSMul G X] in
theorem Propagates.neg {z : ι → X} {r : ℝ} {M : Matrix ι ι B}
    (hM : Propagates z r M) : Propagates z r (-M) := by
  intro i j
  rw [Matrix.neg_apply]
  refine ⟨(hM i j).1.imp_left (fun h => by rw [map_neg, h, neg_zero]), ?_⟩
  change Supported _ (-((ofLp (M i j)).snd))
  rw [← neg_one_smul 𝕜]
  exact supported_smul _ (hM i j).2

omit [IsIsometricSMul G X] in
omit [Fintype ι] [DecidableEq ι] in
theorem Propagates.nsmul {z : ι → X} {r : ℝ} {M : Matrix ι ι B}
    (hM : Propagates z r M) (n : ℕ) : Propagates z r (n • M) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    intro i j
    exact EntryPropagation.zero (z i) (z j) r
  | succ n ih => rw [succ_nsmul]; exact ih.add hM

omit [Fintype ι] [IsIsometricSMul G X] in
theorem Propagates.one (z : ι → X) : Propagates z 0 (1 : Matrix ι ι B) := by
  intro i j
  by_cases h : i=j
  · subst j
    rw [Matrix.one_apply_eq]
    exact ⟨Or.inr (by simp), supported_zero _⟩
  · rw [Matrix.one_apply_ne h]
    exact EntryPropagation.zero _ _ _

theorem Propagates.pow {z : ι → X} {r : ℝ} {M : Matrix ι ι B}
    (hM : Propagates z r M) (n : ℕ) : Propagates z ((n:ℝ)*r) (M^n) := by
  induction n with
  | zero => simpa using Propagates.one z
  | succ n ih => simpa [pow_succ, Nat.cast_succ, add_mul] using ih.mul hM

theorem Propagates.relativeIndex {z : ι → X} {r : ℝ} {e f R S : Matrix ι ι B} (hr : 0 ≤ r)
    (he : Propagates z 0 e) (hf : Propagates z 0 f)
    (hR : Propagates z r R) (hS : Propagates z r S) : Propagates z (r+r) (relativeIndex e f R S) := by
  have hR₂ : Propagates z (r+r) (R^2) := by simpa [pow_two] using hR.mul hR
  have h₁ : Propagates z (r+r) (e*(R^2+(1+R)*S)) := by
    simpa only [zero_add] using he.mul (hR₂.add (((Propagates.one z).mono hr).add hR |>.mul hS))
  have h₂ : Propagates z (r+r) (f*(S+(1-R^2))) := by
    rw [sub_eq_add_neg]
    simpa only [zero_add] using hf.mul
      ((hS.mono (le_add_of_nonneg_right hr)).add (((Propagates.one z).mono (by positivity)).add hR₂.neg))
  exact h₁.add h₂

theorem Propagates.finiteCorrection {z : ι → X} {r : ℝ} {M : Matrix ι ι B} (hr : 0 ≤ r)
    (hM : Propagates z r M) (b : ℕ) : Propagates z ((↑(2*b+1 : ℕ):ℝ)*r) (finiteCorrection M b) := by
  have h2 : Propagates z (r+r) (M-M*M) := by
    rw [sub_eq_add_neg]
    exact (hM.mono (by linarith)).add (hM.mul hM).neg
  have h1 : Propagates z r (M+M-1) := by
    rw [sub_eq_add_neg]
    exact (hM.add hM).add ((Propagates.one z).mono hr).neg
  have hs (D : Finset ℕ) (hD : ∀ k ∈ D, k ≤ b) :
      Propagates z ((b:ℝ)*(r+r)) (∑ k ∈ D, tc k • (M-M*M)^k) := by
    induction D using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      intro i j
      exact EntryPropagation.zero (z i) (z j) ((b:ℝ)*(r+r))
    | insert k D hk ih =>
      rw [Finset.sum_insert hk]
      have hm : (k:ℝ)*(r+r) ≤ (b:ℝ)*(r+r) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hD k (Finset.mem_insert_self ..)) (by positivity)
      exact ((h2.pow k).nsmul (tc k)).mono hm |>.add (ih fun j hj => hD j (Finset.mem_insert_of_mem hj))
  have hh := h1.mul (hs (Finset.range (b+1)) fun k hk => Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have he : r+(b:ℝ)*(r+r) = (↑(2*b+1 : ℕ):ℝ)*r := by push_cast; ring
  rw [← he]
  exact (hM.mono (le_add_of_nonneg_right (by positivity))).add hh

end Bost.LocallyCompact.HaarCrossedProduct
