module

public import Bost.Graph.Bott.Props

public section

noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure WithLp

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec Bost.Analytic Bost.LocallyCompact.HaarCrossedProduct

universe u w

namespace Propagation

variable {G A X : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] [PseudoMetricSpace X] [MulAction G X]

local notation "B" => BanachUnitization ℂ (LocallyCompact.HaarCrossedProduct α μ)

theorem entry_smul {x y : X} {r : ℝ} {a : B} (c : ℂ) (h : EntryPropagation x y r a) :
    EntryPropagation x y r (c • a) := by
  refine ⟨h.1.imp_left fun h0 => ?_, ?_⟩
  · rw [map_smul, h0, smul_zero]
  · exact supported_smul c h.2

variable {ι : Type*}

theorem prop_zero (z : ι → X) (r : ℝ) : Propagates z r (0 : Matrix ι ι B) :=
  fun _ _ => ⟨Or.inl (map_zero _), supported_zero _⟩

theorem prop_skron {κ : Type*} {z : ι → X} {r : ℝ} {M : Matrix ι ι B} (e : Matrix κ κ ℂ)
    (hM : Propagates z r M) : Propagates (fun x : ι × κ => z x.1) r (skron M e) :=
  fun x y => entry_smul _ (hM x.1 y.1)

variable [Fintype ι]

theorem prop_flat {z : ι → X} {r : ℝ}
    {M : Matrix (Fin 2) (Fin 2) (Matrix (ι × Fin cdim) (ι × Fin cdim) B)}
    (h : ∀ s t, Propagates (fun x : ι × Fin cdim => z x.1) r (M s t)) :
    Propagates (fun x : ι × BI ℂ => z x.1) r (flat M) := by
  rintro ⟨i, s, c⟩ ⟨j, t, d⟩
  exact h s t (i, c) (j, d)

theorem prop_flat2 {z : ι → X} {r : ℝ} {p q p' q' : Matrix (ι × Fin cdim) (ι × Fin cdim) B}
    (hp : Propagates (fun x : ι × Fin cdim => z x.1) r p)
    (hq : Propagates (fun x : ι × Fin cdim => z x.1) r q)
    (hp' : Propagates (fun x : ι × Fin cdim => z x.1) r p')
    (hq' : Propagates (fun x : ι × Fin cdim => z x.1) r q') :
    Propagates (fun x : ι × BI ℂ => z x.1) r (flat !![p, q; p', q']) :=
  prop_flat fun s t => by fin_cases s <;> fin_cases t <;> assumption

variable [DecidableEq ι] [IsIsometricSMul G X]

omit [Fintype ι] [DecidableEq ι] [IsIsometricSMul G X] in
theorem prop_sub {z : ι → X} {r : ℝ} {M N : Matrix ι ι B} (hM : Propagates z r M)
    (hN : Propagates z r N) : Propagates z r (M - N) := by
  rw [sub_eq_add_neg]
  exact hM.add hN.neg

omit [Fintype ι] [IsIsometricSMul G X] in
theorem prop_diagR (z : ι → X) (D : ι → ℝ) : Propagates z 0 (diagR D : Matrix ι ι B) := by
  intro i j
  have h : (diagR D : Matrix ι ι B) i j = (D i : ℂ) • (1 : Matrix ι ι B) i j := by
    by_cases hij : i = j
    · subst hij
      simp [diagR, Algebra.algebraMap_eq_smul_one]
    · simp [diagR, hij]
  rw [h]
  exact entry_smul _ (Propagates.one z i j)

theorem prop_bottU {z : ι → X} {r : ℝ} (hr : 0 ≤ r) {v : Matrix ι ι B} (hv : Propagates z r v)
    (D : ι → ℝ) (y : Matrix (Fin cdim) (Fin cdim) ℂ) :
    Propagates (fun x : ι × Fin cdim => z x.1) r (bottU v D y) :=
  ((Propagates.one _).mono hr).add
    (prop_skron _ (((prop_diagR z D).mul hv).mono (zero_add r).le))

theorem prop_clutchE {z : ι → X} {r : ℝ} (hr : 0 ≤ r) {v : Matrix ι ι B}
    (hv : Propagates z r v) (D : ι → ℝ) (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    Propagates (fun x : ι × BI ℂ => z x.1) (6 * r) (clutchE v D Y Y') := by
  have hU := prop_bottU hr hv D Y
  have hU' := prop_bottU hr hv D Y'
  have h1 : Propagates (fun x : ι × Fin cdim => z x.1) 0 (1 : Matrix (ι × Fin cdim) (ι × Fin cdim) B) :=
    Propagates.one _
  have h0 (s : ℝ) : Propagates (fun x : ι × Fin cdim => z x.1) s
      (0 : Matrix (ι × Fin cdim) (ι × Fin cdim) B) :=
    prop_zero _ s
  have hE1 := prop_flat2 (h1.mono hr) hU (h0 r) (h1.mono hr)
  have hE2 := prop_flat2 (h1.mono hr) (h0 r) hU'.neg (h1.mono hr)
  have hJ := prop_flat2 (h0 0) h1.neg h1 (h0 0)
  have hP := prop_flat2 h1 (h0 0) (h0 0) (h0 0)
  have hJ' := prop_flat2 (h0 0) h1 h1.neg (h0 0)
  have hF1 := prop_flat2 (h1.mono hr) hU.neg (h0 r) (h1.mono hr)
  have hF2 := prop_flat2 (h1.mono hr) (h0 r) hU' (h1.mono hr)
  have h := ((((hE1.mul hE2).mul hE1).mul hJ).mul hP).mul (((hJ'.mul hF1).mul hF2).mul hF1)
  unfold clutchE
  rw [clutch, wMat, wInv]
  simp only [map_mul]
  exact h.mono (by linarith)

theorem prop_step {z : ι → X} {r : ℝ} (hr : 0 ≤ r) {v : Matrix ι ι B} (hv : Propagates z r v)
    (D H : ι → ℝ) (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    Propagates (fun x : ι × BI ℂ => z x.1) (6 * r) (step v D H Y Y') := by
  have hb : Propagates (fun x : ι × BI ℂ => z x.1) 0 (baseE : Matrix (ι × BI ℂ) (ι × BI ℂ) B) :=
    prop_skron _ (Propagates.one z)
  have hH : Propagates (fun x : ι × BI ℂ => z x.1) 0
      (diagR (fun κ : ι × BI ℂ => H κ.1) : Matrix (ι × BI ℂ) (ι × BI ℂ) B) :=
    prop_diagR _ _
  have h := (hH.mul (prop_sub (prop_clutchE hr hv D Y Y') (hb.mono (by linarith)))).mul hH
  exact (hb.mono (by linarith)).add (h.mono (by linarith))

end Propagation

open Propagation in
theorem towerPropagates : TowerPropagates.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ α _ Y _ _ _ ι _ _ z r hr a ha ρ sh k
  induction k with
  | zero =>
    intro x
    rw [pow_zero, one_mul]
    exact ha
  | succ k ih =>
    intro x
    rw [pow_succ, mul_comm _ (6 : ℝ), mul_assoc]
    exact prop_step (mul_nonneg (pow_nonneg (by norm_num) k) hr) (ih (pairLeft x)) _ _ _ _

end Bost.Graph.Bott
