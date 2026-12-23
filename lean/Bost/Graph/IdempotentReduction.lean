module

public import Bost.Graph.PairVanishing
public import Bost.Graph.Degrees.Classes
public import Bost.Graph.Bott.Assembly
public import Bost.Graph.Coset.Setup
public import Bost.Graph.Truncation.Proof

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator
open Bost.TopK Bost.Spec Bost.Analytic Bost.Finite Bost.Statement Bost.Graph.Bott
open MeasureTheory MeasureTheory.Measure Filter Topology

namespace Bost.Graph

universe u w


theorem map_idempotentClass {R D : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [NormedRing D] [NormedAlgebra ℂ D] (f : R →A[ℂ] D) {n : ℕ}
    (p : Matrix (Fin n) (Fin n) R) (hp : p * p = p)
    (q : Matrix (Fin n) (Fin n) D) (hq : q * q = q) (he : onMatrix f p = q) :
    TopK.map f 0 (idempotentClass ℂ p hp) = idempotentClass ℂ q hq := by
  have h : onProj f (idempotentProjection p hp) = idempotentProjection q hq := by
    apply Subtype.ext
    change onMatrix f (Matrix.fromBlocks 1 0 0 p) = Matrix.fromBlocks 1 0 0 q
    rw [onBlocks, map_one, map_zero, he]
  exact (Degrees.map_projClass f (idempotentProjection p hp)).trans (congrArg (projClass ℂ) h)

theorem range_of_scalar_correction {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] {n r : ℕ}
    (q : Matrix (Fin n) (Fin n) (BanachUnitization ℂ L)) (hq : q * q = q)
    (x y : TopK.K ℂ (BanachUnitization ℂ L) 0)
    (he : idempotentClass ℂ (scalarPart q) (scalarPart_idem hq) =
      idempotentClass ℂ q hq) (hxy : y = x)
    (hqr : idempotentClass ℂ q hq = y + idempotentClass ℂ (1 : Matrix (Fin r) (Fin r) (BanachUnitization ℂ L)) (mul_one 1)) :
    ∃ y : TopK.K ℂ ℂ 0, TopK.map (scalarSection ℂ) 0 y = x := by
  rw [hqr, hxy] at he
  let v := onMatrix (scalarQuotient ℂ) q
  have hv : v * v = v := (map_mul (onMatrix (scalarQuotient ℂ)) q q).symm.trans
    (congrArg (onMatrix (scalarQuotient ℂ)) hq)
  let u := (1 : Matrix (Fin r) (Fin r) ℂ)
  refine ⟨idempotentClass ℂ v hv - idempotentClass ℂ u (mul_one 1), ?_⟩
  rw [map_sub, map_idempotentClass _ v hv (scalarPart q) (scalarPart_idem hq) rfl,
    map_idempotentClass _ u (mul_one 1) 1 (mul_one 1) (map_one _), he, add_sub_cancel_right]

theorem defect_small {d v : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (hv : ∀ n, 0 ≤ v n)
    (hdecay : ∀ k : ℝ, 0 < k → Tendsto (fun n => d n * Real.exp (k * n)) atTop (𝓝 0))
    {C : ℝ} (hbound : ∀ᶠ n in atTop, v n ≤ Real.exp (C * n)) (c : ℕ) :
    ∀ᶠ n in atTop, d n * (c * (1 + v n) ^ c) < 1 := by
  let D := |C| + 1
  have hD : 0 < D := by unfold D; positivity
  have hC : C ≤ D := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have ht := (hdecay (D * (c + 1 : ℝ)) (by positivity)).mul_const ((c : ℝ) * 2 ^ c)
  rw [zero_mul] at ht
  filter_upwards [hbound, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  have h1 : 1 + v n ≤ 2 * Real.exp (D * n) := by
    rw [two_mul]
    exact add_le_add (Real.one_le_exp (by positivity))
      (hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))))
  have h2 : Real.exp (D * n) ^ c ≤ Real.exp (D * (c + 1 : ℝ) * n) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) n)]
  have hd' := hd n
  have hv' := hv n
  refine lt_of_le_of_lt ?_ hn'
  change _ ≤ d n * Real.exp (D * (c + 1 : ℝ) * n) * (c * 2 ^ c)
  calc
    _ ≤ d n * (c * (2 * Real.exp (D * n)) ^ c) := by gcongr
    _ = d n * Real.exp (D * n) ^ c * (c * 2 ^ c) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

private theorem scalar_class_of_vanishing
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {X : Type u} [MulAction G X]
    {A : Type w} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.StronglyContinuous]
    {N K : ℕ}
    {e : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ)} {hc : e * e = e}
    (s : BottResult (X := X) K (α := α) (μ := μ) e hc)
    (hb : classAt (𝕜 := ℂ) (j := 0) K (pairDifferenceCube s.P (scalarFamily s.P)
      fun x hx => (s.hP x (Or.inl hx)).symm) = 0) :
    idempotentClass ℂ (scalarPart e) (scalarPart_idem hc) = idempotentClass ℂ e hc := by
  have he := s.hClass
  rw [hb, zero_add] at he
  exact he

attribute [local irreducible] HomotopyGroup.commGroup in
private theorem bottResult_scalar_class (hC : CellsVanishing.{u,w})
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {X : Type u} [MulAction G X] (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    {A : Type w} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    (hV : ∀ S : Finset (EFin X), S.Nonempty → ∀ j : ℤ, Subsingleton (Analytic.NonUnitalK ℂ
      (I := LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α (labelStabilizer hX S))
        (Statement.subgroupMeasure μ (labelStabilizer hX S))) j))
    {N K : ℕ}
    {e : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ)} {hc : e * e = e}
    (s : BottResult (X := X) K (α := α) (μ := μ) e hc) :
    idempotentClass ℂ (scalarPart e) (scalarPart_idem hc) = idempotentClass ℂ e hc :=
  scalar_class_of_vanishing s (pairVanishing α μ (fun κ => s.w (orig (K+1) κ)) (tCoord (K+1))
    (thetaB K) s.P s.hP s.hAll
    (hC μ hX α hV (fun κ => s.w (orig (K+1) κ)) (tCoord (K+1)) (thetaB K) 0))

attribute [local irreducible] HomotopyGroup.commGroup in
theorem idempotentReduction (hT : TransferTheorem.{u, u, w})
    (hB : BottConstruction.{u, w}) (hC : CellsVanishing.{u, w}) :
    IdempotentReduction.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ _ α _ _ hG hV m p hp
  obtain ⟨X, hact, htrans, Γ, hX, hconn, hfin, hadj, hstab⟩ := cosetSetup hG
  obtain ⟨o⟩ := hconn.nonempty
  obtain ⟨p', hp', hint, hclass⟩ := truncation μ Γ hX hconn hfin hadj o α p hp
  obtain ⟨N, a, z, hprob, ⟨K, hcard⟩, hprop, ⟨C, hnorm⟩, hdec, hcorr⟩ :=
    hT μ Γ hX hconn hfin hadj o α p' hp' hint
  obtain ⟨δ, hδ, c, hbot⟩ := hB (X := X) μ α K
  have hdef := defect_small (v := fun n => matrixNorm (a n)) (d := fun n => defect (a n))
    (fun n => (norm_nonneg (a n * a n - a n)).trans (Bott.norm_le_matrixNorm (a n * a n - a n)))
    (fun n => (norm_nonneg (a n)).trans (Bott.norm_le_matrixNorm (a n))) hdec hnorm c
  obtain ⟨n, hn₁, hn₂, hc, r, hcr⟩ :=
    ((hprop.eventually (gt_mem_nhds hδ)).and (hdef.and hcorr)).exists
  obtain ⟨s⟩ := hbot (z n) (a n) (hprob n)
    (fun i => (hcard n i).trans (Nat.le_succ K)) hn₁ hn₂ hc
  have he := bottResult_scalar_class hC μ hX α
    (fun S hS j => (hV (labelStabilizer hX S) (hstab S hS) j).subsingletonK) s
  exact range_of_scalar_correction (r := r) (idempotentCorrection (a n)) hc
    (idempotentClass ℂ p hp) (idempotentClass ℂ p' hp') he hclass hcr


end Bost.Graph
