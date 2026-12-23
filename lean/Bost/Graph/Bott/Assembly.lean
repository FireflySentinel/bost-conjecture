module

public import Bost.Graph.Bott.Support
public import Bost.Graph.Bott.Homotopy

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator Topology.Homotopy
open Matrix MeasureTheory MeasureTheory.Measure WithLp ContinuousMap

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

universe u w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] {X : Type u} [MulAction G X]
  {A : Type w} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.StronglyContinuous]

structure BottResult (K : ℕ) {N : ℕ}
    (e : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ)) (hcorr : e * e = e) where
  w : Fin N → EFin X
  P : C(axis ℂ 0 (K+1) → I, Idempotent (Statement.TransferAlgebra α μ) (Idx (Fin N) (K+1)))
  hP : ∀ x ∈ Outside (tCoord (K+1)) (thetaB K), scalarFamily P x = P x
  hAll : ∀ x, Allowed α μ (fun κ => w (orig (K+1) κ)) (tCoord (K+1)) (thetaB K) x (P x).val
  hClass : classAt (𝕜 := ℂ) (j := 0) K (pairDifferenceCube P (scalarFamily P)
    fun x hx => (hP x (Or.inl hx)).symm) +
    Statement.idempotentClass ℂ (scalarPart e) (scalarPart_idem hcorr) =
    Statement.idempotentClass ℂ e hcorr

def BottConstruction : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {X : Type u} [MulAction G X]
    {A : Type w} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    (K : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℕ, ∀ {N : ℕ} (z : Fin N → X →₀ ℝ)
      (a : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ)),
      (∀ i, Statement.IsProbability (z i)) → (∀ i, (z i).support.card ≤ K + 1) →
      Statement.propagation z a < δ →
      Statement.defect a * (c * (1 + Statement.matrixNorm a) ^ c) < 1 →
      ∀ hcorr : Statement.idempotentCorrection a * Statement.idempotentCorrection a =
        Statement.idempotentCorrection a,
      Nonempty (BottResult (X := X) K (α:=α) (μ:=μ) (Statement.idempotentCorrection a) hcorr)

theorem small_shift_radius (K : ℕ) {r : ℝ} (hrδ : r < deltaB K) :
    LB K * (2 * ((K+1 : ℕ) : ℝ)) * 6 ^ (K+1) * r < 1/2 := by
  have h := LB_ge K
  have hLpos : 0 < LB K := by linarith
  have h1 : r * (8 * LB K * ((K : ℝ) + 1) * 6 ^ (K + 1)) < 1 := by
    have h2 := hrδ
    unfold deltaB at h2
    rwa [lt_div_iff₀ (by positivity)] at h2
  push_cast
  nlinarith

private theorem bottResult_of_bounds (hC : TowerContinuous.{max u w}) (hMap : TowerMap.{max u w})
    (hE : TowerExact.{max u w}) (hB : TowerBoundary.{max u w}) (hI : TowerIsolated.{max u w})
    (hK : ClassIter.{max u w}) (hP : TowerPropagates.{u, w}) (hA : AllowedIdemFix.{u, w})
    {N K : ℕ} (a e : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ)) (hcorr : e * e = e)
    (w : Fin N → EFin X)
    (hsupp' : ∀ i, (w i).val.support.ncard ≤ K + 1) {r : ℝ} (hr0 : 0 ≤ r) (hrδ : r < deltaB K)
    (hpr : LocallyCompact.HaarCrossedProduct.Propagates
      (fun i => (show LocallyCompact.ProbabilityPosition X from w i)) r a)
    (hdef1 : ∀ (t : I) (x : axis ℂ 0 (K + 1) → I),
      4 * ‖tower (LB K) a (shT K w t) (K + 1) x -
        tower (LB K) a (shT K w t) (K + 1) x * tower (LB K) a (shT K w t) (K + 1) x‖ < 1)
    (hdef2 : ∀ (t : I) (x : axis ℂ 0 (K + 1) → I),
      4 * ‖tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x -
        tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x *
          tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x‖ < 1) :
    Nonempty (BottResult (X := X) K (α := α) (μ := μ) e hcorr) := by
  obtain ⟨P,_,hv,hClass⟩ :=
    tower_path (K:=K) hC hMap hE hB hK w a e hcorr hdef1 hdef2
  have hOut : ∀ x ∈ Outside (tCoord (K + 1)) (thetaB K), scalarFamily P x = P x := by
    intro x hx
    apply Subtype.ext
    change scalarPart (P x).val = (P x).val
    rw [hv]
    exact shifted_scalar (a:=a) hB hI w hsupp' (hdef1 0) x hx
  refine ⟨⟨w,P,hOut,?_,?_⟩⟩
  · intro x
    rw [hv]
    exact shifted_allowed (a:=a) (K:=K) hI hP hA w hr0 hrδ hpr (hdef1 0) x
  exact hClass

theorem bottConstruction_of (hC : TowerContinuous.{max u w}) (hMap : TowerMap.{max u w})
    (hE : TowerExact.{max u w}) (hB : TowerBoundary.{max u w}) (hI : TowerIsolated.{max u w})
    (hD : TowerDefect.{max u w}) (hK : ClassIter.{max u w}) (hP : TowerPropagates.{u, w})
    (hW : EntryWitness.{u, w}) (hA : AllowedIdemFix.{u, w}) (hN : PropagationInput.{u, w}) :
    BottConstruction.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ X _ A _ α _ K
  obtain ⟨C, hCD⟩ := hD (K + 1)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 64 * C * 2 ^ C + C + 8 ≤ c := ⟨_, le_rfl⟩
  have hL5 := LB_ge K
  have hLpos : 0 < LB K := by linarith
  have hδ : 0 < deltaB K := by unfold deltaB; positivity
  refine ⟨deltaB K, hδ, c, ?_⟩
  intro N z a hz hsupp hprop hdef hcorr
  obtain ⟨w, r, hr0, hrδ, hwz, hpr⟩ := hN μ α z a (deltaB K) hz hprop
  have hεd : ‖a - a * a‖ ≤ Statement.defect a := by
    rw [norm_sub_rev]
    exact norm_le_matrixNorm _
  have hkey : ‖a - a * a‖ * (c * (1 + ‖a‖) ^ c) < 1 := by
    refine lt_of_le_of_lt ?_ hdef
    have h1 : (c : ℝ) * (1 + ‖a‖) ^ c ≤ c * (1 + Statement.matrixNorm a) ^ c := by
      gcongr
      exact norm_le_matrixNorm a
    exact mul_le_mul hεd h1 (by positivity) ((norm_nonneg _).trans hεd)
  obtain ⟨h8, hfirst, hsecond⟩ := bound_aux hc (norm_nonneg a) (norm_nonneg _) hkey
  have h4 : 4 * ‖a - a * a‖ < 1 := by linarith [norm_nonneg (a - a * a)]
  have he : Statement.idempotentCorrection a = idemFix a := Finite.idempotentCorrection_eq h4
  let e := Statement.idempotentCorrection a
  have hd : ‖e - a‖ ≤ (2 * ‖a‖ + 1) * (2 * ‖a - a * a‖) := by
    dsimp only [e]
    rw [he]
    exact norm_idemFix_sub_le' h8
  have hsupp' : ∀ i, (w i).val.support.ncard ≤ K + 1 := by
    intro i
    have hs : Function.support (w i).val = ↑(z i).support := by
      ext x
      simp [hwz i x, Finsupp.mem_support_iff]
    rw [hs, Set.ncard_coe_finset]
    exact hsupp i
  have hsmall := small_shift_radius K hrδ
  have hloc1 : ∀ t : I, ∀ x, TowerLocal (LB K) a (shT K w t) (K + 1) x := by
    intro t x
    have hs : |1 - (t : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    exact towerLocal_shift hP hW w r hr0 a hpr (LB K) (LB K) hLpos.le (1 - t) hs (K + 1) hsmall
      (K + 1) le_rfl x
  have hdef1 := shift_estimate w (C:=C) (K:=K) (a:=a) hCD hloc1 hfirst
  have hdef2 := path_estimate (C:=C) (K:=K) (a:=a) hCD hcorr h8 hd hsecond
  exact bottResult_of_bounds hC hMap hE hB hI hK hP hA a e hcorr w hsupp' hr0 hrδ hpr hdef1 hdef2

end Bost.Graph.Bott
