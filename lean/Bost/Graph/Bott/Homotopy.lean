module

public import Bost.Graph.Bott.Estimates

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator Topology.Homotopy
open Matrix MeasureTheory MeasureTheory.Measure WithLp ContinuousMap

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

universe u w
variable {L : Type u} [NonUnitalNormedRing L] [NormedSpace ℂ L] [IsScalarTower ℂ L L]
  [SMulCommClass ℂ L L] [CompleteSpace L] {X : Type*} {K N : ℕ}

local notation "R" => Analytic.BanachUnitization ℂ L

theorem tower_path (hC : TowerContinuous.{u}) (hMap : TowerMap.{u})
    (hE : TowerExact.{u}) (hB : TowerBoundary.{u}) (hK : ClassIter.{u})
    (w : Fin N → EFin X) (a e : Matrix (Fin N) (Fin N) R) (hcorr : e * e = e)
    (hdef1 : ∀ (t : I) (x : axis ℂ 0 (K + 1) → I),
      4 * ‖tower (LB K) a (shT K w t) (K + 1) x -
        tower (LB K) a (shT K w t) (K + 1) x * tower (LB K) a (shT K w t) (K + 1) x‖ < 1)
    (hdef2 : ∀ (t : I) (x : axis ℂ 0 (K + 1) → I),
      4 * ‖tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x -
        tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x *
          tower (LB K) (a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x‖ < 1) :
      ∃ (P : C(axis ℂ 0 (K+1) → I, Idempotent R (Idx (Fin N) (K+1))))
        (hP : ∀ x ∈ Cube.boundary (axis ℂ 0 (K+1)), P x = scalarFamily P x),
        (∀ x, (P x).val = idemFix (tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x)) ∧
        classAt (𝕜 := ℂ) (j := 0) K (pairDifferenceCube P (scalarFamily P) hP) +
          Statement.idempotentClass ℂ (scalarPart e) (scalarPart_idem hcorr) =
          Statement.idempotentClass ℂ e hcorr := by
  have hL5 := LB_ge K
  have cont1 : Continuous fun p : I × (axis ℂ 0 (K + 1) → I) =>
      tower (LB K) a (shT K w p.1) (K + 1) p.2 :=
    hC (LB K) (fun _ : I => a) (fun t => shT K w t) continuous_const
      (fun k i => by unfold shT; fun_prop) (K + 1)
  have cont2 : Continuous fun p : I × (axis ℂ 0 (K + 1) → I) =>
      tower (LB K) (a + ((p.1 : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) p.2 :=
    hC (LB K) (fun t : I => a + ((t : ℝ) : ℂ) • (e - a)) (fun _ _ _ => 0)
      (continuous_line a e) (fun _ _ => continuous_const) (K + 1)
  let F1 : C(I × (axis ℂ 0 (K + 1) → I),
      Idempotent R (Idx (Fin N) (K + 1))) :=
    ⟨fun p => ⟨idemFix (tower (LB K) a (shT K w p.1) (K + 1) p.2),
      idemFix_mul_self (hdef1 p.1 p.2)⟩,
      (continuous_idemFix_comp cont1 fun p => hdef1 p.1 p.2).subtype_mk _⟩
  let F2 : C(I × (axis ℂ 0 (K + 1) → I),
      Idempotent R (Idx (Fin N) (K + 1))) :=
    ⟨fun p => ⟨idemFix (tower (LB K) (a + ((p.1 : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) p.2),
      idemFix_mul_self (hdef2 p.1 p.2)⟩,
      (continuous_idemFix_comp cont2 fun p => hdef2 p.1 p.2).subtype_mk _⟩
  let P := F1.comp ⟨fun x => ((0 : I), x), by fun_prop⟩
  let Q0 := F1.comp ⟨fun x => ((1 : I), x), by fun_prop⟩
  let Qe := F2.comp ⟨fun x => ((1 : I), x), by fun_prop⟩
  have hshb := shift_bounds K w
  have hbd1 : ∀ t, ∀ x ∈ Cube.boundary (axis ℂ 0 (K + 1)), F1 (t, x) = scalarFamily F1 (t, x) :=
    fun t x hx => Subtype.ext
      (scalarPart_idemFix (hdef1 t x) (hB (LB K) a _ (hshb t) (K + 1) x hx)).symm
  have hbd2 : ∀ t, ∀ x ∈ Cube.boundary (axis ℂ 0 (K + 1)), F2 (t, x) = scalarFamily F2 (t, x) :=
    fun t x hx => Subtype.ext (scalarPart_idemFix (hdef2 t x)
      (hB (LB K) _ (fun _ _ => 0) (fun _ _ => ⟨le_rfl, by linarith⟩) (K + 1) x hx)).symm
  have h01 : ∀ x, F2 (0, x) = Q0 x := by
    intro x
    apply Subtype.ext
    change idemFix (tower (LB K) (a + (((0 : I) : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x) =
      idemFix (tower (LB K) a (shT K w ((1 : I) : ℝ)) (K + 1) x)
    have h1 : a + (((0 : I) : ℝ) : ℂ) • (e - a) = a := by simp
    have h2 : shT K w ((1 : I) : ℝ) = fun _ _ => 0 := by
      funext k i
      simp [shT]
    rw [h1, h2]
  let e' : Idempotent R (Fin N) := ⟨e, hcorr⟩
  let f' : Idempotent R (Fin N) := ⟨scalarPart e, scalarPart_idem hcorr⟩
  have hQe : Qe = iterC (LB K) e' (K + 1) := by
    ext1 x
    apply Subtype.ext
    change idemFix (tower (LB K) (a + (((1 : I) : ℝ) : ℂ) • (e - a)) (fun _ _ => 0) (K + 1) x) = _
    have h1 : a + (((1 : I) : ℝ) : ℂ) • (e - a) = e := by simp
    rw [h1]
    rw [show e = e'.val from rfl, hE (LB K) e' (fun _ _ => 0) (fun _ _ => rfl) (K + 1) x]
    exact idemFix_of_idem (iterC (LB K) e' (K + 1) x).property
  have hsQe : scalarFamily Qe = iterC (LB K) f' (K + 1) := by
    rw [hQe]
    ext1 x
    apply Subtype.ext
    change scalarPart (iterC (LB K) e' (K + 1) x).val = (iterC (LB K) f' (K + 1) x).val
    rw [← hE (LB K) e' (fun _ _ => 0) (fun _ _ => rfl) (K + 1) x,
      ← hE (LB K) f' (fun _ _ => 0) (fun _ _ => rfl) (K + 1) x]
    exact hMap scalarHom scalarHom_algebraMap (LB K) e (fun _ _ => 0) (K + 1) x
  have hbdI : ∀ x ∈ Cube.boundary (axis ℂ 0 (K + 1)),
      iterC (LB K) e' (K + 1) x = iterC (LB K) f' (K + 1) x := by
    intro x hx
    rw [← hQe, ← hsQe]
    exact hbd2 1 x hx
  refine ⟨P, (fun x hx => hbd1 0 x hx), (fun _ => rfl), ?_⟩
  have step1 := classAt_pairDifferenceCube_homotopy' K
    (p := P) (q := scalarFamily P) (p' := Q0) (q' := scalarFamily Q0)
    (fun x hx => hbd1 0 x hx) (fun x hx => hbd1 1 x hx)
    F1 (scalarFamily F1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hbd1
  have step2 := classAt_pairDifferenceCube_homotopy' K
    (p := Q0) (q := scalarFamily Q0) (p' := Qe) (q' := scalarFamily Qe)
    (fun x hx => hbd1 1 x hx) (fun x hx => hbd2 1 x hx)
    F2 (scalarFamily F2) h01 (fun x => Subtype.ext (congrArg scalarPart (congrArg Subtype.val (h01 x))))
    (fun _ => rfl) (fun _ => rfl) hbd2
  have step3 := classAt_pairDifferenceCube_congr K hQe hsQe (fun x hx => hbd2 1 x hx) hbdI
  have step4 := hK (LB K) (by linarith) e' f' K hbdI
  rw [step1, step2, step3, step4]
  exact sub_add_cancel _ _

end Bost.Graph.Bott
