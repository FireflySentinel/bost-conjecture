module

public import Bost.LieQuotient.Cartan.Rigid
public import Bost.LieQuotient.Cartan.Killing
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Matrix Filter Topology

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

theorem continuous_hs : Continuous (hs : Br n → ℝ) := by
  have hev : ∀ x : Vec n, Continuous fun c : Br n => c x := fun x =>
    (ContinuousLinearMap.apply ℝ (Vec n →L[ℝ] Vec n) x).continuous
  show Continuous fun c : Br n => ∑ i, ∑ j, ∑ m, c (Pi.single i 1) (Pi.single j 1) m ^ 2
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun m _ =>
      ((continuous_apply m).comp ((hev _).clm_apply continuous_const)).pow 2

theorem sq_le_hs (d : Br n) (i j m : Fin n) : d (Pi.single i 1) (Pi.single j 1) m ^ 2 ≤ hs d := by
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i' => ∑ j', ∑ m', d (Pi.single i' 1) (Pi.single j' 1) m' ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j' => ∑ m', d (Pi.single i 1) (Pi.single j' 1) m' ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun m' => d (Pi.single i 1) (Pi.single j 1) m' ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ m)

theorem br_apply_eq_sum (d : Br n) (x y : Vec n) :
    d x y = ∑ i, ∑ j, (x i * y j) • d (Pi.single i 1) (Pi.single j 1) := by
  conv_lhs =>
    rw [← (Pi.basisFun ℝ (Fin n)).sum_repr x, ← (Pi.basisFun ℝ (Fin n)).sum_repr y]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem norm_le_of_forall (d : Br n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖d (Pi.single i 1) (Pi.single j 1)‖ ≤ B) : ‖d‖ ≤ n * n * B := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
  rw [br_apply_eq_sum]
  calc ‖∑ i, ∑ j, (x i * y j) • d (Pi.single i 1) (Pi.single j 1)‖
      ≤ ∑ i, ∑ j, ‖(x i * y j) • d (Pi.single i 1) (Pi.single j 1)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖x‖ * ‖y‖ * B := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, norm_mul]
        exact mul_le_mul (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y j) (norm_nonneg _)
          (norm_nonneg _)) (h i j) (norm_nonneg _) (by positivity)
    _ = n * n * B * ‖x‖ * ‖y‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

def orbitSL (c : Br n) : Set (Br n) :=
  {d | ∃ g : GL (Fin n) ℝ, |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧ rho g c = d}

theorem isClosed_orbitSL (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) :
    IsClosed (orbitSL c) := by
  refine isClosed_of_closure_subset fun d hd => ?_
  have hsub : orbitSL c ⊆ {d | IsLieBr d} ∩ {d | (killingMat d).det = (killingMat c).det} := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨hc.rho g, by rw [Set.mem_ofPred_eq, det_killingMat_rho, (abs_det_eq_one_iff g).mp hg,
      mul_one]⟩
  obtain ⟨hdL, hdK⟩ := closure_minimal hsub (isClosed_isLieBr.inter
    (isClosed_eq continuous_killingMat.matrix_det continuous_const)) hd
  have hdK : (killingMat d).det = (killingMat c).det := hdK
  have hdK' : (killingMat d).det ≠ 0 := by rwa [hdK]
  obtain ⟨_, he, g1, -, rfl⟩ := mem_closure_iff_nhds.mp hd _ (rigid d hdL hdK')
  obtain ⟨g', hg'⟩ := he (hc.rho g1)
  have hd' : rho (g'⁻¹ * g1) c = d := by
    rw [rho_mul, ← hg', ← rho_mul, inv_mul_cancel, rho_one]
  exact ⟨g'⁻¹ * g1, abs_det_eq_one_of_det_killingMat_eq hK (by rw [hd', hdK]), hd'⟩

theorem exists_min (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) :
    ∃ h : GL (Fin n) ℝ, ∀ g : GL (Fin n) ℝ, |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
      hs (rho h c) ≤ hs (rho g (rho h c)) := by
  have hcS : c ∈ orbitSL c ∩ {d | hs d ≤ hs c} :=
    ⟨⟨1, by simp, rho_one c⟩, show hs c ≤ hs c from le_rfl⟩
  have hSc : IsCompact (orbitSL c ∩ {d | hs d ≤ hs c}) := by
    have hcl : IsClosed (orbitSL c ∩ {d | hs d ≤ hs c}) :=
      (isClosed_orbitSL c hc hK).inter (isClosed_le continuous_hs continuous_const)
    have : FiniteDimensional ℝ (Br n) := ContinuousLinearMap.finiteDimensional
    have : ProperSpace (Br n) := FiniteDimensional.proper_real (Br n)
    have hball : IsCompact (Metric.closedBall (0 : Br n) (n * n * √(hs c))) :=
      isCompact_closedBall _ _
    refine hball.of_isClosed_subset hcl fun d hd =>
      (mem_closedBall_zero_iff (E := Br n)).mpr ?_
    refine norm_le_of_forall d (Real.sqrt_nonneg _) fun i j =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun m => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt ((sq_le_hs d i j m).trans hd.2)
  obtain ⟨_, ⟨⟨h, hh, rfl⟩, -⟩, hmin⟩ :=
    hSc.exists_isMinOn ⟨c, hcS⟩ continuous_hs.continuousOn
  refine ⟨h, fun g hg => ?_⟩
  rw [← rho_mul]
  by_cases hle : hs (rho (g * h) c) ≤ hs c
  · exact isMinOn_iff.mp hmin _
      ⟨⟨g * h, by rw [Units.val_mul, Matrix.det_mul, abs_mul, hg, hh, one_mul], rfl⟩, hle⟩
  · exact (isMinOn_iff.mp hmin _ hcS).trans (not_le.mp hle).le

end Bost.LieQuotient.Cartan
