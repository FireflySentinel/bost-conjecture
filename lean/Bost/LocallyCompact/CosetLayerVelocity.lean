module

public import Bost.LocallyCompact.CosetLayerConnection
public import Bost.LocallyCompact.CosetLayerEnergy
public import Bost.LocallyCompact.CosetTimeKernel
public import Bost.An.Conn.Bilinear

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff

namespace Bost.LocallyCompact

theorem integral_orientedInterval_mul (g : ℝ → ℝ) (u v : ℝ) (hg : IntervalIntegrable g volume v u) :
    (∫ t, orientedInterval u v t*g t) = ∫ t in v..u, g t := by
  have he₁ (t : ℝ) : (if v < t ∧ t ≤ u then (1:ℝ) else 0)*g t = (Ioc v u).indicator g t := by
    simp only [indicator_apply,mem_Ioc]
    split_ifs <;> simp
  have he₂ (t : ℝ) : (if u < t ∧ t ≤ v then (1:ℝ) else 0)*g t = (Ioc u v).indicator g t := by
    simp only [indicator_apply,mem_Ioc]
    split_ifs <;> simp
  simp only [orientedInterval,sub_mul,he₁,he₂]
  rw [integral_sub (hg.1.integrable_indicator measurableSet_Ioc) (hg.2.integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
  rfl

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

theorem cosetLayerConnection_theta (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    (kernel : ℝ × ℝ → ℝ) (hK : Integrable kernel) (hKm : Measurable kernel)
    (hzero : ∀ z ∉ box, kernel z = 0) (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E)
    {r : ℝ} (hE : Dist E r) (hr : r < 1/8) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) :
    (cosetLayerConnection F K hKg kernel hK hKm hzero E hs hE hr).theta v b s =
      -(∫ z, kernel z * pair K (tY F E v b (s+z.1)) (F.Y (avg E v b (s+z.2)))) := by
  classical
  let hfinite : {i | b i ≠ b (i+1)}.Finite := hb
  let T := hfinite.toFinset
  have hT (i : ℤ) : i ∈ T ↔ b i ≠ b (i+1) := hfinite.mem_toFinset
  let L := cosetLayerConnection F K hKg kernel hK hKm hzero E hs hE hr
  have hsp : Function.support (L.a v b s) ⊆ T := by
    intro i hi
    exact (hT i).mpr (fun h => hi (L.jump v b s i h))
  rw [Conn.theta,finsum_eq_sum_of_support_subset _ hsp]
  change -(∑ i ∈ T, if Tame b then cosetLayerCoefficient F K kernel E v b s i else 0) = _
  simp only [hb,ite_true,cosetLayerCoefficient,Finset.sum_neg_distrib,neg_neg]
  have hi (i : ℤ) : Integrable (fun z => kernel z * layF F K E b s i v z) :=
    integrable_timeWeight_mul box_compact hK hzero
      (layF_smooth F K hb hs (w := fun _ => v) (fun _ => contDiff_const) contDiff_const i contDiff_id).continuous
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  have he (i : ℤ) : layF F K E b s i v z = Var.bil F K E b [some i] [] v s z := by
    simp [layF,Var.bil,Var.J_cut F hb hs]; rfl
  simp_rw [he]
  rw [Var.bil_sum F K hb hs v s z T (fun i hi => (hT i).mpr hi)]
  simp only [Var.bil,Var.J_time,mul_neg]
  rfl

end Bost.LocallyCompact
