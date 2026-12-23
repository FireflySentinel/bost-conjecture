module

public import Bost.Almost.Clifford
public import Bost.MeyerNest.DoubledCliffordGrading
public import Bost.MeyerNest.DoubledSymmetricGroup
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

namespace Bost.Lafforgue.Chart

open Set

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem tangentPullback_det_pair (g : Q) (x : V) :
    (C.pt_L g x).det = 1 ∨ (C.pt_L g x).det = -1 := by
  let f := (C.tangentPullback g x).toLinearIsometry
  have hf := f.normDet_eq_one
  change (C.pt_L g x).toLinearMap.normDet = 1 at hf
  rw [LinearMap.normDet_eq_abs_det] at hf
  rw [← sq_eq_one_iff]
  change (↑((C.pt_L g x).toLinearMap.det) : ℝ)^2 = 1
  have h := (abs_eq_iff_mul_self_eq (a := (C.pt_L g x).toLinearMap.det) (b := 1)).mp (by simpa using hf)
  simpa only [pow_two,mul_one] using h

omit [MeasurableSpace V] [BorelSpace V] in
theorem tangentPullback_det_constant (g : Q) (x y : V) : (C.pt_L g x).det = (C.pt_L g y).det := by
  let d (v : V) := (C.pt_L g v).det
  have hd : Continuous d := ContinuousLinearMap.continuous_det.comp (C.pt_continuous_L g)
  have hzero : (0 : ℝ) ∉ range d := by
    rintro ⟨v,hv⟩
    rcases C.tangentPullback_det_pair g v with h | h <;> change d v = _ at h <;> linarith
  have hposneg : ¬ ((1 : ℝ) ∈ range d ∧ (-1 : ℝ) ∈ range d) := by
    rintro ⟨hp,hn⟩
    exact hzero ((isPreconnected_range hd).Icc_subset hn hp (by norm_num))
  change d x = d y
  rcases C.tangentPullback_det_pair g x with hx | hx <;>
    rcases C.tangentPullback_det_pair g y with hy | hy
  · exact hx.trans hy.symm
  · exact (hposneg ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim
  · exact (hposneg ⟨⟨y,hy⟩,⟨x,hx⟩⟩).elim
  · exact hx.trans hy.symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem tangentPullback_det_mul (g : Q) (x y : V) :
    (↑(C.tangentPullback g x).det : ℝ) * (↑(C.tangentPullback g y).det : ℝ) = 1 := by
  have hd (v : V) : (↑(C.tangentPullback g v).det : ℝ) = (C.pt_L g v).det := by
    rw [LinearEquiv.coe_det]
    exact congrArg LinearMap.det (LinearMap.ext fun _ => rfl)
  rw [hd x,hd y]
  rw [C.tangentPullback_det_constant g x y]
  rcases C.tangentPullback_det_pair g y with h | h <;> rw [h] <;> norm_num

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.SymGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem doubled_tangentPullback (S : SymGroup ι) (g : S.G) (a : MeyerNest.CliffordDouble S.V) :
    S.doubled.chart.tangentPullback (S.doubledDiagonal g) (S.doubledVectorIsometry a) =
      (S.doubledVectorIsometry.symm.trans
        ((S.chart.tangentPullback g a.fst).withLpProdCongr 2 (S.chart.tangentPullback g a.snd))).trans
        S.doubledVectorIsometry := by
  ext v
  obtain ⟨w,rfl⟩ := S.doubledVectorIsometry.surjective v
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  change S.doubled.tauV (S.doubledDiagonal g)⁻¹ (S.doubledVectorIsometry a) (S.doubledVectorIsometry w) =
    S.doubledVectorIsometry (WithLp.toLp 2 (S.tauV g⁻¹ a.fst w.fst,S.tauV g⁻¹ a.snd w.snd))
  rw [← map_inv]
  exact S.doubledVector_tauV g⁻¹ a w

theorem doubled_cliffordTransport_grading (S : SymGroup ι) (g : S.G) (x : S.doubled.V) :
    S.doubled.chart.cliffordTransport (S.doubledDiagonal g) x
      (MeyerNest.doubledCliffordGradingOn S.doubledVectorIsometry) =
      MeyerNest.doubledCliffordGradingOn S.doubledVectorIsometry := by
  obtain ⟨a,rfl⟩ := S.doubledVectorIsometry.surjective x
  apply MeyerNest.doubledCliffordGradingOn_fixed
  rw [LinearIsometryEquiv.toLinearEquiv_symm,LinearEquiv.det_symm,map_inv,Units.val_inv_eq_inv_val,
    S.doubled_tangentPullback,LinearIsometryEquiv.toLinearEquiv_trans,LinearIsometryEquiv.toLinearEquiv_trans,
    LinearIsometryEquiv.toLinearEquiv_symm,LinearEquiv.det_conj,MeyerNest.withLpProdCongr_det,
    S.chart.tangentPullback_det_mul,inv_one]

end Bost.Lafforgue.SymGroup
