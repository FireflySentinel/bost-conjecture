module

public import Bost.Almost.Clifford
public import Bost.Almost.CliffordRelations
public import Bost.Lafforgue.Poincare.EquivariantWeightGeo
public import Bost.LocallyCompact.RealCliffordSymbol

@[expose] public noncomputable section

open ContinuousLinearMap MeasureTheory Filter Set Topology
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Chart

open Bost.Lafforgue.Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem radialRho_pos (x : V) : 0 < rhoP x := by
  unfold rhoP
  positivity

def cliffordRadialVector (x : V) : V := (rhoP x)⁻¹ • x

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoGradient_zero (x : V) : C.rhoGradient 0 x = cliffordRadialVector x := by
  apply ext_inner_right ℝ
  intro v
  rw [← C.frame_rhoP_gradient, C.frame_rhoP]
  exact (real_inner_smul_left _ _ _).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem tangentPullback_rhoGradient (g : Q) (x : V) :
    C.tangentPullback g x (C.rhoGradient (g • (0 : V)) x) = cliffordRadialVector (g⁻¹ • x) := by
  rw [rhoGradient, map_smul, C.rhoCenter_eq]
  have h : C.tangentPullback g x (C.rhoVelocity (g • (0 : V)) x) = -(g⁻¹ • x) :=
    C.rhoVelocity_transform g x
  rw [h, neg_smul, smul_neg, neg_neg]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialVector_transport (g : Q) (x : V) :
    (C.tangentPullback g x).symm (cliffordRadialVector (g⁻¹ • x)) =
      C.rhoGradient (g • (0 : V)) x := by
  rw [← C.tangentPullback_rhoGradient, LinearIsometryEquiv.symm_apply_apply]

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialVector_defect (g : Q) : Tendsto
    (fun x => (C.tangentPullback g x).symm (cliffordRadialVector (g⁻¹ • x)) - cliffordRadialVector x)
    (cocompact V) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := C.rhoGradient_far ‖g • (0 : V)‖ (ε/2) (half_pos hε)
  filter_upwards [(isCompact_closedBall (0 : V) R).compl_mem_cocompact] with x hx
  rw [dist_zero_right, C.radialVector_transport, ← C.rhoGradient_zero]
  have hx' : R ≤ ‖x‖ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  exact (hR x _ hx' le_rfl).trans_lt (half_lt_self hε)

def cliffordRadial (x : V) : CliffordFibre V := cliffVector (cliffordRadialVector x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordRadial_grade (x : V) : cliffordGrade V (cliffordRadial x) = -cliffordRadial x :=
  cliffVector_grade _

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordRadial_norm_le (x : V) : ‖cliffordRadial x‖ ≤ 1 := by
  change ‖cliff (cliffordRadialVector x)‖ ≤ 1
  refine (cliff_norm_le _).trans ?_
  rw [cliffordRadialVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (radialRho_pos x).le)]
  rw [inv_mul_eq_div, div_le_one (radialRho_pos x)]
  unfold rhoP
  exact Real.le_sqrt_of_sq_le (by linarith)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_cliffordRadialVector : Continuous (cliffordRadialVector (V := V)) := by
  have h : Continuous (rhoP (V := V)) :=
    ((continuous_norm.pow 2).add continuous_const).sqrt
  exact (h.inv₀ (fun x => ne_of_gt (radialRho_pos x))).smul continuous_id

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_cliffordRadial : Continuous (cliffordRadial (V := V)) :=
  (cliffVector : V →L[ℝ] CliffordFibre V).continuous.comp continuous_cliffordRadialVector

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordTransport_cliffVector (g : Q) (x v : V) :
    C.cliffordTransport g x (cliffVector v) = cliffVector ((C.tangentPullback g x).symm v) := by
  apply Subtype.ext
  change (lamIso (C.tangentPullback g x).symm).conjStarAlgEquiv (cliffVector v).val =
    (cliffVector ((C.tangentPullback g x).symm v)).val
  rw [cliffVector_val,cliffVector_val]
  exact lamIso_cliff (C.tangentPullback g x).symm v

section Generic

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def radialSectionMap (L : E →L[ℝ] F) (f : C₀(X,E)) : C₀(X,F) :=
  ⟨⟨fun x => L (f x),L.continuous.comp f.continuous⟩,
    (show Tendsto L (𝓝 0) (𝓝 0) by simpa only [map_zero] using L.continuous.tendsto (0:E)).comp f.zero_at_infty'⟩

theorem radialSectionMap_apply (L : E →L[ℝ] F) (f : C₀(X,E)) (x : X) :
    radialSectionMap L f x = L (f x) := rfl

theorem continuous_radialSectionMap (L : E →L[ℝ] F) : Continuous (radialSectionMap (X := X) L) := by
  apply LipschitzWith.continuous (K := ‖L‖₊)
  intro a b
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by exact norm_nonneg L)]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm, dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖L (a x) - L (b x)‖ ≤ ‖L‖ * ‖a-b‖
  rw [← map_sub]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((a-b).toBCF.norm_coe_le_norm x) (norm_nonneg L))

end Generic


def cliffordRadialSquareDefect : C₀(V, CliffordFibre V) :=
  radialSectionMap ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : CliffordFibre V))
    (-(Bost.LocallyCompact.radialCliffordDefect V))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem cliffordRadial_scalar (x : V) : ‖cliffordRadialVector x‖^2 - 1 = -((1+‖x‖^2)⁻¹ : ℝ) := by
  rw [cliffordRadialVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (radialRho_pos x).le),
    mul_pow, inv_pow, rhoP, Real.sq_sqrt (by positivity)]
  have hp : 0 < 1+‖x‖^2 := by positivity
  field_simp
  ring

theorem scalarSubOneCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (r : ℝ) :
    (r : ℂ) • (1 : H →L[ℂ] H) - 1 = ((r-1:ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordRadial_square (x : V) :
    cliffordRadial x * cliffordRadial x - 1 = cliffordRadialSquareDefect x := by
  apply Subtype.ext
  change cliff (cliffordRadialVector x) * cliff (cliffordRadialVector x) - 1 =
    (-((1+‖x‖^2)⁻¹ : ℝ)) • (1 : Lam V →L[ℂ] Lam V)
  rw [cliff_sq]
  have h := cliffordRadial_scalar x
  rw [← h]
  have h' := scalarSubOneCLM (H := Lam V) (‖cliffordRadialVector x‖^2)
  exact h'

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_rhoGradient_pair : Continuous fun p : V × V => C.rhoGradient p.1 p.2 := by
  have hR : Continuous fun p : V × V => C.rhoCenter p.1 p.2 :=
    ((C.continuous_dist.pow 2).add continuous_const).sqrt
  have hD : Continuous fun p : V × V => fderiv ℝ (fun t => C.geod p.2 t p.1) 0 :=
    C.sch_continuous_fderiv_geod_t.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
  have hV : Continuous fun p : V × V => C.rhoVelocity p.1 p.2 :=
    (C.contDiff_frame.continuous.comp continuous_snd).clm_apply (hD.clm_apply continuous_const)
  exact ((hR.inv₀ (fun p => (C.rhoCenter_pos p.1 p.2).ne')).neg).smul hV

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_radialVectorDefect : Continuous fun p : Q × V =>
    C.rhoGradient (p.1 • (0 : V)) p.2 - C.rhoGradient 0 p.2 :=
  (C.continuous_rhoGradient_pair.comp ((C.continuous_smul.comp
    (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)).sub
    (C.continuous_rhoGradient_pair.comp (continuous_const.prodMk continuous_snd))

def radialVectorSection (g : Q) : C₀(V, V) where
  toFun x := C.rhoGradient (g • (0 : V)) x - C.rhoGradient 0 x
  continuous_toFun := C.continuous_radialVectorDefect.comp (continuous_const.prodMk continuous_id)
  zero_at_infty' := (C.radialVector_defect g).congr' (.of_forall fun x => by
    rw [C.radialVector_transport, ← C.rhoGradient_zero])

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_radialVectorSection : Continuous C.radialVectorSection := by
  apply Bost.LocallyCompact.continuous_of_jointlyContinuous_uniform_tail
  · exact C.continuous_radialVectorDefect
  · intro g ε hε
    let ρ := ‖g • (0 : V)‖ + 1
    obtain ⟨R,hR⟩ := C.rhoGradient_far ρ (ε/2) (half_pos hε)
    have hc : Continuous fun h : Q => ‖h • (0 : V)‖ :=
      (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
    have hNear : ∀ᶠ h in 𝓝 g, ‖h • (0 : V)‖ < ρ :=
      (hc.tendsto g).eventually_lt_const (lt_add_one _)
    refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,?_⟩
    filter_upwards [hNear] with h hh x hx
    have hRx : R ≤ ‖x‖ := by
      rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
      exact hx.le
    exact (norm_sub_le _ _).trans ((add_le_add (hR x _ hRx hh.le)
      (hR x _ hRx (le_add_of_nonneg_right zero_le_one))).trans_eq (add_halves _))

def cliffordRadialGroupDefect (g : Q) : C₀(V, CliffordFibre V) :=
  radialSectionMap cliffVector (C.radialVectorSection g)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordRadialGroupDefect_apply (g : Q) (x : V) :
    C.cliffordRadialGroupDefect g x =
      C.cliffordTransport g x (cliffordRadial (g⁻¹ • x)) - cliffordRadial x := by
  change cliffVector (C.rhoGradient (g • (0 : V)) x-C.rhoGradient 0 x) = _
  rw [map_sub,cliffordRadial,cliffordRadial,C.cliffordTransport_cliffVector, C.radialVector_transport, C.rhoGradient_zero]

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_cliffordRadialGroupDefect : Continuous C.cliffordRadialGroupDefect :=
  (continuous_radialSectionMap (cliffVector : V →L[ℝ] CliffordFibre V)).comp C.continuous_radialVectorSection

end Bost.Lafforgue.Chart
