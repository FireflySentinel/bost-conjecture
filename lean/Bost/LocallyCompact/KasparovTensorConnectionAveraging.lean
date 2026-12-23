module

public import Bost.LocallyCompact.HaarConnectionCompactLocalization
public import Bost.LocallyCompact.EquivariantMixedCompactContinuity
public import Bost.LocallyCompact.KasparovAveraging
public import Bost.LocallyCompact.InternalTensorContinuity
public import Bost.LocallyCompact.InternalTensorCycleCarrier

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter

set_option backward.isDefEq.respectTransparency false

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)
    [c.E.StronglyContinuous] [d.E.StronglyContinuous]

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "F" => c.operator.val
local notation "τ" => c.tensorConjugation hunit d
local notation "Γ" => c.internalTensorGrading hunit (M) d.grading

local instance smoothTensorStrongContinuous : (ET).StronglyContinuous :=
  c.equivariantInternalTensor_stronglyContinuous hunit d.E

private abbrev smoothingColumn (x : (M).V) : (N).V →L[ℂ] (T).V := c.tensorCreation hunit (M) x
local notation "J" => smoothingColumn c hunit d

private abbrev tensorMixedConjugation (g : G) :
    ((N).V →L[ℂ] (T).V) →L[ℂ] ((N).V →L[ℂ] (T).V) :=
  c.E.mixedConjugation (ET) g

private def smoothingDifference (Q : D) (x : (M).V) (g : G) : (N).V →L[ℂ] (T).V :=
  ((τ) g Q).val.comp ((J) x)-((J) (d.grading.val x)).comp F


omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [c.E.StronglyContinuous] [d.E.StronglyContinuous] in
private theorem smoothingConnection_column_formula (Q : D) (x : (M).V) (g : G) :
    c.smoothingDifference hunit d Q x g =
      c.tensorMixedConjugation hunit d g
        (Q.val.comp ((J) (d.E.act g⁻¹ x))-((J) (d.grading.val (d.E.act g⁻¹ x))).comp F)+
      ((J) (d.grading.val x)).comp (c.E.translateMap g F-F) := by
  let L : (T).V →L[ℂ] (T).V := ((ET).act g).toContinuousLinearEquiv.toContinuousLinearMap
  let R : (N).V →L[ℂ] (N).V := (c.E.act g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  let y := d.E.act g⁻¹ x
  let K : (N).V →L[ℂ] (T).V := c.tensorMixedConjugation hunit d g
    (Q.val.comp ((J) y)-((J) (d.grading.val y)).comp F)
  change ((τ) g Q).val.comp ((J) x)-((J) (d.grading.val x)).comp F =
    K+((J) (d.grading.val x)).comp (c.E.translateMap g F-F)
  have hΓ : d.E.act g (d.grading.val y)=d.grading.val x :=
    congrArg (fun U : (M).adjointable => U.val x) (d.grading_equivariant g)
  have h₁ (z : (N).V) : (ET).act g⁻¹ ((J) x z)=(J) y (R z) :=
    c.completedTensorAction_creation hunit d.E g⁻¹ x z
  have h₂ (z : (N).V) : L ((J) (d.grading.val y) z)=(J) (d.grading.val x) (c.E.act g z) := by
    show (ET).act g ((J) (d.grading.val y) z) = _
    rw [show (ET).act g ((J) (d.grading.val y) z)=(J) (d.E.act g (d.grading.val y)) (c.E.act g z) from
      c.completedTensorAction_creation hunit d.E g _ z,hΓ]
  apply ContinuousLinearMap.ext
  intro z
  change L (Q.val ((ET).act g⁻¹ ((J) x z)))-((J) (d.grading.val x)) (F z) =
    L (Q.val ((J) y (R z))-((J) (d.grading.val y)) (F (R z)))+
      ((J) (d.grading.val x)) (c.E.act g (F (R z))-F z)
  rw [h₁,map_sub,h₂,map_sub]
  abel

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [c.E.StronglyContinuous] [d.E.StronglyContinuous] in
private theorem continuous_connectionColumns (Q : D) :
    Continuous (fun y : (M).V => Q.val.comp ((J) y)-((J) (d.grading.val y)).comp F) := by
  let V := c.tensorCreationOperatorCLM hunit (M)
  let L := (ContinuousLinearMap.compL ℂ (N).V (T).V (T).V) Q.val
  let R := (ContinuousLinearMap.compL ℂ (N).V (N).V (T).V).flip F
  have hL : Continuous fun y : (M).V => L (V y) := L.continuous.comp V.continuous
  have hR : Continuous fun y : (M).V => R (V (d.grading.val y)) :=
    R.continuous.comp (V.continuous.comp d.grading.val.continuous)
  exact hL.sub hR

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_translatedCompactColumns
    (u : (M).V → (N).mixedCompactOperators (T)) (hu : Continuous u) (x : (M).V) :
    Continuous fun g : G => c.tensorMixedConjugation hunit d g (u (d.E.act g⁻¹ x)).val := by
  have hOrbit : Continuous (fun g : G => d.E.act g x) :=
    EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := d.E) x
  have hArg : Continuous (fun g : G => ((g,u (d.E.act g⁻¹ x)) : G × (N).mixedCompactOperators (T))) :=
    continuous_id.prodMk (hu.comp (hOrbit.comp continuous_inv))
  have hMixed : Continuous (fun p : G × (N).mixedCompactOperators (T) =>
      c.tensorMixedConjugation hunit d p.1 p.2.val) := c.E.continuous_mixedConjugation_uncurry_compact (ET)
  have h := hMixed.comp hArg
  exact h.congr fun _ => rfl

private theorem smoothingConnection_column_continuous (Q : D) (hQ : c.IsTensorConnection hunit d Q)
    (hF : Continuous fun g => c.E.translateMap g F) (x : (M).V) :
    Continuous (c.smoothingDifference hunit d Q x) := by
  let I := (N).mixedCompactOperators (T)
  let E (y : (M).V) : (N).V →L[ℂ] (T).V := Q.val.comp ((J) y)-((J) (d.grading.val y)).comp F
  let E₀ (y : (M).V) : I := ⟨E y,hQ y⟩
  have hE : Continuous E₀ := (c.continuous_connectionColumns hunit d Q).subtype_mk _
  have h₁ : Continuous fun g : G => c.tensorMixedConjugation hunit d g (E (d.E.act g⁻¹ x)) :=
    c.continuous_translatedCompactColumns hunit d E₀ hE x
  have h₂ : Continuous fun g : G => ((J) (d.grading.val x)).comp (c.E.translateMap g F-F) :=
    ((ContinuousLinearMap.compL ℂ (N).V (N).V (T).V) ((J) (d.grading.val x))).continuous.comp
      (hF.sub continuous_const)
  exact (h₁.add h₂).congr (fun g => (c.smoothingConnection_column_formula hunit d Q x g).symm)

variable [NormedSpace ℝ C] [IsScalarTower ℝ ℂ C]
    [NormedSpace ℝ (c.equivariantInternalTensor hunit d.E).hilbert.V]
    [IsScalarTower ℝ ℂ (c.equivariantInternalTensor hunit d.E).hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem averageTensorConnection_isConnection (Q : D) (hQ : c.IsTensorConnection hunit d Q)
    (hF : Continuous fun g => c.E.translateMap g F) (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) :
    c.IsTensorConnection hunit d (show D from (ET).averageAdjointableL1 μ Q w) := by
  intro x
  let I := (N).mixedCompactOperators (T)
  letI : NormedSpace ℝ I := NormedSpace.restrictScalars ℝ ℂ _
  letI : CompleteSpace I := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let A := c.smoothingDifference hunit d Q x
  have hA (g : G) : A g ∈ I := by
    rw [show A g=_ from c.smoothingConnection_column_formula hunit d Q x g]
    exact I.add_mem (c.E.translateMixed_mem_compact (ET) g (hQ _))
      ((N).comp_compact_mem_mixedCompact (T) ((J) (d.grading.val x))
        (fun y b => (c.tensorCreation_right hunit (M) _ y b).symm) (by
          simpa only [hunit,mul_one] using c.compact_equivariance g (1 : B)))
  let A₀ (g : G) : I := ⟨A g,hA g⟩
  have hCont : Continuous A₀ := (c.smoothingConnection_column_continuous hunit d Q hQ hF x).subtype_mk _
  let R := ‖Q‖*‖(J) x‖+‖(J) (d.grading.val x)‖*‖F‖
  have hBound (g : G) : ‖A₀ g‖ ≤ R := by
    change ‖((τ) g Q).val.comp ((J) x)-((J) (d.grading.val x)).comp F‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ (opNorm_comp_le _ _))
    exact (opNorm_comp_le _ _).trans (by rw [show ‖((τ) g Q).val‖=‖Q‖ from
      (ET).norm_translateMap_apply g Q.val])
  let W (g : G) : I := ((w g : ℝ) : ℂ) • A₀ g
  have hW : Integrable W μ := by
    have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
    refine ((L1.integrable_coeFn w).norm.mul_const R).mono' (hm.smul hCont.aestronglyMeasurable)
      (ae_of_all _ fun g => ?_)
    change ‖((w g : ℝ) : ℂ) • (A₀ g).val‖ ≤ ‖w g‖*R
    rw [norm_smul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hBound g) (norm_nonneg _)
  let C₀ := ∫ g, W g ∂μ
  let Q₀ : D := (ET).averageAdjointableL1 μ Q w
  have he : Q₀.val.comp ((J) x)-((J) (d.grading.val x)).comp F = C₀.val := by
    apply ContinuousLinearMap.ext
    intro y
    let L : I →L[ℂ] (ET).hilbert.V := (ContinuousLinearMap.apply ℂ (T).V y).comp I.subtypeL
    let u : (ET).hilbert.V := (ET).averageOperatorL1 μ Q.val w ((J) x y)
    let v : (ET).hilbert.V := (J) (d.grading.val x) (F y)
    change u-v = L C₀
    have hh : ∫ g, L (W g) ∂μ = L C₀ := L.integral_comp_comm hW
    rw [← hh]
    have hz : ∫ g, w g • v ∂μ = v := by
      rw [integral_smul_const,hw,one_smul]
    rw [← hz]
    dsimp only [u]
    rw [EquivariantHilbertModule.averageOperatorL1,EquivariantHilbertModule.averageOperator_apply,
      ← integral_sub ((ET).integrable_weighted_orbit μ Q.val (L1.integrable_coeFn w) ((J) x y))
        ((L1.integrable_coeFn w).smul_const v)]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by
      let u₀ : (ET).hilbert.V := ((τ) g Q).val ((J) x y)
      change w g • u₀-w g • v = ((w g : ℝ) : ℂ) • (u₀-v)
      rw [← smul_sub]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  exact he.symm ▸ C₀.property

omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem averageTensorConnection_selfAdjoint (Q : D) (hQ : IsSelfAdjoint Q) (w : Lp ℝ 1 μ) :
    IsSelfAdjoint (show D from (ET).averageAdjointableL1 μ Q w) := by
  let Q' : (ET).hilbert.adjointable := Q
  have hQ' : IsSelfAdjoint Q' := hQ
  let R := (ET).averageAdjointableL1 μ Q' w
  have hR : IsSelfAdjoint R := by
    apply Subtype.ext
    have h₂ := (ET).averageOperatorL1_isAdjoint μ Q' w
    rw [hQ'.star_eq] at h₂
    exact ((ET).hilbert.isAdjoint_star R).unique h₂
  exact hR

omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem averageTensorConnection_odd (Q : D) (hQ : (Γ)*Q=-(Q*(Γ))) (w : Lp ℝ 1 μ) :
    let R : D := (ET).averageAdjointableL1 μ Q w
    (Γ)*R=-(R*(Γ)) := by
  let U : (ET).hilbert.V →L[ℂ] (ET).hilbert.V := Q.val
  let T₀ : (ET).hilbert.V →L[ℂ] (ET).hilbert.V := (Γ).val
  have h (g : G) : T₀*((ET).translateMap g U)=-((ET).translateMap g U*T₀) := by
    have hg : (ET).translateMap g T₀=T₀ :=
      congrArg (fun S : D => S.val) (c.internalTensorGrading_equivariant hunit d g)
    have ho : T₀*U=-(U*T₀) := congrArg (fun S : D => S.val) hQ
    have hh := congrArg ((ET).translateMap g) ho
    rw [map_neg ((ET).translateMap g),(ET).translateMap_mul,(ET).translateMap_mul,hg] at hh
    exact hh
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  let L := T₀.restrictScalars ℝ
  change L (∫ g, w g • (ET).translateMap g U y ∂μ) =
    -(∫ g, w g • (ET).translateMap g U (T₀ y) ∂μ)
  rw [← L.integral_comp_comm ((ET).integrable_weighted_orbit μ U (L1.integrable_coeFn w) y),← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change L (w g • (ET).translateMap g U y) = -(w g • (ET).translateMap g U (T₀ y))
    calc
      _ = w g • L ((ET).translateMap g U y) := L.map_smul _ _
      _ = w g • (-((ET).translateMap g U (T₀ y))) :=
        congrArg ((w g) • ·) (DFunLike.congr_fun (h g) y)
      _ = _ := smul_neg _ _

end Bost.Analytic.KasparovCycle
