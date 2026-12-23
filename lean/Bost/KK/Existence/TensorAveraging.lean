module

public import Bost.KK.Existence.TensorConnectionEquivariance
public import Bost.LocallyCompact.EquivariantMixedCompactContinuity
public import Bost.LocallyCompact.KasparovAveraging
public import Bost.KK.Existence.RealConjugation

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap MeasureTheory MeasureTheory.Measure Filter Bost.KK.Uniqueness

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (d : KasparovCycle α β) [c.E.StronglyContinuous] [d.E.StronglyContinuous]

local notation "M'" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.tensorHilbert (M')
local notation "ET" => c.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "F" => c.operator.val
local notation "τ" => EquivariantHilbertModule.translate (ET)
local notation "Γ" => c.tensorGrading (M') d.grading d.grading_star d.grading_square
local notation "J" => c.generalTensorCreation (M')

abbrev generalTensorMixedConjugation (g : G) :
    ((N).V →L[𝕜] (T).V) →L[𝕜] ((N).V →L[𝕜] (T).V) :=
  c.E.mixedConjugation (ET) g

def generalTensorSmoothingDifference (Q : D) (x : (M').V) (g : G) : (N).V →L[𝕜] (T).V :=
  ((τ) g Q).val.comp ((J) x)-((J) (d.grading.val x)).comp F


omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [c.E.StronglyContinuous] [d.E.StronglyContinuous] in
theorem generalTensorSmoothingColumnFormula (Q : D) (x : (M').V) (g : G) :
    c.generalTensorSmoothingDifference d Q x g =
      c.generalTensorMixedConjugation d g
        (Q.val.comp ((J) (d.E.act g⁻¹ x))-((J) (d.grading.val (d.E.act g⁻¹ x))).comp F)+
      ((J) (d.grading.val x)).comp (c.E.translateMap g F-F) := by
  let L : (T).V →L[𝕜] (T).V := ((ET).act g).toContinuousLinearEquiv.toContinuousLinearMap
  let R : (N).V →L[𝕜] (N).V := (c.E.act g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  let y := d.E.act g⁻¹ x
  let K : (N).V →L[𝕜] (T).V := c.generalTensorMixedConjugation d g
    (Q.val.comp ((J) y)-((J) (d.grading.val y)).comp F)
  change ((τ) g Q).val.comp ((J) x)-((J) (d.grading.val x)).comp F =
    K+((J) (d.grading.val x)).comp (c.E.translateMap g F-F)
  have hΓ : d.E.act g (d.grading.val y)=d.grading.val x :=
    congrArg (fun U : (M').adjointable => U.val x) (d.grading_equivariant g)
  have h₁ (z : (N).V) : (ET).act g⁻¹ ((J) x z)=(J) y (R z) :=
    c.tensorEquivariant_creation d.E g⁻¹ x z
  have h₂ (z : (N).V) : L ((J) (d.grading.val y) z)=(J) (d.grading.val x) (c.E.act g z) := by
    show (ET).act g ((J) (d.grading.val y) z) = _
    rw [show (ET).act g ((J) (d.grading.val y) z)=(J) (d.E.act g (d.grading.val y)) (c.E.act g z) from
      c.tensorEquivariant_creation d.E g _ z,hΓ]
  apply ContinuousLinearMap.ext
  intro z
  change L (Q.val ((ET).act g⁻¹ ((J) x z)))-((J) (d.grading.val x)) (F z) =
    L (Q.val ((J) y (R z))-((J) (d.grading.val y)) (F (R z)))+
      ((J) (d.grading.val x)) (c.E.act g (F (R z))-F z)
  rw [h₁,map_sub,h₂,map_sub]
  abel

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [c.E.StronglyContinuous] [d.E.StronglyContinuous] in
theorem generalTensorContinuousColumns (Q : D) :
    Continuous (fun y : (M').V => Q.val.comp ((J) y)-((J) (d.grading.val y)).comp F) := by
  let V := c.generalTensorCreation (M')
  let L := (ContinuousLinearMap.compL 𝕜 (N).V (T).V (T).V) Q.val
  let R := (ContinuousLinearMap.compL 𝕜 (N).V (N).V (T).V).flip F
  have hL : Continuous fun y : (M').V => L (V y) := L.continuous.comp V.continuous
  have hR : Continuous fun y : (M').V => R (V (d.grading.val y)) :=
    R.continuous.comp (V.continuous.comp d.grading.val.continuous)
  exact hL.sub hR

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] in
theorem generalTensorContinuousTranslatedColumns
    (u : (M').V → (N).mixedCompactOperators (T)) (hu : Continuous u) (x : (M').V) :
    Continuous fun g : G => c.generalTensorMixedConjugation d g (u (d.E.act g⁻¹ x)).val := by
  have hOrbit : Continuous (fun g : G => d.E.act g x) :=
    EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := d.E) x
  have hArg : Continuous (fun g : G => ((g,u (d.E.act g⁻¹ x)) : G × (N).mixedCompactOperators (T))) :=
    continuous_id.prodMk (hu.comp (hOrbit.comp continuous_inv))
  have hMixed : Continuous (fun p : G × (N).mixedCompactOperators (T) =>
      c.generalTensorMixedConjugation d p.1 p.2.val) := c.E.continuous_mixedConjugation_uncurry_compact (ET)
  have h := hMixed.comp hArg
  exact h.congr fun _ => rfl

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] in
theorem generalTensorSmoothingColumnContinuous (Q : D) (hQ : c.GeneralTensorConnection d Q)
    (hF : Continuous fun g => c.E.translateMap g F) (x : (M').V) :
    Continuous (c.generalTensorSmoothingDifference d Q x) := by
  let I := (N).mixedCompactOperators (T)
  let E (y : (M').V) : (N).V →L[𝕜] (T).V := Q.val.comp ((J) y)-((J) (d.grading.val y)).comp F
  let E₀ (y : (M').V) : I := ⟨E y,hQ y⟩
  have hE : Continuous E₀ := (c.generalTensorContinuousColumns d Q).subtype_mk _
  have h₁ : Continuous fun g : G => c.generalTensorMixedConjugation d g (E (d.E.act g⁻¹ x)) :=
    c.generalTensorContinuousTranslatedColumns d E₀ hE x
  have h₂ : Continuous fun g : G => ((J) (d.grading.val x)).comp (c.E.translateMap g F-F) :=
    ((ContinuousLinearMap.compL 𝕜 (N).V (N).V (T).V) ((J) (d.grading.val x))).continuous.comp
      (hF.sub continuous_const)
  exact (h₁.add h₂).congr (fun g => (c.generalTensorSmoothingColumnFormula d Q x g).symm)

local instance tensorAverageCoefficientReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 C
local instance tensorAverageCoefficientTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance tensorAverageReal : NormedSpace ℝ (ET).hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance tensorAverageTower : IsScalarTower ℝ 𝕜 (ET).hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [CStarRing A] in
theorem averageGeneralTensorConnection_isConnection (hc : star c.operator=c.operator) (Q : D) (hQ : c.GeneralTensorConnection d Q)
    (hF : Continuous fun g => c.E.translateMap g F) (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) :
    c.GeneralTensorConnection d (show D from (ET).averageAdjointableL1 μ Q w) := by
  intro x
  let I := (N).mixedCompactOperators (T)
  let : NormedSpace ℝ I := NormedSpace.restrictScalars ℝ 𝕜 _
  let : CompleteSpace I := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let A := c.generalTensorSmoothingDifference d Q x
  have hA (g : G) : A g ∈ I := by
    change ((τ) g Q).val.comp ((J) x)-((J) (d.grading.val x)).comp F ∈ (N).mixedCompactOperators (T)
    exact c.tensorConnection_translated d hc Q hQ g x
  let A₀ (g : G) : I := ⟨A g,hA g⟩
  have hCont : Continuous A₀ := (c.generalTensorSmoothingColumnContinuous d Q hQ hF x).subtype_mk _
  let R := ‖Q‖*‖(J) x‖+‖(J) (d.grading.val x)‖*‖F‖
  have hBound (g : G) : ‖A₀ g‖ ≤ R := by
    change ‖((τ) g Q).val.comp ((J) x)-((J) (d.grading.val x)).comp F‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ (opNorm_comp_le _ _))
    exact (opNorm_comp_le _ _).trans (by rw [show ‖((τ) g Q).val‖=‖Q‖ from
      (ET).norm_translateMap_apply g Q.val])
  let : SecondCountableTopologyEither G ↥I := secondCountableTopologyEither_of_left G ↥I
  let W (g : G) : I := ((w g : ℝ) : 𝕜) • A₀ g
  have hW : Integrable W μ := by
    have hm : AEStronglyMeasurable (fun g => (RCLike.ofReal (w g) : 𝕜)) μ :=
      RCLike.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
    refine ((L1.integrable_coeFn w).norm.mul_const R).mono' (hm.smul hCont.aestronglyMeasurable)
      (ae_of_all _ fun g => ?_)
    change ‖((w g : ℝ) : 𝕜) • (A₀ g).val‖ ≤ ‖w g‖*R
    rw [norm_smul,RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_left (hBound g) (by simpa only [Real.norm_eq_abs] using norm_nonneg (w g : ℝ))
  let C₀ := ∫ g, W g ∂μ
  let Q₀ : D := (ET).averageAdjointableL1 μ Q w
  have he : Q₀.val.comp ((J) x)-((J) (d.grading.val x)).comp F = C₀.val := by
    apply ContinuousLinearMap.ext
    intro y
    let L : I →L[𝕜] (ET).hilbert.V := (ContinuousLinearMap.apply 𝕜 (T).V y).comp I.subtypeL
    let u : (ET).hilbert.V := (ET).averageOperatorL1 μ Q.val w ((J) x y)
    let v : (ET).hilbert.V := (J) (d.grading.val x) (F y)
    change u-v = L C₀
    have hh : ∫ g, L (W g) ∂μ = L C₀ := L.integral_comp_comm (𝕜 := 𝕜) (μ := μ) (φ := W) hW
    rw [← hh]
    have hz : ∫ g, w g • v ∂μ = v := by
      rw [integral_smul_const,hw,one_smul]
    rw [← hz]
    change (∫ g, w g • (ET).translateMap g Q.val ((J) x y) ∂μ) - _ = _
    rw [← integral_sub ((ET).integrable_weighted_orbit μ Q.val (L1.integrable_coeFn w) ((J) x y))
        ((L1.integrable_coeFn w).smul_const v)]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by
      let u₀ : (ET).hilbert.V := ((τ) g Q).val ((J) x y)
      change w g • u₀-w g • v = ((w g : ℝ) : 𝕜) • (u₀-v)
      rw [← smul_sub]
      exact RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _
  exact he.symm ▸ C₀.property

omit [CStarRing A] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem averageGeneralTensorConnection_selfAdjoint (Q : D) (hQ : IsSelfAdjoint Q) (w : Lp ℝ 1 μ) :
    IsSelfAdjoint (show D from (ET).averageAdjointableL1 μ Q w) := by
  let Q' : (ET).hilbert.adjointable := Q
  have hQ' : IsSelfAdjoint Q' := hQ
  let R := (ET).averageAdjointableL1 μ Q' w
  have hR : IsSelfAdjoint R := by
    apply Subtype.ext
    have h₂ := (ET).averageOperatorL1_isAdjoint μ Q' w
    rw [hQ'.star_eq] at h₂
    exact ((ET).hilbert.isAdjoint_star R).unique (show (ET).hilbert.IsAdjoint R.val R.val from h₂)
  exact hR

omit [CStarRing A] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem averageGeneralTensorConnection_odd (Q : D) (hQ : (Γ)*Q=-(Q*(Γ))) (w : Lp ℝ 1 μ) :
    let R : D := (ET).averageAdjointableL1 μ Q w
    (Γ)*R=-(R*(Γ)) := by
  let U : (ET).hilbert.V →L[𝕜] (ET).hilbert.V := Q.val
  let T₀ : (ET).hilbert.V →L[𝕜] (ET).hilbert.V := (Γ).val
  have h (g : G) : T₀*((ET).translateMap g U)=-((ET).translateMap g U*T₀) := by
    have hg : (ET).translateMap g T₀=T₀ :=
      congrArg (fun S : D => S.val) (c.tensorGrading_equivariant d g)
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
