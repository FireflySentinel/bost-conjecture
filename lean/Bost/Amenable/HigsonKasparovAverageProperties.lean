module

public import Bost.Amenable.HigsonKasparovAverage
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  {μ : Measure G} {P : ProperSupportedObject.{u,v} G}

local notation "A" => P.obj.alg.carrier

omit [IsTopologicalGroup G] [MeasurableSpace G] in
theorem continuous_complexCut_of {Y : Type*} [TopologicalSpace Y]
    (φ : Y → C_c(P.space, ℝ)) (hφ : Continuous fun z : Y × P.space => φ z.1 z.2)
    {L : Set P.space} (hL : IsCompact L) (h : ∀ y, ∀ x ∉ L, φ y x = 0) :
    Continuous fun y => complexCut P (φ y) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hF : Continuous fun z : Y × P.space => ((φ z.1 z.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hφ
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ L, dist ((φ y x : ℝ) : ℂ) ((φ y₀ x : ℝ) : ℂ) < ε / 2 := by
    refine hL.eventually_forall_of_forall_eventually fun x _ => ?_
    have h2 : Continuous fun z : Y × P.space =>
        dist ((φ z.1 z.2 : ℝ) : ℂ) ((φ y₀ z.2 : ℝ) : ℂ) :=
      hF.dist (hF.comp (continuous_const.prodMk continuous_snd))
    refine h2.continuousAt.eventually_lt continuousAt_const ?_
    rw [dist_self]
    exact half_pos hε
  filter_upwards [h1] with y hy
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  change ‖((φ y x : ℝ) : ℂ) - ((φ y₀ x : ℝ) : ℂ)‖ ≤ ε / 2
  by_cases hx : x ∈ L
  · rw [← dist_eq_norm]
    exact (hy x hx).le
  rw [h y x hx, h y₀ x hx, sub_self, norm_zero]
  exact (half_pos hε).le

def complexEval (x : P.space) : C₀(P.space, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact f.toBCF.norm_coe_le_norm x

variable (c : Cutoff μ P)

def weightCut (k : C_c(P.space, ℝ)) (g : G) : C_c(P.space, ℝ) :=
  ⟨⟨fun x => c.weight x * k (g • x),
      c.weight.continuous.mul (k.continuous.comp (continuous_const_smul g))⟩, by
    obtain ⟨L, hL, h⟩ := exists_support c k
    refine HasCompactSupport.intro hL fun x hx => ?_
    change c.weight x * k (g • x) = 0
    by_contra hne
    exact hx (h g x (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))⟩

omit [IsTopologicalGroup G] in
@[simp] theorem weightCut_apply (k : C_c(P.space, ℝ)) (g : G) (x : P.space) :
    weightCut c k g x = c.weight x * k (g • x) := rfl

def core (k : C_c(P.space, ℝ)) (z : A) (g : G) : A :=
  central P (weightCut c k g) * P.obj.alg.action g⁻¹ z

def Supported (k : C_c(P.space, ℝ)) (z : A) : Prop := central P k * z = z

omit [IsTopologicalGroup G] in
theorem twisted_eq_core (f k : C_c(P.space, ℝ)) (hf : ∀ x, 0 ≤ f x) (hfk : ∀ x, f x * k x = k x)
    {z : A} (hz : Supported k z) (g : G) : twisted c f g z = core c k z g := by
  have hα : P.obj.alg.action g⁻¹ z =
      central P (translateCut P g k) * P.obj.alg.action g⁻¹ z := by
    conv_lhs => rw [← hz]
    rw [map_mul, action_central, inv_inv]
  have hm : twisted c f g z =
      central P (rootCut c f g * rootCut c f g) * P.obj.alg.action g⁻¹ z := by
    rw [← central_mul, twisted, rootElement, mul_assoc,
      ← (central_commute P (rootCut c f g) (P.obj.alg.action g⁻¹ z)).eq, ← mul_assoc]
  have he : (rootCut c f g * rootCut c f g) * translateCut P g k = weightCut c k g := by
    ext x
    change √(c.weight x * f (g • x)) * √(c.weight x * f (g • x)) * k (g • x) =
      c.weight x * k (g • x)
    rw [Real.mul_self_sqrt (mul_nonneg (c.nonneg x) (hf _)), mul_assoc, hfk]
  rw [hm, core, ← he, ← central_mul P _ (translateCut P g k), mul_assoc, ← hα]

omit [IsTopologicalGroup G] in
theorem action_core (k : C_c(P.space, ℝ)) (z : A) (g : G) :
    P.obj.alg.action g (core c k z g) =
      central P (translateCut P g⁻¹ (weightCut c k g)) * z := by
  rw [core, map_mul, action_central, ← P.obj.alg.action.mul_apply, mul_inv_cancel,
    P.obj.alg.action.one_apply]

theorem continuous_translate_weight (k : C_c(P.space, ℝ)) :
    Continuous fun g : G => complexCut P (translateCut P g⁻¹ (weightCut c k g)) := by
  have he (g : G) (x : P.space) :
      translateCut P g⁻¹ (weightCut c k g) x = c.weight (g⁻¹ • x) * k x := by
    change c.weight (g⁻¹ • x) * k (g • g⁻¹ • x) = _
    rw [smul_inv_smul]
  refine continuous_complexCut_of _ ?_ k.hasCompactSupport fun g x hx => ?_
  · simp only [he]
    exact (c.weight.continuous.comp ((continuous_inv.comp continuous_fst).smul
      continuous_snd)).mul (k.continuous.comp continuous_snd)
  · rw [he, image_eq_zero_of_notMem_tsupport hx, mul_zero]

variable [BorelSpace G] [IsFiniteMeasureOnCompacts μ]

theorem integral_translate_weight (k : C_c(P.space, ℝ)) :
    Integrable (fun g : G => complexCut P (translateCut P g⁻¹ (weightCut c k g))) μ ∧
      ∫ g, complexCut P (translateCut P g⁻¹ (weightCut c k g)) ∂μ = complexCut P k := by
  have he (g : G) (x : P.space) :
      translateCut P g⁻¹ (weightCut c k g) x = c.weight (g⁻¹ • x) * k x := by
    change c.weight (g⁻¹ • x) * k (g • g⁻¹ • x) = _
    rw [smul_inv_smul]
  obtain ⟨L, hL, h⟩ := c.proper (tsupport k) k.hasCompactSupport
  have hi : Integrable (fun g : G => complexCut P (translateCut P g⁻¹ (weightCut c k g))) μ := by
    refine (continuous_translate_weight c k).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_inverse_transporter k.hasCompactSupport hL)
        fun g hg => ?_)
    ext x
    change ((translateCut P g⁻¹ (weightCut c k g) x : ℝ) : ℂ) = 0
    rw [he, Complex.ofReal_eq_zero]
    by_contra hne
    have hx : x ∈ tsupport k := subset_tsupport _ (right_ne_zero_of_mul hne)
    exact hg ⟨x, hx, h g⁻¹ x hx (left_ne_zero_of_mul hne)⟩
  refine ⟨hi, ZeroAtInftyContinuousMap.ext fun x => ?_⟩
  change complexEval x (∫ g, complexCut P (translateCut P g⁻¹ (weightCut c k g)) ∂μ) =
    ((k x : ℝ) : ℂ)
  rw [← (complexEval x).integral_comp_comm hi]
  have h1 : (fun g : G => complexEval x (complexCut P (translateCut P g⁻¹ (weightCut c k g)))) =
      fun g => ((c.weight (g⁻¹ • x) * k x : ℝ) : ℂ) := by
    funext g
    change ((translateCut P g⁻¹ (weightCut c k g) x : ℝ) : ℂ) = _
    rw [he]
  rw [h1, integral_complex_ofReal, integral_mul_const, c.integral_eq_one, one_mul]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [IsFiniteMeasureOnCompacts μ] in
theorem integral_square {B : Type*} [NonUnitalCStarAlgebra B] [r : NormedSpace ℝ B]
    [IsScalarTower ℝ ℂ B] {F : G → B} (h : ∀ g, ∃ b, F g = star b * b) :
    ∃ b, ∫ g, F g ∂μ = star b * b := by
  have hm : r.toModule = (NormedSpace.complexToReal : NormedSpace ℝ B).toModule :=
    Module.ext' _ _ fun t x => (algebraMap_smul ℂ t x).symm
  have hr : r = NormedSpace.complexToReal := by
    cases r
    congr
  subst hr
  let : PartialOrder B := CStarAlgebra.spectralOrder _
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (integral_nonneg fun g => ?_)
  obtain ⟨b, hb⟩ := h g
  rw [hb]
  exact star_mul_self_nonneg b

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [IsFiniteMeasureOnCompacts μ] in
theorem integral_mem_of_closed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (S : Submodule ℂ F) (hS : IsClosed (S : Set F)) {f : G → F}
    (hf : Integrable f μ) (h : ∀ g, f g ∈ S) : ∫ g, f g ∂μ ∈ S := by
  have : CompleteSpace S := hS.completeSpace_coe
  let f' (g : G) : S := ⟨f g, h g⟩
  have hf' : Integrable f' μ :=
    ⟨Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hf.1, hf.2⟩
  have h1 : ∫ g, S.subtypeL (f' g) ∂μ = S.subtypeL (∫ g, f' g ∂μ) :=
    S.subtypeL.integral_comp_comm hf'
  change ∫ g, S.subtypeL (f' g) ∂μ ∈ S
  rw [h1]
  exact (∫ g, f' g ∂μ).property

variable {D : Bost.KK.Obj.{u} ℂ G} {E : EquivariantHilbertModule.{u} D.alg.action}
  (τ : ExtensionLift P E)

local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V

theorem averaged_eq_core (f k : C_c(P.space, ℝ)) (hf : ∀ x, 0 ≤ f x)
    (hfk : ∀ x, f x * k x = k x) {z : A} (hz : Supported k z) :
    averaged c f τ z =
      ∫ g, E.normContinuousEndomorphismAction g (τ.lift (core c k z g)) ∂μ := by
  rw [averaged_apply]
  congr 1
  funext g
  rw [integrand, twisted_eq_core c f k hf hfk hz]

def translateLinear (g : G) : C →L[ℂ] C :=
  LinearMap.mkContinuous
    { toFun := E.normContinuousEndomorphismAction g
      map_add' := translate_add E g
      map_smul' := E.normContinuousEndomorphismAction.map_smul g }
    1 fun T => by
      rw [one_mul]
      exact (E.normContinuousEndomorphismAction.norm_apply g T).le

theorem translate_averaged [μ.IsMulLeftInvariant] (f : C_c(P.space, ℝ)) (h : G) (z : A) :
    E.normContinuousEndomorphismAction h (averaged c f τ z) =
      averaged c (translateCut P h⁻¹ f) τ (P.obj.alg.action h z) := by
  change translateLinear h (averaged c f τ z) = _
  refine ((translateLinear h).integral_comp_comm (integrable_integrand c f τ z)).symm.trans ?_
  rw [averaged_apply]
  have h1 (g : G) : translateLinear h (integrand c f τ z g) =
      integrand c (translateCut P h⁻¹ f) τ (P.obj.alg.action h z) (h * g) := by
    change E.normContinuousEndomorphismAction h
      (E.normContinuousEndomorphismAction g (τ.lift (twisted c f g z))) = _
    have hr : rootCut c f g = rootCut c (translateCut P h⁻¹ f) (h * g) := by
      ext x
      change √(c.weight x * f (g • x)) = √(c.weight x * f (h⁻¹ • (h * g) • x))
      rw [mul_smul, inv_smul_smul]
    have ht : twisted c f g z =
        twisted c (translateCut P h⁻¹ f) (h * g) (P.obj.alg.action h z) := by
      rw [twisted, twisted, rootElement, rootElement, hr, ← P.obj.alg.action.mul_apply,
        mul_inv_rev, inv_mul_cancel_right]
    rw [integrand, ht]
    exact (E.normContinuousTranslate_assoc h g _).symm
  refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
  exact integral_mul_left_eq_self (μ := μ)
    (integrand c (translateCut P h⁻¹ f) τ (P.obj.alg.action h z)) h

theorem averaged_sub_lift_mem (f k : C_c(P.space, ℝ)) (hf : ∀ x, 0 ≤ f x)
    (hfk : ∀ x, f x * k x = k x) {z : A} (hz : Supported k z) :
    averaged c f τ z - τ.lift z ∈ compactPart E := by
  have hw := integral_translate_weight c k
  let M : C₀(P.space, ℂ) →L[ℂ] A :=
    ((ContinuousLinearMap.mul ℂ A).flip z).comp
      (LinearMap.mkContinuous (P.centerHom : C₀(P.space, ℂ) →ₗ[ℂ] A) 1 fun x =>
        (NonUnitalStarAlgHom.norm_apply_le P.centerHom x).trans_eq (one_mul _).symm)
  let w (g : G) : A := central P (translateCut P g⁻¹ (weightCut c k g)) * z
  have hwM (g : G) : w g = M (complexCut P (translateCut P g⁻¹ (weightCut c k g))) := rfl
  have hwi : Integrable w μ := M.integrable_comp hw.1
  have hwI : ∫ g, w g ∂μ = z := by
    simp only [hwM]
    rw [M.integral_comp_comm hw.1, hw.2]
    exact hz
  have h1 : τ.lift z = ∫ g, τ.lift (w g) ∂μ :=
    ((τ.lift.integral_comp_comm hwi).trans (congrArg τ.lift hwI)).symm
  have h2 (g : G) : integrand c f τ z g - τ.lift (w g) ∈ compactPart E := by
    have h3 : w g = P.obj.alg.action g (twisted c f g z) := by
      rw [twisted_eq_core c f k hf hfk hz, action_core]
    rw [h3]
    exact τ.equivariant_compact g (twisted c f g z)
  have h5 : averaged c f τ z - τ.lift z = ∫ g, (integrand c f τ z g - τ.lift (w g)) ∂μ := by
    rw [averaged_apply, h1]
    exact (integral_sub (integrable_integrand c f τ z) (τ.lift.integrable_comp hwi)).symm
  rw [h5]
  exact integral_mem_of_closed (compactPart E) (isClosed_compactPart E)
    ((integrable_integrand c f τ z).sub (τ.lift.integrable_comp hwi)) h2

def matrixCoefficient (x y : V) : C →L[ℂ] D.alg.carrier :=
  (E.hilbert.innerCLM x).comp
    ((ContinuousLinearMap.apply ℂ V y).comp (operatorCLM E))

theorem averaged_positive (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
    (f : C_c(P.space, ℝ)) (n : ℕ) (a : Fin n → A) (y : Fin n → V) :
    ∃ b : D.alg.carrier, ∑ i, ∑ j, E.hilbert.inner (y i)
      ((E.normContinuousEndomorphism (averaged c f τ (star (a i) * a j))).val (y j)) =
        star b * b := by
  let F (g : G) : D.alg.carrier :=
    ∑ i, ∑ j, matrixCoefficient (y i) (y j) (integrand c f τ (star (a i) * a j) g)
  have hF (g : G) : ∃ b : D.alg.carrier, F g = star b * b := by
    obtain ⟨b, hb⟩ := τ.positive n (fun i => P.obj.alg.action g⁻¹ (a i) * rootElement c f g)
      (fun i => E.act g⁻¹ (y i))
    have h1 : F g = star b * b := by
      rw [← hb]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have ht : twisted c f g (star (a i) * a j) =
          star (P.obj.alg.action g⁻¹ (a i) * rootElement c f g) *
            (P.obj.alg.action g⁻¹ (a j) * rootElement c f g) := by
        have hm : star (rootElement c f g) = rootElement c f g := central_star P _
        rw [twisted, star_mul, hm, map_mul,
          IsometricAction.PreservesStar.map_star (α := P.obj.alg.action)]
        simp only [mul_assoc]
      change E.hilbert.inner (y i) (E.act g ((E.normContinuousEndomorphism
        (τ.lift (twisted c f g (star (a i) * a j)))).val (E.act g⁻¹ (y j)))) = _
      have hy : E.act g (E.act g⁻¹ (y i)) = y i := by
        rw [← E.act_mul, mul_inv_cancel, E.act_one]
      have h := E.act_inner g (E.act g⁻¹ (y i)) ((E.normContinuousEndomorphism
        (τ.lift (twisted c f g (star (a i) * a j)))).val (E.act g⁻¹ (y j)))
      rw [hy, hD, ht] at h
      rw [ht]
      exact h
    exact ⟨b, h1⟩
  have hi (i j : Fin n) : Integrable (fun g =>
      matrixCoefficient (y i) (y j) (integrand c f τ (star (a i) * a j) g)) μ :=
    (matrixCoefficient (y i) (y j)).integrable_comp (integrable_integrand c f τ _)
  have h2 : ∑ i, ∑ j, E.hilbert.inner (y i)
      ((E.normContinuousEndomorphism (averaged c f τ (star (a i) * a j))).val (y j)) =
        ∫ g, F g ∂μ := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ((matrixCoefficient (y i) (y j)).integral_comp_comm (integrable_integrand c f τ _)).symm
  rw [h2]
  exact integral_square hF

end Bost.Amenable.HigsonKasparov.ProperExtension
