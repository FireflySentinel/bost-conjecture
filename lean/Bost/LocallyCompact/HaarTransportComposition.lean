module

public import Bost.LocallyCompact.HaarTaggedMultiplication
public import Bost.LocallyCompact.HaarTransportSupport

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul G X] [Countable X]

def viaLabel (x y z : X) : Set (G × G) :=
  {p | p.1 • y = x ∧ p.2 • z = y}

def productTransport (x z : X) : Set (G × G) := {p | (p.1 * p.2) • z = x}

omit [IsTopologicalGroup G] in
theorem measurableSet_viaLabel (x y z : X) : MeasurableSet (viaLabel (G := G) x y z) := by
  have h₁ : Continuous fun p : G × G => p.1 • y := continuous_fst.smul continuous_const
  have h₂ : Continuous fun p : G × G => p.2 • z := continuous_snd.smul continuous_const
  exact ((isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const)).measurableSet

theorem measurableSet_productTransport (x z : X) : MeasurableSet (productTransport (G := G) x z) :=
  (isClosed_eq ((continuous_fst.mul continuous_snd).smul
    (continuous_const (y := z))) continuous_const).measurableSet

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Countable X] in
theorem pairwiseDisjoint_viaLabel (x z : X) :
    Pairwise fun y y' => Disjoint (viaLabel (G := G) x y z) (viaLabel x y' z) := by
  intro y y' h
  apply Set.disjoint_left.mpr
  exact fun p hp hq => h (hp.2.symm.trans hq.2)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Countable X] in
theorem iUnion_viaLabel (x z : X) :
    (⋃ y, viaLabel (G := G) x y z) = productTransport x z := by
  ext p
  constructor
  · intro hp
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hp
    change (p.1*p.2) • z = x
    rw [mul_smul,hy.2,hy.1]
  · intro hp
    apply Set.mem_iUnion.mpr
    refine ⟨p.2 • z, ?_, rfl⟩
    exact (mul_smul p.1 p.2 z).symm.trans hp

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [SigmaFinite μ] [μ.IsMulLeftInvariant] in
theorem hasSum_integral_viaLabel (a b : HaarCrossedProduct α μ) (x z : X)
    {V : Set (G × G)} (hV : MeasurableSet V) :
    HasSum (fun y : X => ∫ p in viaLabel x y z ∩ V, productKernel α a b p ∂(μ.prod μ))
      (∫ p in productTransport x z ∩ V, productKernel α a b p ∂(μ.prod μ)) := by
  have hi := integrable_productKernel α μ a.integrable b.integrable
  have hd : Pairwise fun y y' : X => Disjoint (viaLabel (G := G) x y z ∩ V)
      (viaLabel x y' z ∩ V) := fun y y' h =>
    (pairwiseDisjoint_viaLabel (G := G) x z h).mono inter_subset_left inter_subset_left
  have h := hasSum_integral_iUnion (fun y => (measurableSet_viaLabel x y z).inter hV) hd hi.integrableOn
  rwa [← iUnion_inter, iUnion_viaLabel] at h

def transporterSet (x y : X) : Set G := {g | g • y = x}

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem measurableSet_transporterSet (x y : X) : MeasurableSet (transporterSet (G := G) x y) :=
  (isClosed_eq (continuous_id.smul (continuous_const (y := y))) continuous_const).measurableSet

def transporterCoefficient (a : HaarCrossedProduct α μ) (x y : X) : HaarCrossedProduct α μ :=
  restrictSupport (measurableSet_transporterSet x y) a

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] in
omit [CompleteSpace A] in
private theorem setIntegral_transporter_mul (a b : HaarCrossedProduct α μ) (x y z : X)
    {E : Set G} (hE : MeasurableSet E) :
    (∫ g in E, (transporterCoefficient a x y * transporterCoefficient b y z :
      HaarCrossedProduct α μ) g ∂μ) =
      ∫ p in viaLabel x y z ∩ (fun p : G × G => p.1*p.2) ⁻¹' E, productKernel α a b p ∂(μ.prod μ) := by
  let a' := transporterCoefficient a x y
  let b' := transporterCoefficient b y z
  change (∫ g in E, (a'*b' : HaarCrossedProduct α μ) g ∂μ) = _
  rw [integral_congr_ae (ae_restrict_of_ae (coe_mul a' b')),
    setIntegral_twistedConvolution_endpoint μ α a'.integrable b'.integrable hE]
  have hpre : MeasurableSet ((fun p : G × G => p.1*p.2) ⁻¹' E) :=
    (measurable_fst.mul measurable_snd) hE
  rw [← integral_indicator ((measurableSet_viaLabel x y z).inter hpre)]
  have ha : a' =ᵐ[μ] (transporterSet x y).indicator a :=
    coe_restrictSupport (measurableSet_transporterSet x y) a
  have hb : b' =ᵐ[μ] (transporterSet y z).indicator b :=
    coe_restrictSupport (measurableSet_transporterSet y z) b
  apply integral_congr_ae
  filter_upwards [quasiMeasurePreserving_fst.ae ha,quasiMeasurePreserving_snd.ae hb] with p ha hb
  by_cases h : p.1*p.2 ∈ E
  · rw [indicator_of_mem (show p ∈ (fun p : G × G => p.1*p.2) ⁻¹' E from h)]
    by_cases hp : p.1 ∈ transporterSet x y <;> by_cases hq : p.2 ∈ transporterSet y z
    · have hv : p ∈ viaLabel (G := G) x y z ∩ (fun p : G × G => p.1*p.2) ⁻¹' E := ⟨⟨hp,hq⟩,h⟩
      rw [indicator_of_mem hv]
      simp [productKernel,ha,hb,hp,hq]
    · have hv : p ∉ viaLabel (G := G) x y z ∩ (fun p : G × G => p.1*p.2) ⁻¹' E := fun hz => hq hz.1.2
      rw [indicator_of_notMem hv]
      simp [productKernel,ha,hb,hp,hq]
    · have hv : p ∉ viaLabel (G := G) x y z ∩ (fun p : G × G => p.1*p.2) ⁻¹' E := fun hz => hp hz.1.1
      rw [indicator_of_notMem hv]
      simp [productKernel,ha,hb,hp,hq]
    · have hv : p ∉ viaLabel (G := G) x y z ∩ (fun p : G × G => p.1*p.2) ⁻¹' E := fun hz => hp hz.1.1
      rw [indicator_of_notMem hv]
      simp [productKernel,ha,hb,hp,hq]
  · rw [indicator_of_notMem (show p ∉ (fun p : G × G => p.1*p.2) ⁻¹' E from h),
      indicator_of_notMem (show p ∉ viaLabel (G := G) x y z ∩
        (fun p : G × G => p.1*p.2) ⁻¹' E from fun he => h he.2)]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] in
theorem hasSum_transporter_mul_setIntegral (a b : HaarCrossedProduct α μ) (x z : X)
    {E : Set G} (hE : MeasurableSet E) :
    HasSum (fun y : X => ∫ g in E, (transporterCoefficient a x y * transporterCoefficient b y z :
      HaarCrossedProduct α μ) g ∂μ)
      (∫ g in E, transporterCoefficient (a*b) x z g ∂μ) := by
  simp_rw [setIntegral_transporter_mul a b x _ z hE]
  have h := hasSum_integral_viaLabel a b x z
    (V := (fun p : G × G => p.1*p.2) ⁻¹' E) ((measurable_fst.mul measurable_snd) hE)
  have hT := measurableSet_transporterSet (G := G) x z
  change HasSum _ (∫ g in E, restrictSupport hT (a*b) g ∂μ)
  rw [integral_congr_ae (ae_restrict_of_ae (coe_restrictSupport hT (a*b))),
    integral_indicator hT, Measure.restrict_restrict hT,
    integral_congr_ae (ae_restrict_of_ae (coe_mul a b)),
    setIntegral_twistedConvolution_endpoint μ α a.integrable b.integrable (hT.inter hE)]
  have hpre : MeasurableSet ((fun p : G × G => p.1*p.2) ⁻¹' (transporterSet x z ∩ E)) :=
    (measurable_fst.mul measurable_snd) (hT.inter hE)
  rw [integral_indicator hpre]
  exact h

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem norm_transporterCoefficient (a : HaarCrossedProduct α μ) (x y : X) :
    ‖transporterCoefficient a x y‖ = ∫ g in transporterSet x y, ‖a g‖ ∂μ := by
  rw [transporterCoefficient,norm_eq]
  have hi := coe_restrictSupport (measurableSet_transporterSet x y) a
  rw [integral_congr_ae (hi.mono fun _ hx => congrArg norm hx)]
  simp_rw [norm_indicator_eq_indicator_norm,integral_indicator (measurableSet_transporterSet x y)]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
private theorem norm_transporterCoefficient_le (a : HaarCrossedProduct α μ) (x y : X) :
    ‖transporterCoefficient a x y‖ ≤ ‖a‖ := by
  rw [norm_transporterCoefficient,norm_eq]
  exact setIntegral_le_integral a.integrable.norm (ae_of_all _ fun _ => norm_nonneg _)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem hasSum_norm_transporterCoefficient (a : HaarCrossedProduct α μ) (x : X) :
    HasSum (fun y : X => ‖transporterCoefficient a x y‖) ‖a‖ := by
  have huniv : (⋃ y, transporterSet (G := G) x y) = univ := by
    refine eq_univ_of_forall fun g => mem_iUnion.mpr ?_
    exact ⟨g⁻¹ • x,smul_inv_smul _ _⟩
  have hd : Pairwise fun y y' : X =>
      Disjoint (transporterSet (G := G) x y) (transporterSet x y') := by
    intro y y' h
    exact Set.disjoint_left.mpr fun g hy hy' =>
      h ((MulAction.injective g) (hy.trans hy'.symm))
  rw [norm_eq a]
  simp_rw [norm_transporterCoefficient]
  have hs := hasSum_integral_iUnion (fun y => measurableSet_transporterSet (G := G) x y) hd
    a.integrable.norm.integrableOn
  simpa only [huniv,restrict_univ] using hs

private def setIntegralCLM (E : Set G) : HaarCrossedProduct α μ →L[𝕜] A := by
  let L : HaarCrossedProduct α μ →ₗ[𝕜] A :=
    { toFun := fun a => ∫ g in E, a g ∂μ
      map_add' := fun a b => by
        rw [integral_congr_ae (ae_restrict_of_ae (coe_add a b))]
        change (∫ g in E, a g+b g ∂μ) = _
        exact integral_add a.integrable.integrableOn b.integrable.integrableOn
      map_smul' := fun c a => by
        change (∫ g in E, (c • a : HaarCrossedProduct α μ) g ∂μ) = _
        rw [integral_congr_ae (ae_restrict_of_ae (coe_smul c a))]
        exact integral_smul c (a : G → A) }
  refine L.mkContinuous 1 fun a => ?_
  change ‖∫ g in E, a g ∂μ‖ ≤ 1*‖a‖
  rw [one_mul,norm_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_le_integral a.integrable.norm (ae_of_all _ fun _ => norm_nonneg _)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem hasSum_transporter_mul (a b : HaarCrossedProduct α μ) (x z : X) :
    HasSum (fun y : X => transporterCoefficient a x y * transporterCoefficient b y z)
      (transporterCoefficient (a*b) x z) := by
  let f := fun y : X => transporterCoefficient a x y * transporterCoefficient b y z
  have hs : Summable f := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun y => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_transporterCoefficient_le b y z) (norm_nonneg _)))
    ((hasSum_norm_transporterCoefficient a x).summable.mul_right ‖b‖)).of_norm
  have he : (∑' y, f y) = transporterCoefficient (a*b) x z := by
    apply HaarCrossedProduct.ext
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (HaarCrossedProduct.integrable _)
      (HaarCrossedProduct.integrable _)
    intro E hE _
    exact ((setIntegralCLM E).hasSum hs.hasSum).unique (hasSum_transporter_mul_setIntegral a b x z hE)
  rw [← he]
  exact hs.hasSum

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def unitizedTransportCoefficient (a : B) (x y : X) : B := by
  classical
  exact toLp 1 ⟨if x = y then (ofLp a).fst else 0, transporterCoefficient (ofLp a).snd x y⟩

private def restrictSupportLinear {E : Set G} (hE : MeasurableSet E) :
    HaarCrossedProduct α μ →ₗ[𝕜] HaarCrossedProduct α μ where
  toFun := restrictSupport hE
  map_add' a b := by
    apply HaarCrossedProduct.ext
    filter_upwards [coe_restrictSupport hE (a+b),coe_restrictSupport hE a,coe_restrictSupport hE b,
      coe_add a b,coe_add (restrictSupport hE a) (restrictSupport hE b)] with g h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases hg : g ∈ E <;> simp [hg,h₄,Pi.add_apply]
  map_smul' c a := by
    apply HaarCrossedProduct.ext
    filter_upwards [coe_restrictSupport hE (c • a),coe_restrictSupport hE a,
      coe_smul c a,coe_smul c (restrictSupport hE a)] with g h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁,h₄,Pi.smul_apply,h₂]
    by_cases hg : g ∈ E <;> simp [hg,h₃,Pi.smul_apply]

private def unitizedCoordinatesCLM : (𝕜 × HaarCrossedProduct α μ) →L[𝕜] B where
  toLinearMap := {
    toFun := fun p => toLp 1 ⟨p.1,p.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  cont := (uniformEquiv_unitization_addEquiv_prod 𝕜 (HaarCrossedProduct α μ)).symm.continuous.comp
    (homeomorphProd 1 𝕜 (HaarCrossedProduct α μ)).symm.continuous

theorem hasSum_unitizedTransport_mul (a b : B) (x z : X) :
    HasSum (fun y : X => unitizedTransportCoefficient a x y * unitizedTransportCoefficient b y z)
      (unitizedTransportCoefficient (a*b) x z) := by
  classical
  let c := (ofLp a).fst
  let d := (ofLp b).fst
  let f := (ofLp a).snd
  let g := (ofLp b).snd
  let D := fun y : X => if y = x then (if x = z then c*d else 0) else 0
  let L := fun y : X => if y = x then c • transporterCoefficient g x z else 0
  let R := fun y : X => if y = z then d • transporterCoefficient f x z else 0
  let P := fun y : X => transporterCoefficient f x y * transporterCoefficient g y z
  have hs : HasSum D (if x = z then c*d else 0) := hasSum_ite_eq _ _
  have hl : HasSum L (c • transporterCoefficient g x z) := hasSum_ite_eq _ _
  have hr : HasSum R (d • transporterCoefficient f x z) := hasSum_ite_eq _ _
  have hp : HasSum P (transporterCoefficient (f*g) x z) := hasSum_transporter_mul f g x z
  have he (y : X) : unitizedTransportCoefficient a x y * unitizedTransportCoefficient b y z =
      unitizedCoordinatesCLM (D y,L y+R y+P y) := by
    apply ofLp_injective 1
    apply Unitization.ext
    · change (if x = y then c else 0)*(if y = z then d else 0) = D y
      by_cases hx : y = x
      · subst y; simp [D,mul_ite]
      · simp [D,hx,Ne.symm hx]
    · change (((ofLp (unitizedTransportCoefficient a x y)) * (ofLp (unitizedTransportCoefficient b y z))).snd) = _
      rw [Unitization.snd_mul]
      change (if x = y then c else 0) • transporterCoefficient g y z +
        (if y = z then d else 0) • transporterCoefficient f x y + P y = L y+R y+P y
      have hl' : (if x = y then c else 0) • transporterCoefficient g y z = L y := by
        by_cases h : y = x
        · subst y; simp [L]
        · simp [L,h,Ne.symm h]
      have hr' : (if y = z then d else 0) • transporterCoefficient f x y = R y := by
        by_cases h : y = z
        · subst y; simp [R]
        · simp [R,h]
      rw [hl',hr']
  have ht : unitizedTransportCoefficient (a*b) x z = unitizedCoordinatesCLM
      ((if x = z then c*d else 0),c • transporterCoefficient g x z+d • transporterCoefficient f x z+
        transporterCoefficient (f*g) x z) := by
    apply ofLp_injective 1
    apply Unitization.ext
    · rfl
    · let T := restrictSupportLinear (α := α) (μ := μ) (measurableSet_transporterSet (G := G) x z)
      change T (c • g+d • f+f*g) = c • T g+d • T f+T (f*g)
      simp
  simp_rw [he,ht]
  exact unitizedCoordinatesCLM.hasSum (hs.prodMk ((hl.add hr).add hp))

theorem hasSum_norm_unitizedTransportCoefficient (a : B) (x : X) :
    HasSum (fun y : X => ‖unitizedTransportCoefficient a x y‖) ‖a‖ := by
  classical
  have h (y : X) : ‖unitizedTransportCoefficient a x y‖ =
    (if y = x then ‖(ofLp a).fst‖ else 0)+‖transporterCoefficient (ofLp a).snd x y‖ := by
    rw [WithLp.unitization_norm_def]
    by_cases h : y = x
    · subst y; simp [unitizedTransportCoefficient]
    · simp [unitizedTransportCoefficient,h,Ne.symm h]
  simp_rw [h]
  rw [WithLp.unitization_norm_def]
  exact (hasSum_ite_eq x ‖(ofLp a).fst‖).add (hasSum_norm_transporterCoefficient (ofLp a).snd x)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem hasSum_transporterCoefficient (a : HaarCrossedProduct α μ) (x : X) :
    HasSum (fun y : X => transporterCoefficient a x y) a := by
  have hs := (hasSum_norm_transporterCoefficient a x).summable.of_norm
  have he : (∑' y, transporterCoefficient a x y) = a := by
    apply HaarCrossedProduct.ext
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (HaarCrossedProduct.integrable _) a.integrable
    intro E hE _
    have hd : Pairwise fun y y' : X => Disjoint (transporterSet (G := G) x y ∩ E)
        (transporterSet x y' ∩ E) := by
      intro y y' h
      apply Set.disjoint_left.mpr
      exact fun g hg hg' => h ((MulAction.injective g) (hg.1.trans hg'.1.symm))
    have hU : (⋃ y, transporterSet (G := G) x y ∩ E) = E := by
      ext t
      constructor
      · intro ht; obtain ⟨y,hy⟩ := mem_iUnion.mp ht; exact hy.2
      · intro ht; exact mem_iUnion.mpr ⟨t⁻¹ • x,smul_inv_smul _ _,ht⟩
    have hsum := hasSum_integral_iUnion (fun y => (measurableSet_transporterSet (G := G) x y).inter hE)
      hd a.integrable.integrableOn
    rw [hU] at hsum
    have hcol (y : X) : setIntegralCLM E (transporterCoefficient a x y) =
        ∫ g in transporterSet x y ∩ E, a g ∂μ := by
      change (∫ g in E, transporterCoefficient a x y g ∂μ) = _
      rw [transporterCoefficient,integral_congr_ae
        (ae_restrict_of_ae (coe_restrictSupport (measurableSet_transporterSet (G := G) x y) a)),
        integral_indicator (measurableSet_transporterSet (G := G) x y),
        Measure.restrict_restrict (measurableSet_transporterSet (G := G) x y)]
    exact ((setIntegralCLM E).hasSum hs.hasSum).unique (hsum.congr_fun fun y => hcol y)
  simpa only [he] using hs.hasSum

theorem hasSum_unitizedTransportCoefficient (a : B) (x : X) :
    HasSum (fun y : X => unitizedTransportCoefficient a x y) a := by
  classical
  have h (y : X) : unitizedTransportCoefficient a x y =
      unitizedCoordinatesCLM ((if y = x then (ofLp a).fst else 0),transporterCoefficient (ofLp a).snd x y) := by
    by_cases he : y = x
    · subst y; simp [unitizedTransportCoefficient,unitizedCoordinatesCLM]
    · simp [unitizedTransportCoefficient,unitizedCoordinatesCLM,he,Ne.symm he]
  simp_rw [h]
  exact unitizedCoordinatesCLM.hasSum
    ((hasSum_ite_eq x (ofLp a).fst).prodMk (hasSum_transporterCoefficient (ofLp a).snd x))

end Bost.LocallyCompact.HaarCrossedProduct
