module

public import Bost.LocallyCompact.CompactInducedHaarAdjoint

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Pointwise ZeroAtInfty

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]

local notation "D" => CompactInducedCoefficients β
local notation "π" => (QuotientGroup.mk : G → G ⧸ K)
local notation "α" => compactInducedCoefficientAction β
local notation "F" => compactInducedHaarKernel β

def InducedKernelSupported (f : G → D) (L R : Set (G ⧸ K)) : Prop :=
  ∀ x y, π x ∉ L ∨ π y ∉ R → F f x y = 0

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [StarModule ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem inducedKernelSupported_mono {f : G → D} {L R L' R' : Set (G ⧸ K)}
    (h : InducedKernelSupported β f L R) (hL : L ⊆ L') (hR : R ⊆ R') :
    InducedKernelSupported β f L' R' := by
  intro x y hxy
  exact h x y (hxy.imp (fun hx hx' => hx (hL hx')) (fun hy hy' => hy (hR hy')))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [StarModule ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem support_subset_endpoints_mul {f : G → D} {L R : Set (G ⧸ K)}
    (hf : InducedKernelSupported β f L R) : Function.support f ⊆ π ⁻¹' L * (π ⁻¹' R)⁻¹ := by
  intro g hg
  by_contra h
  apply hg
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have hx : (π x ∉ L) ∨ (π (g⁻¹ * x) ∉ R) := by
    by_contra! hxy
    apply h
    refine ⟨x, hxy.1, (g⁻¹ * x)⁻¹, ?_, ?_⟩
    · rw [Set.mem_inv, inv_inv]
      exact hxy.2
    · change x * (g⁻¹ * x)⁻¹ = g
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have he : x * (g⁻¹ * x)⁻¹ = g := by
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  change (f g).val x = 0
  simpa only [compactInducedHaarKernel, he] using hf x (g⁻¹ * x) hx

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [StarModule ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem hasCompactSupport_inducedKernelSupported (hK : IsCompact (K : Set G))
    {f : G → D} {L R : Set (G ⧸ K)} (hf : InducedKernelSupported β f L R)
    (hL : IsCompact L) (hR : IsCompact R) : HasCompactSupport f := by
  have hC : IsCompact (π ⁻¹' L * (π ⁻¹' R)⁻¹) :=
    (isCompact_preimage_compactCosetProjection K hK hL).mul
      (isCompact_preimage_compactCosetProjection K hK hR).inv
  exact hC.of_isClosed_subset isClosed_closure
    (closure_minimal (support_subset_endpoints_mul β hf) hC.isClosed)

section Cutoff

variable (φ ψ : C₀(G ⧸ K, ℝ))

def compactInducedHaarBiCutoff (f : G → D) (g : G) : D :=
  compactInducedBaseScalar β φ (α g (compactInducedBaseScalar β ψ (α g⁻¹ (f g))))

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem compactInducedHaarBiCutoff_kernel (f : G → D) (x y : G) :
    F (compactInducedHaarBiCutoff β φ ψ f) x y = (φ (π x) * ψ (π y)) • F f x y := by
  have he : (x * y⁻¹)⁻¹ * x = y := by rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  change φ (π x) • (ψ (π ((x * y⁻¹)⁻¹ * x)) • (f (x * y⁻¹)).val
    ((x * y⁻¹)⁻¹⁻¹ * ((x * y⁻¹)⁻¹ * x))) = _
  rw [inv_inv, mul_inv_cancel_left, he, smul_smul]
  rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem compactInducedHaarBiCutoff_supported (f : G → D) :
    InducedKernelSupported β (compactInducedHaarBiCutoff β φ ψ f) (tsupport φ) (tsupport ψ) := by
  intro x y h
  rw [compactInducedHaarBiCutoff_kernel]
  rcases h with hx | hy
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_smul]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] in
theorem norm_compactInducedBaseScalar_le (f : D) :
    ‖compactInducedBaseScalar β φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  change ‖(compactInducedBaseScalar β φ f).val.toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖φ (π x) • f.val x‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul (φ.toBCF.norm_coe_le_norm _) (f.val.toBCF.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] in
theorem continuous_compactInducedBaseScalar : Continuous (compactInducedBaseScalar β φ) := by
  let L : D →+ D :=
    { toFun := compactInducedBaseScalar β φ
      map_zero' := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => smul_zero _)
      map_add' _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => smul_add _ _ _) }
  exact AddMonoidHomClass.continuous_of_bound L ‖φ‖ (norm_compactInducedBaseScalar_le β φ)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem continuous_compactInducedHaarBiCutoff {f : G → D} (hf : Continuous f) :
    Continuous (compactInducedHaarBiCutoff β φ ψ f) := by
  let a (z : G × D) : D := α z.1 z.2
  let u (g : G) : D := compactInducedBaseScalar β ψ (a (g⁻¹, f g))
  have ha : Continuous a := (compactInducedCoefficientAction β).continuous_uncurry
  have hu : Continuous u := (continuous_compactInducedBaseScalar β ψ).comp
    (ha.comp (continuous_inv.prodMk hf))
  have hpair : Continuous (fun g : G => (g, u g)) := continuous_id.prodMk hu
  let w (g : G) := a (g, u g)
  have hw : Continuous w := ha.comp hpair
  exact (continuous_compactInducedBaseScalar β φ).comp hw

end Cutoff

section Operations

variable [inducedRealSpace : NormedSpace ℝ (CompactInducedCoefficients β)]

local instance : Module ℝ (CompactInducedCoefficients β) := inducedRealSpace.toModule

variable [IsScalarTower ℝ 𝕜 (CompactInducedCoefficients β)]
    [IsScalarTower ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [SMulCommClass ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    (μ : Measure G) [IsHaarMeasure μ]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [StarModule ℝ A]
    [IsScalarTower ℝ 𝕜 D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem inducedKernelSupported_convolution {f u : G → D} {L M M' R : Set (G ⧸ K)}
    (hf : InducedKernelSupported β f L M) (hu : InducedKernelSupported β u M' R)
    (hfi : ∀ t, Integrable (fun g => f g * α g (u (g⁻¹ * t))) μ) :
    InducedKernelSupported β (twistedConvolution α μ f u) L R := by
  intro x y h
  rw [compactInducedHaarKernel_convolution β μ f u x y (hfi _)]
  have hzero : (fun z => F f x z * F u z y) = 0 := by
    funext z
    rcases h with hx | hy
    · rw [hf x z (Or.inl hx), zero_mul, Pi.zero_apply]
    · rw [hu z y (Or.inr hy), mul_zero, Pi.zero_apply]
  rw [hzero]
  exact integral_zero' _ _

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsScalarTower ℝ A A]
  [SMulCommClass ℝ A A] [CompleteSpace A] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] in
omit [T2Space G] in
theorem inducedKernelSupported_star {f : G → D} {L R : Set (G ⧸ K)}
    (hf : InducedKernelSupported β f L R) :
    InducedKernelSupported β (starRepresentative α f) R L := by
  intro x y h
  have he : compactInducedHaarHalfDensityKernel β (starRepresentative α f) x y = 0 := by
    rw [compactInducedHaarHalfDensityKernel_star, compactInducedHaarHalfDensityKernel,
      hf y x h.symm, smul_zero, star_zero]
  change inducedHaarKernelWeight x y • F (starRepresentative α f) x y = 0 at he
  have hp : 0 < inducedHaarKernelWeight x y := by
    have hprod := inducedHaarKernelWeight_mul x y x
    rw [inducedHaarKernelWeight_self] at hprod
    have hn : 0 ≤ inducedHaarKernelWeight x y := Real.sqrt_nonneg _
    exact lt_of_le_of_ne hn (fun hz => by rw [← hz, zero_mul] at hprod; exact zero_ne_one hprod)
  exact (smul_eq_zero.mp he).resolve_left hp.ne'

end Operations

end Bost.LocallyCompact
