module

public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Bost.LocallyCompact.HaarCrossedProduct

section Banach

variable {𝕜 I E Q : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing I] [NormedSpace 𝕜 I] [NonUnitalNormedRing E] [NormedSpace 𝕜 E]
    [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q]
    (i : I →ₙₐ[𝕜] E) (q : E →ₙₐ[𝕜] Q) (s : Q →L[𝕜] E)
    (hi : ∀ a, ‖i a‖ = ‖a‖) (hq : Continuous q)
    (hSplit : ∀ a, q (s a) = a) (hZero : ∀ a, q (i a) = 0)
    (hLift : ∀ a, q a = 0 → ∃ b, i b = a)

def coefficientLinear {U V : Type*} [NonUnitalNormedRing U] [NormedSpace 𝕜 U]
    [NonUnitalNormedRing V] [NormedSpace 𝕜 V] (f : U →ₙₐ[𝕜] V) : U →ₗ[𝕜] V where
  toFun := f
  map_add' := map_add f
  map_smul' := map_smul f

def coefficientCLM {U V : Type*} [NonUnitalNormedRing U] [NormedSpace 𝕜 U]
    [NonUnitalNormedRing V] [NormedSpace 𝕜 V] (f : U →ₙₐ[𝕜] V) (hf : Continuous f) : U →L[𝕜] V :=
  ⟨coefficientLinear f,hf⟩

include hi in
theorem continuous_coefficient_of_isometric : Continuous i :=
  (AddMonoidHomClass.isometry_of_norm i hi).continuous

def coefficientKernelEquiv : I ≃ₗᵢ[𝕜] (coefficientCLM q hq).ker := by
  let d : I →ₗᵢ[𝕜] (coefficientCLM q hq).ker :=
    { toLinearMap := (coefficientLinear i).codRestrict (coefficientCLM q hq).ker hZero
      norm_map' := hi }
  exact LinearIsometryEquiv.ofSurjective d (fun x => by
    obtain ⟨y,hy⟩ := hLift x.val (show q x.val = 0 from x.property)
    exact ⟨y,Subtype.ext (show i y = x.val from hy)⟩)

def coefficientToKernel : E →L[𝕜] (coefficientCLM q hq).ker :=
  ((ContinuousLinearMap.id 𝕜 E) - s.comp (coefficientCLM q hq)).codRestrict _
    (fun a => by
      change q (a-s (q a)) = 0
      rw [map_sub,hSplit,sub_self])

def splitCoefficientRetraction : E →L[𝕜] I :=
  (coefficientKernelEquiv (i := i) (q := q) (hi := hi) (hq := hq) (hZero := hZero) (hLift := hLift)).symm.toLinearIsometry.toContinuousLinearMap.comp
    (coefficientToKernel q s hq hSplit)

theorem splitCoefficientRetraction_apply (a : E) :
    i (splitCoefficientRetraction (i := i) (q := q) (s := s) (hi := hi) (hq := hq)
      (hSplit := hSplit) (hZero := hZero) (hLift := hLift) a) = a-s (q a) := by
  let d := coefficientKernelEquiv (i := i) (q := q) (hi := hi) (hq := hq) (hZero := hZero) (hLift := hLift)
  exact congrArg Subtype.val (d.apply_symm_apply (coefficientToKernel q s hq hSplit a))

end Banach

variable {𝕜 G I E Q : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing I] [NormedSpace 𝕜 I] [NormedSpace ℝ I] [IsScalarTower ℝ 𝕜 I]
    [IsScalarTower ℝ I I] [SMulCommClass ℝ I I] [CompleteSpace I]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
    [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] [NormedSpace ℝ Q] [IsScalarTower ℝ 𝕜 Q]
    [IsScalarTower ℝ Q Q] [SMulCommClass ℝ Q Q] [CompleteSpace Q]
    {αI : IsometricAction 𝕜 G I} {αE : IsometricAction 𝕜 G E} {αQ : IsometricAction 𝕜 G Q}
    [αI.StronglyContinuous] [αE.StronglyContinuous] [αQ.StronglyContinuous]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
    {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
    (i : I →ₙₐ[𝕜] E) (q : E →ₙₐ[𝕜] Q) (s : Q →ₙₐ[𝕜] E)
    (hi : ∀ a, ‖i a‖ = ‖a‖) (hq : Continuous q) (hs : Continuous s)
    (ci : ∀ g a, i (αI g a) = αE g (i a)) (cq : ∀ g a, q (αE g a) = αQ g (q a))
    (cs : ∀ g a, s (αQ g a) = αE g (s a))

local notation "hᵢ" => continuous_coefficient_of_isometric i hi
local notation "i₁" => mapCoefficients (μ := μ) i (hᵢ) ci
local notation "q₁" => mapCoefficients (μ := μ) q hq cq
local notation "s₁" => mapCoefficients (μ := μ) s hs cs


omit [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] in
omit [IsScalarTower ℝ 𝕜 I] [IsScalarTower ℝ 𝕜 E] in
theorem isometry_mapCoefficients_of_isometry : Isometry (i₁) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  rw [norm_eq,norm_eq]
  apply integral_congr_ae
  filter_upwards [coe_mapCoefficients (μ := μ) i (hᵢ) ci a] with g hg
  exact (congrArg norm hg).trans (hi (a g))

omit [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] in
omit [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 Q] in
theorem mapCoefficients_split (hSplit : ∀ a, q (s a) = a) (a : HaarCrossedProduct αQ μ) :
    (q₁) ((s₁) a) = a := by
  apply ext
  calc
    ((q₁) ((s₁) a) : HaarCrossedProduct αQ μ) =ᵐ[μ] fun g => q ((s₁) a g) :=
      coe_mapCoefficients q hq cq ((s₁) a)
    _ =ᵐ[μ] fun g => q (s (a g)) := (coe_mapCoefficients s hs cs a).fun_comp q
    _ =ᵐ[μ] (a : G → Q) := ae_of_all _ fun g => hSplit (a g)

omit [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] in
omit [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 Q] in
theorem mapCoefficients_split_linear (sL : Q →L[𝕜] E) (hSplit : ∀ a, q (sL a) = a)
    (a : HaarCrossedProduct αQ μ) :
    (q₁) (sL.compLpL 1 μ (a : Lp Q 1 μ) : HaarCrossedProduct αE μ) = a := by
  let b : HaarCrossedProduct αE μ := sL.compLpL 1 μ (a : Lp Q 1 μ)
  apply ext
  filter_upwards [coe_mapCoefficients q hq cq b, sL.coeFn_compLpL (a : Lp Q 1 μ)] with g h₁ h₂
  exact h₁.trans ((congrArg q h₂).trans (hSplit (a g)))

omit [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] in
omit [IsScalarTower ℝ 𝕜 I] [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 Q] in
theorem mapCoefficients_split_zero (hZero : ∀ a, q (i a) = 0) (a : HaarCrossedProduct αI μ) :
    (q₁) ((i₁) a) = 0 := by
  apply ext
  calc
    ((q₁) ((i₁) a) : HaarCrossedProduct αQ μ) =ᵐ[μ] fun g => q ((i₁) a g) :=
      coe_mapCoefficients q hq cq ((i₁) a)
    _ =ᵐ[μ] fun g => q (i (a g)) := (coe_mapCoefficients i (hᵢ) ci a).fun_comp q
    _ =ᵐ[μ] (0 : G → Q) := ae_of_all _ fun g => hZero (a g)
    _ =ᵐ[μ] ((0 : HaarCrossedProduct αQ μ) : G → Q) := coe_zero.symm

omit [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] in
omit [IsScalarTower ℝ 𝕜 I] [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 Q] in
theorem exists_mapCoefficients_preimage_of_split
    (linearSection : Q →L[𝕜] E) (hSplit : ∀ a, q (linearSection a) = a) (hZero : ∀ a, q (i a) = 0)
    (hLift : ∀ a, q a = 0 → ∃ b, i b = a)
    (a : HaarCrossedProduct αE μ) (ha : (q₁) a = 0) :
    ∃ b : HaarCrossedProduct αI μ, (i₁) b = a := by
  let r := splitCoefficientRetraction (i := i) (q := q) (s := linearSection) (hi := hi) (hq := hq)
    (hSplit := hSplit) (hZero := hZero) (hLift := hLift)
  let b : HaarCrossedProduct αI μ := r.compLpL 1 μ (a : Lp E 1 μ)
  refine ⟨b,ext ?_⟩
  have hqA : (fun g => q (a g)) =ᵐ[μ] 0 := (coe_mapCoefficients q hq cq a).symm.trans
    (ha.symm ▸ (coe_zero (α := αQ) (μ := μ)))
  filter_upwards [coe_mapCoefficients i (hᵢ) ci b, r.coeFn_compLpL (a : Lp E 1 μ),hqA]
    with g hig hrg hqg
  rw [hig, show b g = r (a g) from hrg, splitCoefficientRetraction_apply, show q (a g) = 0 from hqg,
    map_zero,sub_zero]

end Bost.LocallyCompact.HaarCrossedProduct
