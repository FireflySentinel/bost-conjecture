module

public import Bost.Amenable.HigsonKasparovCutoffFunction
public import Bost.KK.ProperSupportedObject
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Central

variable (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

def complexCut (φ : C_c(X, ℝ)) : C₀(X, ℂ) :=
  ⟨⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩,
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).is_zero_at_infty⟩

@[simp] theorem complexCut_apply (φ : C_c(X, ℝ)) (x : X) : complexCut P φ x = (φ x : ℂ) := rfl

def central (φ : C_c(X, ℝ)) : A := P.centerHom (complexCut P φ)

theorem central_commute (φ : C_c(X, ℝ)) (a : A) : Commute (central P φ) a := P.central _ a

theorem central_mul (φ ψ : C_c(X, ℝ)) : central P φ * central P ψ = central P (φ * ψ) := by
  rw [central, central, central, ← map_mul]
  congr 1
  ext x
  change (φ x : ℂ) * (ψ x : ℂ) = ((φ x * ψ x : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

theorem central_star (φ : C_c(X, ℝ)) : star (central P φ) = central P φ := by
  rw [central, ← map_star]
  congr 1
  ext x
  change star (φ x : ℂ) = (φ x : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal]

def translateCut (g : G) (φ : C_c(X, ℝ)) : C_c(X, ℝ) :=
  ⟨⟨fun x => φ (g • x), φ.continuous.comp (continuous_const_smul g)⟩,
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.smul g)⟩

@[simp] theorem translateCut_apply (g : G) (φ : C_c(X, ℝ)) (x : X) :
    translateCut P g φ x = φ (g • x) := rfl

theorem action_central (g : G) (φ : C_c(X, ℝ)) :
    P.obj.alg.action g (central P φ) = central P (translateCut P g⁻¹ φ) :=
  P.equivariant g _ _ fun _ => rfl

end Central

structure ExtensionLift [IsTopologicalGroup G] (P : ProperSupportedObject.{u,v} G) {D : Bost.KK.Obj.{u} ℂ G}
    (E : EquivariantHilbertModule.{u} D.alg.action) where
  lift : P.obj.alg.carrier →L[ℂ] E.NormContinuousEndomorphismAlgebra
  norm_le (a : P.obj.alg.carrier) : ‖lift a‖ ≤ ‖a‖
  map_star (a : P.obj.alg.carrier) : lift (star a) = star (lift a)
  positive (n : ℕ) (a : Fin n → P.obj.alg.carrier) (y : Fin n → E.hilbert.V) :
    ∃ b : D.alg.carrier, ∑ i, ∑ j, E.hilbert.inner (y i)
      ((E.normContinuousEndomorphism (lift (star (a i) * a j))).val (y j)) = star b * b
  mul_compact (a b : P.obj.alg.carrier) :
    (E.normContinuousEndomorphism (lift a * lift b - lift (a * b))).val ∈ E.hilbert.compactOperators
  equivariant_compact (g : G) (a : P.obj.alg.carrier) :
    (E.normContinuousEndomorphism (E.normContinuousEndomorphismAction g (lift a) -
      lift (P.obj.alg.action g a))).val ∈ E.hilbert.compactOperators

section Operators

variable [IsTopologicalGroup G] {D : Bost.KK.Obj.{u} ℂ G}
  (E : EquivariantHilbertModule.{u} D.alg.action)

local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V

def operatorCLM : C →L[ℂ] (V →L[ℂ] V) :=
  LinearMap.mkContinuous
    { toFun := fun T => (E.normContinuousEndomorphism T).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun T => (one_mul ‖T‖).symm.le

omit [IsTopologicalGroup G] in
@[simp] theorem operatorCLM_apply (T : C) : operatorCLM E T = (E.normContinuousEndomorphism T).val :=
  rfl

def compactPart : Submodule ℂ C := E.hilbert.compactOperators.comap (operatorCLM E).toLinearMap

omit [IsTopologicalGroup G] in
theorem mem_compactPart (T : C) :
    T ∈ compactPart E ↔ (E.normContinuousEndomorphism T).val ∈ E.hilbert.compactOperators :=
  Iff.rfl

omit [IsTopologicalGroup G] in
theorem isClosed_compactPart : IsClosed (compactPart E : Set C) :=
  E.hilbert.isClosed_compactOperators.preimage (operatorCLM E).continuous

omit [IsTopologicalGroup G] in
theorem compactPart_mul_left (S : C) {T : C} (hT : T ∈ compactPart E) : S * T ∈ compactPart E :=
  E.hilbert.adjointable_mul_mem_compact (E.normContinuousEndomorphism S) hT

omit [IsTopologicalGroup G] in
theorem compactPart_mul_right (S : C) {T : C} (hT : T ∈ compactPart E) : T * S ∈ compactPart E :=
  E.hilbert.mul_adjointable_mem_compact (E.normContinuousEndomorphism S) hT

omit [IsTopologicalGroup G] in
theorem compactPart_star {T : C} (hT : T ∈ compactPart E) : star T ∈ compactPart E :=
  E.hilbert.star_mem_compactIdeal ((E.hilbert.mem_compactIdeal _).mpr hT) |>
    (E.hilbert.mem_compactIdeal _).mp

theorem compactPart_translate (g : G) {T : C} (hT : T ∈ compactPart E) :
    E.normContinuousEndomorphismAction g T ∈ compactPart E :=
  E.translate_mem_compact g hT

theorem continuous_action_comp {Y : Type*} [TopologicalSpace Y] {g : Y → G} {T : Y → C}
    (hg : Continuous g) (hT : Continuous T) :
    Continuous fun y => E.normContinuousEndomorphismAction (g y) (T y) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Continuous fun y => E.normContinuousEndomorphismAction (g y) (T y₀) :=
    (IsometricAction.StronglyContinuous.continuous_orbit (α := E.normContinuousEndomorphismAction)
      (T y₀)).comp hg
  have h2 : Tendsto (fun y => ‖T y - T y₀‖ + ‖E.normContinuousEndomorphismAction (g y) (T y₀) -
      E.normContinuousEndomorphismAction (g y₀) (T y₀)‖) (𝓝 y₀) (𝓝 (0 + 0)) :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hT.tendsto y₀)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (h1.tendsto y₀)))
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h2
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (E.normContinuousEndomorphismAction (g y) (T y₀)) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub, E.normContinuousEndomorphismAction.norm_apply]

theorem translate_zero (g : G) : E.normContinuousEndomorphismAction g 0 = 0 :=
  E.normContinuousEndomorphism_injective (Subtype.ext (map_zero (E.translateMap g)))

theorem translate_add (g : G) (x y : C) : E.normContinuousEndomorphismAction g (x + y) =
    E.normContinuousEndomorphismAction g x + E.normContinuousEndomorphismAction g y :=
  E.normContinuousEndomorphism_injective (E.adjointableTranslate_add g _ _)

theorem translate_adjoint (g : G) (T : C) :
    E.normContinuousEndomorphismAction g (star T) =
      star (E.normContinuousEndomorphismAction g T) :=
  IsometricAction.PreservesStar.map_star (α := E.normContinuousEndomorphismAction) g T

end Operators

section Average

variable [MeasurableSpace G] (μ : Measure G) (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier

structure Cutoff where
  weight : C(P.space, ℝ)
  nonneg (x : P.space) : 0 ≤ weight x
  proper (K : Set P.space) : IsCompact K → ∃ L : Set P.space, IsCompact L ∧
    ∀ (g : G), ∀ x ∈ K, weight (g • x) ≠ 0 → g • x ∈ L
  integral_eq_one (x : P.space) : ∫ g, weight (g⁻¹ • x) ∂μ = 1

theorem nonempty_cutoff [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [IsHaarMeasure μ] : Nonempty (Cutoff μ P) := by
  obtain ⟨c, h0, hp, h1⟩ : ∃ c : C(P.space, ℝ), _ := exists_properCutoff μ
  exact ⟨⟨c, h0, hp, h1⟩⟩

variable {μ P}
variable (c : Cutoff μ P) (f : C_c(P.space, ℝ))

theorem exists_support : ∃ L : Set P.space, IsCompact L ∧ ∀ (g : G) (x : P.space),
    c.weight x ≠ 0 → f (g • x) ≠ 0 → x ∈ L := by
  obtain ⟨L, hL, h⟩ := c.proper (tsupport f) f.hasCompactSupport
  refine ⟨L, hL, fun g x hc hf => ?_⟩
  have h1 := h g⁻¹ (g • x) (subset_tsupport _ hf)
  rw [inv_smul_smul] at h1
  exact h1 hc

def rootCut (g : G) : C_c(P.space, ℝ) :=
  ⟨⟨fun x => √(c.weight x * f (g • x)),
      Real.continuous_sqrt.comp (c.weight.continuous.mul
        (f.continuous.comp (continuous_const_smul g)))⟩, by
    obtain ⟨L, hL, h⟩ := exists_support c f
    refine HasCompactSupport.intro hL fun x hx => ?_
    change √(c.weight x * f (g • x)) = 0
    have h0 : c.weight x * f (g • x) = 0 := by
      by_contra hne
      exact hx (h g x (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
    rw [h0, Real.sqrt_zero]⟩

@[simp] theorem rootCut_apply (g : G) (x : P.space) : rootCut c f g x = √(c.weight x * f (g • x)) := rfl

theorem exists_rootCut_support : ∃ S : Set G, IsCompact S ∧ ∀ g ∉ S, rootCut c f g = 0 := by
  obtain ⟨L, hL, h⟩ := exists_support c f
  refine ⟨{g : G | ∃ x ∈ L, g • x ∈ tsupport f},
    isCompact_transporter hL f.hasCompactSupport, fun g hg => ?_⟩
  ext x
  change √(c.weight x * f (g • x)) = 0
  have h0 : c.weight x * f (g • x) = 0 := by
    by_contra hne
    exact hg ⟨x, h g x (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
      subset_tsupport _ (right_ne_zero_of_mul hne)⟩
  rw [h0, Real.sqrt_zero]

theorem continuous_complexCut_rootCut :
    Continuous fun g : G => complexCut P (rootCut c f g) := by
  obtain ⟨L, hL, h⟩ := exists_support c f
  refine continuous_iff_continuousAt.mpr fun g₀ => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hF : Continuous fun z : G × P.space => ((rootCut c f z.1 z.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((c.weight.continuous.comp continuous_snd).mul (f.continuous.comp continuous_smul)))
  have h1 : ∀ᶠ g in 𝓝 g₀, ∀ x ∈ L,
      dist ((rootCut c f g x : ℝ) : ℂ) ((rootCut c f g₀ x : ℝ) : ℂ) < ε / 2 := by
    refine hL.eventually_forall_of_forall_eventually fun x _ => ?_
    have h2 : Continuous fun z : G × P.space =>
        dist ((rootCut c f z.1 z.2 : ℝ) : ℂ) ((rootCut c f g₀ z.2 : ℝ) : ℂ) :=
      hF.dist (hF.comp (continuous_const.prodMk continuous_snd))
    refine h2.continuousAt.eventually_lt continuousAt_const ?_
    rw [dist_self]
    exact half_pos hε
  filter_upwards [h1] with g hg
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  change ‖((rootCut c f g x : ℝ) : ℂ) - ((rootCut c f g₀ x : ℝ) : ℂ)‖ ≤ ε / 2
  by_cases hx : x ∈ L
  · rw [← dist_eq_norm]
    exact (hg x hx).le
  have h0 (k : G) : rootCut c f k x = 0 := by
    change √(c.weight x * f (k • x)) = 0
    have h0 : c.weight x * f (k • x) = 0 := by
      by_contra hne
      exact hx (h k x (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
    rw [h0, Real.sqrt_zero]
  rw [h0, h0, sub_self, norm_zero]
  exact (half_pos hε).le

def rootElement (g : G) : A := central P (rootCut c f g)

theorem continuous_rootElement : Continuous (rootElement c f) := by
  have h : Continuous P.centerHom := AddMonoidHomClass.continuous_of_bound P.centerHom 1
    fun x => (NonUnitalStarAlgHom.norm_apply_le P.centerHom x).trans_eq (one_mul _).symm
  exact h.comp (continuous_complexCut_rootCut c f)

theorem exists_rootElement_support : ∃ S : Set G, IsCompact S ∧ ∀ g ∉ S, rootElement c f g = 0 := by
  obtain ⟨S, hS, h⟩ := exists_rootCut_support c f
  refine ⟨S, hS, fun g hg => ?_⟩
  have h0 : complexCut P (rootCut c f g) = 0 := by
    rw [h g hg]
    ext x
    exact Complex.ofReal_zero
  rw [rootElement, central, h0, map_zero]

variable [IsTopologicalGroup G] {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action} (τ : ExtensionLift P E)

local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V

def twisted (g : G) (z : A) : A :=
  rootElement c f g * P.obj.alg.action g⁻¹ z * rootElement c f g

theorem continuous_twisted (z : A) : Continuous fun g => twisted c f g z :=
  ((continuous_rootElement c f).mul
    ((IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) z).comp
      continuous_inv)).mul (continuous_rootElement c f)

omit [IsTopologicalGroup G] in
theorem twisted_add (g : G) (z w : A) :
    twisted c f g (z + w) = twisted c f g z + twisted c f g w := by
  rw [twisted, twisted, twisted, map_add, mul_add, add_mul]

omit [IsTopologicalGroup G] in
theorem twisted_smul (g : G) (r : ℂ) (z : A) : twisted c f g (r • z) = r • twisted c f g z := by
  rw [twisted, twisted, P.obj.alg.action.map_smul, mul_smul_comm, smul_mul_assoc]

omit [IsTopologicalGroup G] in
theorem norm_twisted_le (g : G) (z : A) :
    ‖twisted c f g z‖ ≤ ‖rootElement c f g‖ ^ 2 * ‖z‖ := by
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq ?_
  rw [P.obj.alg.action.norm_apply]
  ring

def integrand (z : A) (g : G) : C :=
  E.normContinuousEndomorphismAction g (τ.lift (twisted c f g z))

theorem continuous_integrand (z : A) : Continuous (integrand c f τ z) :=
  continuous_action_comp E continuous_id (τ.lift.continuous.comp (continuous_twisted c f z))

theorem norm_integrand_le (z : A) (g : G) :
    ‖integrand c f τ z g‖ ≤ ‖rootElement c f g‖ ^ 2 * ‖z‖ := by
  rw [integrand, E.normContinuousEndomorphismAction.norm_apply]
  exact (τ.norm_le _).trans (norm_twisted_le c f g z)

variable [BorelSpace G] [IsFiniteMeasureOnCompacts μ]

theorem integrable_weightBound : Integrable (fun g => ‖rootElement c f g‖ ^ 2) μ := by
  obtain ⟨S, hS, h⟩ := exists_rootElement_support c f
  refine Continuous.integrable_of_hasCompactSupport ((continuous_rootElement c f).norm.pow 2)
    (HasCompactSupport.intro hS fun g hg => ?_)
  change ‖rootElement c f g‖ ^ 2 = 0
  rw [h g hg, norm_zero, zero_pow two_ne_zero]

theorem integrable_integrand (z : A) : Integrable (integrand c f τ z) μ := by
  obtain ⟨S, hS, h⟩ := exists_rootElement_support c f
  refine (continuous_integrand c f τ z).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hS fun g hg => ?_)
  have h0 : twisted c f g z = 0 := by rw [twisted, h g hg, zero_mul, zero_mul]
  change integrand c f τ z g = 0
  rw [integrand, h0, map_zero, translate_zero]

def averagedLinear : A →ₗ[ℂ] C where
  toFun z := ∫ g, integrand c f τ z g ∂μ
  map_add' z w := by
    rw [← integral_add (integrable_integrand c f τ z) (integrable_integrand c f τ w)]
    congr 1
    funext g
    rw [integrand, integrand, integrand, twisted_add, map_add, translate_add]
  map_smul' r z := by
    rw [RingHom.id_apply, ← integral_smul]
    congr 1
    funext g
    rw [integrand, integrand, twisted_smul, map_smul, E.normContinuousEndomorphismAction.map_smul]

def averaged : A →L[ℂ] C :=
  (averagedLinear c f τ).mkContinuous (∫ g, ‖rootElement c f g‖ ^ 2 ∂μ) fun z => by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le ((integrable_weightBound c f).mul_const _)
      (ae_of_all _ (norm_integrand_le c f τ z))

theorem averaged_apply (z : A) : averaged c f τ z = ∫ g, integrand c f τ z g ∂μ := rfl

theorem averaged_star (z : A) : averaged c f τ (star z) = star (averaged c f τ z) := by
  rw [averaged_apply, averaged_apply]
  have h (g : G) : integrand c f τ (star z) g = star (integrand c f τ z g) := by
    have hm : star (rootElement c f g) = rootElement c f g := central_star P _
    have h1 : twisted c f g (star z) = star (twisted c f g z) := by
      rw [twisted, twisted, star_mul, star_mul, hm, mul_assoc,
        IsometricAction.PreservesStar.map_star (α := P.obj.alg.action)]
    rw [integrand, integrand, h1, τ.map_star, translate_adjoint]
  simp only [h]
  exact (starL' ℝ : C ≃L[ℝ] C).integral_comp_comm (integrand c f τ z)

end Average

end Bost.Amenable.HigsonKasparov.ProperExtension
