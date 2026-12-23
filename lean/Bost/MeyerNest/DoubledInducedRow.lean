module

public import Bost.MeyerNest.DoubledSymmetricGroup
public import Bost.MeyerNest.CliffordCoefficientObject
public import Bost.Almost.SymmetricHomogeneous
public import Bost.LocallyCompact.InducedSectionTransport
public import Bost.Almost.InducedDiagonalNull
public import Bost.KK.BottProductSections

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty Pointwise

abbrev C0Fib (X Y : Type) [TopologicalSpace X] [CStarAlgebra Y] := C₀(X,Y)

def pointwiseC0Hom {X Y : Type} [TopologicalSpace X] [CStarAlgebra Y]
    (r : C₀(X,Y) → C₀(X,Y)) (T : X → Y →⋆ₐ[ℂ] Y) (σ : X → X)
    (h : ∀ b y, r b y = T y (b (σ y))) : C₀(X,Y) →⋆ₙₐ[ℂ] C₀(X,Y) where
  toFun := r
  map_zero' := ZeroAtInftyContinuousMap.ext fun y => (h 0 y).trans (map_zero (T y))
  map_add' a b := ZeroAtInftyContinuousMap.ext fun y =>
    (h _ y).trans ((map_add (T y) _ _).trans (congrArg₂ (· + ·) (h a y).symm (h b y).symm))
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun y =>
    (h _ y).trans ((map_mul (T y) _ _).trans (congrArg₂ (· * ·) (h a y).symm (h b y).symm))
  map_smul' c a := ZeroAtInftyContinuousMap.ext fun y =>
    (h _ y).trans ((map_smul (T y) c _).trans (congrArg (fun z => c • z) (h a y).symm))
  map_star' b := ZeroAtInftyContinuousMap.ext fun y =>
    (h _ y).trans ((map_star (T y) _).trans (congrArg star (h b y).symm))

theorem pointwiseC0Hom_norm {X Y : Type} [TopologicalSpace X] [CStarAlgebra Y]
    (r : C₀(X,Y) → C₀(X,Y)) (T : X → Y →⋆ₐ[ℂ] Y) (σ : X → X)
    (h : ∀ b y, r b y = T y (b (σ y))) (hσ : Function.Surjective σ) (hT : ∀ y a, ‖T y a‖ = ‖a‖)
    (b : C₀(X,Y)) : ‖pointwiseC0Hom r T σ h b‖ = ‖b‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg b)).mpr fun y =>
      (congrArg norm (h b y)).trans_le ((hT y _).trans_le (b.toBCF.norm_coe_le_norm _))
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg (pointwiseC0Hom r T σ h b))).mpr fun y => ?_
    obtain ⟨x,rfl⟩ := hσ y
    exact (hT x _).symm.trans_le ((congrArg norm (h b x)).symm.trans_le
      ((pointwiseC0Hom r T σ h b).toBCF.norm_coe_le_norm x))
theorem pointwiseC0Hom_isometry {X Y : Type} [TopologicalSpace X] [CStarAlgebra Y]
    (r : C₀(X,Y) → C₀(X,Y)) (T : X → Y →⋆ₐ[ℂ] Y) (σ : X → X)
    (h : ∀ b y, r b y = T y (b (σ y))) (hσ : Function.Surjective σ) (hT : ∀ y a, ‖T y a‖ = ‖a‖) :
    Isometry (pointwiseC0Hom r T σ h) :=
  AddMonoidHomClass.isometry_of_norm _ (pointwiseC0Hom_norm r T σ h hσ hT)
theorem continuous_c0Fib_uncurry {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [CStarAlgebra Y]
    (f : P → C0Fib X Y →⋆ₙₐ[ℂ] C0Fib X Y) (hi : ∀ i, Isometry (f i)) (hc : ∀ b, Continuous fun i => f i b) :
    Continuous fun z : P × C0Fib X Y => f z.1 z.2 :=
  Bost.Analytic.continuous_uncurry_isometric (fun i => f i) hi hc

namespace Bost.LieQuotient.SymmetricModel

open Bost.Analytic Bost.KK Bost.LocallyCompact Bost.Lafforgue Bost.Lafforgue.Dirac

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (M : SymmetricModel H)

local notation "S" => M.rangeSymGroup
local notation "V" => Lafforgue.SymGroup.V S
local notation "D" => Lafforgue.SymGroup.V (Lafforgue.SymGroup.doubled S)
local notation "C" => Lafforgue.SymGroup.chart (Lafforgue.SymGroup.doubled S)
local notation "q" => M.toChartGroup
local notation "p" => MonoidHom.comp (Lafforgue.SymGroup.doubledDiagonal S) q
local notation "B" => CliffordFibre D
local notation "F" => C0Fib V B

local instance doubledInducedAction : MulAction H V := MulAction.compHom V q
local instance doubledInducedContinuous : ContinuousSMul H V :=
  MulAction.continuousSMul_compHom (X:=V) (f:=q) M.continuous_toChartGroup
local instance doubledInducedFibre : CStarAlgebra B := cliffordFibreCStar D
local instance doubledInducedFibreCountable : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : B → (Lam D →L[ℂ] Lam D))).secondCountableTopology
local instance doubledInducedKclosed : IsClosed (M.Ktilde : Set H) := M.isClosed_Ktilde
local instance doubledInducedKlocallyCompact : LocallyCompactSpace M.Ktilde := M.isClosed_Ktilde.locallyCompactSpace

def coordinates : (V × V) ≃ₜ D :=
  (WithLp.homeomorphProd 2 V V).symm.trans (S).doubledVectorIsometry.toHomeomorph

omit [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem coordinates_smul (g : H) (x y : V) :
    p g • M.coordinates (x,y) = M.coordinates (g • x,g • y) :=
  (S).doubledVector_smul (q g) (WithLp.toLp 2 (x,y))

omit [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem continuous_doubledPoint (b : F) :
    Continuous (fun t : (H × V) × V =>
      (C).cliffordTransport (p t.1.1) (M.coordinates (t.1.2,t.2)) (b (t.1.1⁻¹ • t.2))) := by
  have hp : Continuous p := (S).continuous_doubledDiagonal.comp M.continuous_toChartGroup
  have h₁ : Continuous (fun t : (H × V) × V => p t.1.1) :=
    hp.comp (continuous_fst.comp continuous_fst)
  have h₂ : Continuous (fun t : (H × V) × V => M.coordinates (t.1.2,t.2)) :=
    M.coordinates.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h₃ : Continuous (fun t : (H × V) × V => b (t.1.1⁻¹ • t.2)) :=
    b.continuous.comp ((continuous_fst.comp continuous_fst).inv.smul continuous_snd)
  exact Continuous.comp (g := fun z : ((S).doubled.G × D) × B => (C).cliffordTransport z.1.1 z.1.2 z.2)
    (f := fun t : (H × V) × V => ((p t.1.1, M.coordinates (t.1.2,t.2)), b (t.1.1⁻¹ • t.2)))
    (C).continuous_cliffordTransport ((h₁.prodMk h₂).prodMk h₃)

def doubledRow (g : H) (x : V) (b : F) : F :=
  ⟨⟨fun y => (C).cliffordTransport (p g) (M.coordinates (x,y)) (b (g⁻¹ • y)),
    Continuous.comp (g := fun t : (H × V) × V =>
        (C).cliffordTransport (p t.1.1) (M.coordinates (t.1.2,t.2)) (b (t.1.1⁻¹ • t.2)))
      (f := fun y : V => ((g,x),y)) (M.continuous_doubledPoint b) (continuous_const.prodMk continuous_id)⟩,by
    let a := b.comp (Homeomorph.smul (α:=V) g⁻¹).toCocompactMap
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp a.zero_at_infty') ε hε] with y hy
    rw [dist_zero_right,(C).cliffordTransport_norm]
    rwa [dist_zero_right] at hy⟩

omit [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem doubledRow_apply (g : H) (x : V) (b : F) (y : V) :
    M.doubledRow g x b y = (C).cliffordTransport (p g) (M.coordinates (x,y)) (b (g⁻¹ • y)) := rfl

def doubledRowHom (g : H) (x : V) :=
  pointwiseC0Hom (X := V) (Y := B) (M.doubledRow g x) (fun y => (C).cliffordTransport (p g) (M.coordinates (x,y)))
    (fun y => g⁻¹ • y) (M.doubledRow_apply g x)

omit [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem doubledRow_norm (g : H) (x : V) (b : F) : ‖M.doubledRowHom g x b‖ = ‖b‖ :=
  pointwiseC0Hom_norm (M.doubledRow g x) (fun y => (C).cliffordTransport (p g) (M.coordinates (x,y)))
    (fun y => g⁻¹ • y) (M.doubledRow_apply g x) (fun y => ⟨g • y, inv_smul_smul g y⟩)
    (fun y a => (C).cliffordTransport_norm (p g) (M.coordinates (x,y)) a) b

omit [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem doubledRowHom_isometry (g : H) (x : V) : Isometry (M.doubledRowHom g x) :=
  pointwiseC0Hom_isometry (M.doubledRow g x) (fun y => (C).cliffordTransport (p g) (M.coordinates (x,y)))
    (fun y => g⁻¹ • y) (M.doubledRow_apply g x) (fun y => ⟨g • y, inv_smul_smul g y⟩)
    (fun y a => (C).cliffordTransport_norm (p g) (M.coordinates (x,y)) a)

omit [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem doubledRowHom_eq (g : H) (x : V) (b : F) : M.doubledRowHom g x b = M.doubledRow g x b := rfl

omit [T2Space H] [SecondCountableTopology H] in
theorem continuous_doubledRow (b : F) : Continuous fun t : H × V => M.doubledRowHom t.1 t.2 b := by
  simp only [M.doubledRowHom_eq]
  refine continuous_of_jointlyContinuous_uniform_tail (fun t : H × V => M.doubledRow t.1 t.2 b)
    (M.continuous_doubledPoint b) ?_
  intro t ε hε
  obtain ⟨J,hJ,hJn⟩ := exists_compact_mem_nhds t.1
  let A : Set V := {x : V | ε/2 ≤ ‖b x‖}
  have hA : IsCompact A := isCompact_c0_superlevel b (half_pos hε)
  have ht : t.1 ∈ J := mem_of_mem_nhds hJn
  refine ⟨J • A,hJ.smul_set hA,?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually hJn] with s hs
  intro x hx
  have hsmall (g : H) (hg : g ∈ J) : ‖b (g⁻¹ • x)‖ < ε/2 := by
    apply lt_of_not_ge
    intro hbad
    exact hx ⟨g,hg,g⁻¹ • x,hbad,smul_inv_smul g x⟩
  have h (g : H) (y : V) (hg : g ∈ J) : ‖M.doubledRow g y b x‖ < ε/2 :=
    (congrArg norm (M.doubledRow_apply g y b x)).trans_lt
      (((C).cliffordTransport_norm (p g) (M.coordinates (y,x)) (b (g⁻¹ • x))).trans_lt (hsmall g hg))
  exact (norm_sub_le (M.doubledRow s.1 s.2 b x) (M.doubledRow t.1 t.2 b x)).trans
    ((add_lt_add (h s.1 s.2 hs) (h t.1 t.2 ht)).trans_eq (add_halves ε)).le

end Bost.LieQuotient.SymmetricModel
