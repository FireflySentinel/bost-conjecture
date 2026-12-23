module

public import Bost.KK.Existence.ComplexificationData

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic Bost.Statement RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {G C : Type*} [Group G]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {γ : IsometricAction 𝕜 G C} [γ.PreservesStar] (E : EquivariantHilbertModule γ)

attribute [local instance] complexifyBReal complexifyBTower complexifyBStar complexifyBScalarTower
  complexifyBSmulComm complexifyBIsCStar complexifyBOrder complexifyBStarOrder complexifyDReal complexifyDCReal

local notation "D" => HilbertModule.adjointable E.hilbert
local notation "DC" => HilbertModule.adjointable (EquivariantHilbertModule.hilbert (complexEquivariant E))

local instance canonicalDataDCOrder : PartialOrder DC := cfDataOrder (complexEquivariant E)

section Transport

variable (N' : HilbertModule ℂ (Cx C))

local notation "N" => complexHilbert E.hilbert

local instance canonicalDataTargetReal : NormedAlgebra ℝ N'.adjointable :=
  @NormedAlgebra.restrictScalars ℝ ℂ N'.adjointable _ _ _ _ (HilbertModule.complexAdjointable N').toNormedAlgebra
local instance canonicalDataTargetAlgebra : Algebra ℝ N'.adjointable := (canonicalDataTargetReal N').toAlgebra
local instance canonicalDataTargetOrder : PartialOrder N'.adjointable :=
  @CStarAlgebra.spectralOrder N'.adjointable (HilbertModule.complexAdjointable N').toNonUnitalCStarAlgebra
local instance canonicalDataSourceOrder : PartialOrder (HilbertModule.adjointable N) := CStarAlgebra.spectralOrder _

def canonicalTransport (h : N=N') (f : D →⋆ₐ[ℝ] (N).adjointable) : D →⋆ₐ[ℝ] N'.adjointable :=
  h ▸ f

omit [γ.PreservesStar] in
theorem canonicalTransport_continuous (h : N=N') (f : D →⋆ₐ[ℝ] (N).adjointable) (hf : Continuous f) :
    Continuous (canonicalTransport E N' h f) := by
  subst h
  exact hf

omit [γ.PreservesStar] in
theorem canonicalTransport_compact (h : N=N') (f : D →⋆ₐ[ℝ] (N).adjointable)
    (hf : ∀ x : D, x.val ∈ E.hilbert.compactOperators → (f x).val ∈ (N).compactOperators) (x : D)
    (hx : x.val ∈ E.hilbert.compactOperators) : (canonicalTransport E N' h f x).val ∈ N'.compactOperators := by
  subst h
  exact hf x hx

omit [γ.PreservesStar] in
theorem canonicalTransport_pos (h : N=N') (f : D →⋆ₐ[ℝ] (N).adjointable)
    (hf : ∀ x : D, IsPos x → 0 ≤ f x) (x : D) (hx : IsPos x) : 0 ≤ canonicalTransport E N' h f x := by
  subst h
  exact hf x hx

omit [γ.PreservesStar] in
theorem canonicalTransport_re_pos (h : N=N') (g : (N).adjointable → D) (g' : N'.adjointable → D) (hg : HEq g g')
    (hp : ∀ x, 0 ≤ x → IsPos (g x)) (x : N'.adjointable) (hx : 0 ≤ x) : IsPos (g' x) := by
  subst h
  cases hg
  exact hp x hx

end Transport

local instance canonicalDataDCAlgebra : Algebra ℝ DC :=
  canonicalDataTargetAlgebra (EquivariantHilbertModule.hilbert (complexEquivariant E))
local instance canonicalDataDAlgebra : Algebra ℝ D := (complexifyDReal E.hilbert).toAlgebra
local instance canonicalDataDStar : Star D := cfDataStarSymbol E
local instance canonicalDataDCStar : Star DC :=
  cfDataComplexStarSymbol (complexEquivariant E)

def canonicalToComplex : D →⋆ₐ[ℝ] DC :=
  canonicalTransport E _ rfl (complexifyAdjointableHom E.hilbert)

theorem canonicalToComplex_continuous : Continuous (canonicalToComplex E) := by
  unfold canonicalToComplex
  exact canonicalTransport_continuous E (EquivariantHilbertModule.hilbert (complexEquivariant E)) rfl
    (complexifyAdjointableHom E.hilbert)
    (complexifyAdjointableHom_continuous E.hilbert)

theorem canonicalToComplex_compact (x : D) (hx : x.val ∈ E.hilbert.compactOperators) :
    (canonicalToComplex E x).val ∈ (EquivariantHilbertModule.hilbert (complexEquivariant E)).compactOperators := by
  unfold canonicalToComplex
  exact canonicalTransport_compact E (EquivariantHilbertModule.hilbert (complexEquivariant E)) rfl
    (complexifyAdjointableHom E.hilbert)
    (complexifyAdjointableHom_mem_compact E.hilbert) x hx

theorem canonicalToComplex_pos (x : D) (hx : IsPos x) :
    0 ≤ canonicalToComplex E x := by
  unfold canonicalToComplex
  exact canonicalTransport_pos E (EquivariantHilbertModule.hilbert (complexEquivariant E)) rfl
    (complexifyAdjointableHom E.hilbert)
    (complexifyAdjointableHom_pos E.hilbert) x hx

omit [γ.PreservesStar] in
theorem canonicalReal_continuous : Continuous (reComplexAdjointable E.hilbert : DC → D) :=
  reComplexAdjointable_continuous E.hilbert

theorem canonicalReal_compact (x : DC)
    (hx : x.val ∈ (EquivariantHilbertModule.hilbert (complexEquivariant E)).compactOperators) :
    (reComplexAdjointable E.hilbert x : D).val ∈ E.hilbert.compactOperators :=
  reComplexAdjointable_mem_compact E.hilbert x hx

theorem canonicalReal_add (x y : DC) :
    (reComplexAdjointable E.hilbert (x+y) : D)=reComplexAdjointable E.hilbert x+reComplexAdjointable E.hilbert y :=
  reComplexAdjointable_add E.hilbert x y

theorem canonicalReal_sub (x y : DC) :
    (reComplexAdjointable E.hilbert (x-y) : D)=reComplexAdjointable E.hilbert x-reComplexAdjointable E.hilbert y :=
  reComplexAdjointable_sub E.hilbert x y

theorem canonicalReal_mul_right (x : DC) (y : D) :
    (reComplexAdjointable E.hilbert (x*canonicalToComplex E y) : D)=reComplexAdjointable E.hilbert x*y := by
  unfold canonicalToComplex
  exact reComplexAdjointable_mul_right E.hilbert x y

theorem canonicalReal_mul_left (x : D) (y : DC) :
    (reComplexAdjointable E.hilbert (canonicalToComplex E x*y) : D)=x*reComplexAdjointable E.hilbert y := by
  unfold canonicalToComplex
  exact reComplexAdjointable_mul_left E.hilbert x y

theorem canonicalReal_pos (x : DC) (hx : 0 ≤ x) : IsPos (reComplexAdjointable E.hilbert x : D) :=
  canonicalTransport_re_pos E (EquivariantHilbertModule.hilbert (complexEquivariant E)) rfl
    (reComplexAdjointable E.hilbert) (reComplexAdjointable E.hilbert) HEq.rfl (reComplexAdjointable_pos E.hilbert) x hx

def canonicalComplexificationData : ComplexificationData E (complexEquivariant E) where
  toComplex := canonicalToComplex E
  toReal := reComplexAdjointable E.hilbert
  continuous_complex := canonicalToComplex_continuous E
  continuous_real := canonicalReal_continuous E
  complex_translate := complexifyAdjointableHom_translate E
  real_translate := reComplexAdjointable_translate E
  complex_compact := canonicalToComplex_compact E
  real_compact := canonicalReal_compact E
  real_complex := reComplexAdjointable_complexify E.hilbert
  real_one := reComplexAdjointable_one E.hilbert
  real_add := canonicalReal_add E
  real_sub := canonicalReal_sub E
  real_mul_right := canonicalReal_mul_right E
  real_mul_left := canonicalReal_mul_left E
  real_pos := canonicalReal_pos E
  complex_pos := canonicalToComplex_pos E
  real_sqrt x hx h₁ := by
    obtain ⟨y,hy,hy₂,-⟩ := exists_positiveRealSqrt E.hilbert x hx h₁
    exact ⟨y,hy,hy₂⟩

end Bost.KK.Existence
