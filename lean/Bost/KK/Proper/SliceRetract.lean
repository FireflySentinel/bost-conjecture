module

public import Bost.KK.Proper.Selection

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open Filter Orbit

namespace Slice

variable [ProperSMul G Y] (s : Slice G Y)
    {𝕜 : Type} [RCLike 𝕜] {R : SubMulAction G Y} (h : (R : Set Y) ⊆ s.saturation)

local notation "D" => (supported 𝕜 R)
local notation "E" => C₀(s.T, D)

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem separate_at (a : D) (i : s.T) (y : Y) :
    (s.separate h a i).val y = if y ∈ s.piece i then a.val y else 0 :=
  s.pieceValue_apply h a i y

include h in
omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ProperSMul G Y] in
theorem supported_ext {a b : D} (h' : ∀ (i : s.T) (y : Y), y ∈ s.piece i → a.val y = b.val y) :
    a = b := by
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro y
  by_cases hy : y ∈ s.saturation
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact h' i y hi
  · rw [s.outside h _ y hy,s.outside h _ y hy]

local instance supportedContinuousStar : ContinuousStar D :=
  inferInstanceAs (ContinuousStar (ideal 𝕜 R).alg.carrier)

def separateHom (h : (R : Set Y) ⊆ s.saturation) : D →⋆ₙₐ[𝕜] E where
  toFun := s.separate h
  map_zero' := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (s.separate h (0) i).val y = 0
    simp only [separate_at]
    split <;> rfl
  map_add' a b := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (s.separate h (a + b) i).val y = (s.separate h a i).val y + (s.separate h b i).val y
    simp only [separate_at]
    split
    · rfl
    · simp
  map_mul' a b := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (s.separate h (a * b) i).val y = (s.separate h a i).val y * (s.separate h b i).val y
    simp only [separate_at]
    split
    · rfl
    · simp
  map_smul' r a := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (s.separate h (r • a) i).val y = r • (s.separate h a i).val y
    simp only [separate_at]
    split
    · rfl
    · simp
  map_star' a := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (s.separate h (star a) i).val y = star ((s.separate h a i).val y)
    simp only [separate_at]
    split
    · rfl
    · simp

def selectHom (h : (R : Set Y) ⊆ s.saturation) : E →⋆ₙₐ[𝕜] D where
  toFun := s.select h
  map_zero' := by
    apply s.supported_ext h
    intro i y hi
    change (s.select h (0)).val y = 0
    simp only [s.select_at h _ y i hi]
    rfl
  map_add' a b := by
    apply s.supported_ext h
    intro i y hi
    change (s.select h (a + b)).val y = (s.select h a).val y + (s.select h b).val y
    simp only [s.select_at h _ y i hi]
    rfl
  map_mul' a b := by
    apply s.supported_ext h
    intro i y hi
    change (s.select h (a * b)).val y = (s.select h a).val y * (s.select h b).val y
    simp only [s.select_at h _ y i hi]
    rfl
  map_smul' r a := by
    apply s.supported_ext h
    intro i y hi
    change (s.select h (r • a)).val y = r • (s.select h a).val y
    simp only [s.select_at h _ y i hi]
    rfl
  map_star' a := by
    apply s.supported_ext h
    intro i y hi
    change (s.select h (star a)).val y = star ((s.select h a).val y)
    simp only [s.select_at h _ y i hi]
    rfl

def separateEquiv (h : (R : Set Y) ⊆ s.saturation) :
    EquivHom (ideal 𝕜 R) (obj s.T (ideal 𝕜 R)) where
  toHom := s.separateHom h
  equivariant g a := by
    let a' : D := a
    let b : D := (ideal 𝕜 R).alg.action g a
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (s.separate h b i).val y = (s.separate h a' (g⁻¹ • i)).val (g⁻¹ • y)
    rw [separate_at,separate_at]
    have hh : g⁻¹ • y ∈ s.piece (g⁻¹ • i) ↔ y ∈ s.piece i := by
      constructor
      · intro hy
        simpa only [smul_inv_smul] using s.smul_piece g _ hy
      · exact s.smul_piece g⁻¹ _
    rw [hh]
    rfl

def selectEquiv (h : (R : Set Y) ⊆ s.saturation) :
    EquivHom (obj s.T (ideal 𝕜 R)) (ideal 𝕜 R) where
  toHom := s.selectHom h
  equivariant g a := by
    let a' : E := a
    let b : E := (obj s.T (ideal 𝕜 R)).alg.action g a
    apply s.supported_ext h
    intro i y hy
    change (s.select h b).val y = (s.select h a').val (g⁻¹ • y)
    rw [s.select_at h _ y i hy,s.select_at h _ _ _ (s.smul_piece g⁻¹ i hy)]
    rfl

theorem separate_select [T2Space G] :
    ofHom (s.separateEquiv (𝕜 := 𝕜) h) ≫ ofHom (s.selectEquiv h) = 𝟙 (ideal 𝕜 R) := by
  rw [← ofHom_comp, ← ofHom_id]
  apply congrArg ofHom
  exact EquivHom.ext fun a => s.select_separate h a

end Slice

end Bost.KK.Proper
