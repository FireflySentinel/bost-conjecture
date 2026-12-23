module

public import Bost.Analytic.DenseSandwichMatrices
public import Bost.Analytic.NearbyProjectionHomotopy
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section
open Set Bost.Spec Bost.TopK Bost.Telescope
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator

namespace Bost.Analytic


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {E Q : Type*} [NormedRing E] [NormedRing Q] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 Q]
    [CompleteSpace E] [CompleteSpace Q] (f : E →A[𝕜] Q)

def HasRelativeProjectionLifts : Prop :=
  ∀ {ι Z : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → Matrix (ι ⊕ ι) (ι ⊕ ι) Q), Continuous p → (∀ z, p z * p z = p z) →
    ∀ {S : Set Z}, IsClosed S → (∀ z ∈ S, p z = (reference Q ι).val) → ∀ ε : ℝ, 0 < ε →
    ∃ q : Z → Matrix (ι ⊕ ι) (ι ⊕ ι) E, Continuous q ∧ (∀ z, q z * q z = q z) ∧
      (∀ z ∈ S, q z = (reference E ι).val) ∧
      (∀ z, ‖matrixAlgebraMap f.toAlgHom (q z) - p z‖ < ε)

private theorem isClosed_cubeBoundary' {N : Type} [Finite N] : IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i : N, (fun u : N → I => u i) ⁻¹' ({0, 1} : Set I) := by
    ext u
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

section Cubes

variable {ι N : Type} [Fintype ι] [DecidableEq ι] [Finite N]

local notation "U" => Matrix (ι ⊕ ι) (ι ⊕ ι) E
local notation "V" => Matrix (ι ⊕ ι) (ι ⊕ ι) Q
local notation "M" => matrixAlgebraMap (ι := ι ⊕ ι) f.toAlgHom

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [CompleteSpace E] in
theorem exists_relativeCubesLift (hL : HasRelativeProjectionLifts f) (p : Cubes Q ι N) :
    ∃ q : Cubes E ι N, GenLoop.Homotopic p (onCubes f q) := by
  let P (z : N → I) : V := (p z).val
  have hP : Continuous P := p.val.continuous.subtype_val
  have hPbase (z : N → I) (hz : z ∈ Cube.boundary N) : P z = (reference Q ι).val :=
    congrArg Subtype.val (p.property z hz)
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hP.norm).bddAbove
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hPC (z : N → I) : ‖P z‖ ≤ C := (hC₀ ⟨z, rfl⟩).trans (le_max_left _ _)
  let ε := (16 * (2 * C + 2))⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨q, hq, hqi, hqb, hclose⟩ := hL P hP (fun z => (p z).property) isClosed_cubeBoundary' hPbase ε hε
  let q' : Cubes E ι N := ⟨⟨fun z => ⟨q z, hqi z⟩, hq.subtype_mk _⟩,
    fun z hz => Subtype.ext (hqb z hz)⟩
  have hlow (z : N → I) : 4 * (‖M (q z) - P z‖ * (1 + 2 * ‖P z‖ + ‖M (q z) - P z‖)) < 1 := calc
    _ ≤ 4 * (ε * (2 * C + 2)) := by
      have hbd : 1 + 2 * ‖P z‖ + ‖M (q z) - P z‖ ≤ 2 * C + 2 := by linarith [hPC z, hclose z]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hclose z).le hbd (by positivity) hε.le) (by norm_num)
    _ = 1 / 4 := by dsimp [ε]; field_simp ; ring
    _ < 1 := by norm_num
  have hMq : Continuous fun z => M (q z) := (continuous_matrixAlgebraMap _ f.continuous).comp hq
  have hMqi (z : N → I) : M (q z) * M (q z) = M (q z) := by rw [← map_mul, hqi]
  let : CompleteSpace V := inferInstanceAs (CompleteSpace ((ι ⊕ ι) → (ι ⊕ ι) → Q))
  obtain ⟨H, hH, hHi, hH₀, hH₁, hHS⟩ := exists_nearbyIdempotentHomotopy (𝕜 := 𝕜) (A := V)
    hP hMq (fun z => (p z).property) hMqi hlow
  refine ⟨q', post_hom (fun z => ⟨H z, hHi z⟩) (hH.subtype_mk _)
    (fun z => Subtype.ext (hH₀ z)) (fun z => Subtype.ext (hH₁ z)) (fun t z hz => Subtype.ext ?_)⟩
  have he : M (q z) = (reference Q ι).val := (congrArg M (hqb z hz)).trans
    (congrArg Subtype.val (onProj_ref f))
  exact (hHS z t ((hPbase z hz).trans he.symm)).trans (hPbase z hz)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem relativeCubes_hom_of_map (hL : HasRelativeProjectionLifts f)
    (hU : ∀ x : U, IsUnit (M x) → IsUnit x)
    (p q : Cubes E ι N) (h : GenLoop.Homotopic (onCubes f p) (onCubes f q)) :
    GenLoop.Homotopic p q := by
  obtain ⟨H⟩ := h
  let P (z : I × (N → I)) : V := (H z).val
  have hP : Continuous P := H.continuous.subtype_val
  have hP₀ (z : N → I) : P (0, z) = M (p z).val := congrArg Subtype.val (H.apply_zero z)
  have hP₁ (z : N → I) : P (1, z) = M (q z).val := congrArg Subtype.val (H.apply_one z)
  let S : Set (I × (N → I)) := Prod.snd ⁻¹' Cube.boundary N
  have hS : IsClosed S := isClosed_cubeBoundary'.preimage continuous_snd
  have hPS (z : I × (N → I)) (hz : z ∈ S) : P z = (reference Q ι).val :=
    congrArg Subtype.val ((H.prop' z.1 z.2 hz).trans ((onCubes f p).property z.2 hz))
  have hpq (z : N → I) (hz : z ∈ Cube.boundary N) : (p z).val = (q z).val :=
    congrArg Subtype.val ((p.property z hz).trans (q.property z hz).symm)
  have hlift (ε : ℝ) (hε : 0 < ε) : ∃ qL : I × (N → I) → U, Continuous qL ∧ (∀ z, qL z * qL z = qL z) ∧
      (∀ z ∈ Cube.boundary N, ∀ t, qL (t, z) = (p z).val) ∧ (∀ z, ‖M (qL z) - P z‖ < ε) := by
    obtain ⟨qL, hqL, hqLi, hqLS, hclose⟩ := hL P hP (fun z => (H z).property) hS hPS ε hε
    exact ⟨qL, hqL, hqLi, fun z hz t => (hqLS (t, z) hz).trans (congrArg Subtype.val (p.property z hz).symm), hclose⟩
  let : CompleteSpace U := inferInstanceAs (CompleteSpace ((ι ⊕ ι) → (ι ⊕ ι) → E))
  let : CompleteSpace V := inferInstanceAs (CompleteSpace ((ι ⊕ ι) → (ι ⊕ ι) → Q))
  obtain ⟨qL, K₀, K₁, hqL, hK₀, hK₁, hqLi, hK₀i, hK₁i, hK₀₀, hK₀₁, hK₁₀, hK₁₁, hKS⟩ :=
    exists_idempotentHomotopies_of_approximation (𝕜 := 𝕜) (M).toRingHom (map_smul M) hU
      p.val.continuous.subtype_val q.val.continuous.subtype_val
      (fun z => (p z).property) (fun z => (q z).property) hP hP₀ hP₁ hpq hlift
  let qAt (t : I) : Cubes E ι N := ⟨⟨fun z => ⟨qL (t, z), hqLi (t, z)⟩,
    (hqL.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun z hz => Subtype.ext ((hKS z hz t).1.trans (congrArg Subtype.val (p.property z hz)))⟩
  have hLpath : GenLoop.Homotopic (qAt 0) (qAt 1) :=
    post_hom (fun z => ⟨qL z, hqLi z⟩) (hqL.subtype_mk _) (fun _ => rfl) (fun _ => rfl)
      (fun t z hz => Subtype.ext ((hKS z hz t).1.trans (congrArg Subtype.val (p.property z hz))))
  have hpL : GenLoop.Homotopic p (qAt 0) :=
    post_hom (fun z => ⟨K₀ z, hK₀i z⟩) (hK₀.subtype_mk _)
      (fun z => Subtype.ext (hK₀₀ z)) (fun z => Subtype.ext (hK₀₁ z))
      (fun t z hz => Subtype.ext ((hKS z hz t).2.1.trans (congrArg Subtype.val (p.property z hz))))
  have hqL : GenLoop.Homotopic q (qAt 1) :=
    post_hom (fun z => ⟨K₁ z, hK₁i z⟩) (hK₁.subtype_mk _)
      (fun z => Subtype.ext (hK₁₀ z)) (fun z => Subtype.ext (hK₁₁ z))
      (fun t z hz => Subtype.ext ((hKS z hz t).2.2.trans (congrArg Subtype.val (q.property z hz))))
  exact hpL.trans (hLpath.trans hqL.symm)

end Cubes

omit [NeZero (BottData.c 𝕜)] [CompleteSpace E] in
theorem topK_bijective_of_relativeCubeHomotopyLifts (hL : HasRelativeProjectionLifts f)
    (hH : ∀ {ι N : Type} [Fintype ι] [DecidableEq ι] [Finite N] (p q : Cubes E ι N),
      GenLoop.Homotopic (onCubes f p) (onCubes f q) → GenLoop.Homotopic p q)
    (j : ℤ) : Function.Bijective (TopK.map f j) := by
  constructor
  · apply (injective_iff_map_eq_zero (TopK.map f j)).mpr
    intro x hx
    obtain ⟨a, p, rfl⟩ := exists_family x
    rw [map_classOf] at hx
    obtain ⟨b, h, hn⟩ := laterFamily_null (onFamily f p) hx
    rw [← onFamily_laterFamily] at hn
    have hzero : onFamily f (GenLoop.const : Family 𝕜 E j b) = (GenLoop.const : Family 𝕜 Q j b) :=
      GenLoop.ext _ _ fun _ => onProj_ref f
    rw [← hzero] at hn
    have hh := hH (laterFamily h p) GenLoop.const hn
    exact (classOf_laterFamily h p).symm.trans ((classOf_hom hh).trans classOf_const)
  · intro x
    obtain ⟨a, p, rfl⟩ := exists_family x
    obtain ⟨q, h⟩ := exists_relativeCubesLift f hL p
    exact ⟨classOf q, (map_classOf f q).trans (classOf_hom h).symm⟩

omit [NeZero (BottData.c 𝕜)] in
theorem topK_bijective_of_relativeProjectionLifts (hL : HasRelativeProjectionLifts f)
    (hU : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : Matrix ι ι E),
      IsUnit (matrixAlgebraMap f.toAlgHom x) → IsUnit x)
    (j : ℤ) : Function.Bijective (TopK.map f j) :=
  topK_bijective_of_relativeCubeHomotopyLifts f hL
    (fun p q h => relativeCubes_hom_of_map f hL hU p q h) j

end Bost.Analytic
