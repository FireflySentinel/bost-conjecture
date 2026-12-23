module

public import Bost.LocallyCompact.HaarSuspensionCorrection
public import Bost.Analytic.DenseUnitizedProjection
public import Bost.Analytic.RelativeProjectionKComparison

@[expose] public section

noncomputable section
open scoped unitInterval Matrix.Norms.Operator Classical Topology.Homotopy
open scoped Bost.LocallyCompact.HaarCrossedProduct
open Filter MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.Spec Bost.TopK

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]


local notation "Fiber" => HaarCrossedProduct α μ
local notation "HaarSusp" => HaarCrossedProduct (suspensionAction α) μ
local notation "SuspHaar" => suspensionSectionType (𝕜 := 𝕜) (A := Fiber)
local notation "V" => BanachUnitization 𝕜 HaarSusp
local notation "W" => BanachUnitization 𝕜 SuspHaar
local notation "d" => haarSuspensionComparison α μ
local notation "hD" => continuous_haarSuspensionComparison α μ
local notation "M" => matrixAlgebraMap (unitizedComparison (d))
local notation "Q" => matrixAlgebraMap (ContinuousAlgHom.toAlgHom (scalarQuotient 𝕜 («I» := HaarSusp)))
local notation "R" => matrixAlgebraMap (ContinuousAlgHom.toAlgHom (scalarQuotient 𝕜 («I» := SuspHaar)))

private theorem suspension_idempotent_correction_estimate {D : Type*} [NormedRing D] {a p : D}
    {C δ η : ℝ} (hp : p * p = p) (hP : ‖p‖ ≤ C) (hη₁ : η ≤ 1)
    (hδ : 0 < δ) (hDL : δ * (2 * C + 3)^2 = η / 32) (hApprox : ‖a - p‖ < δ) :
    4 * ‖a - a * a‖ < 1 ∧ ‖Bost.idemFix a - p‖ < η := by
  let L := 2 * C + 3
  have hL : 3 ≤ L := by dsimp [L]; linarith [norm_nonneg p]
  have hδL : δ * L ≤ η / 32 := by
    rw [← hDL]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) two_ne_zero) hδ.le
  have hδη : δ ≤ η / 32 :=
    (le_mul_of_one_le_right hδ.le (by linarith : 1 ≤ L)).trans hδL
  have hDefect : ‖a - a * a‖ ≤ δ * L :=
    (Bost.norm_defect_le_of_idempotent hp).trans
      (mul_le_mul hApprox.le (by dsimp [L]; linarith) (by positivity) hδ.le)
  have hA : ‖a‖ ≤ C + 1 := by
    calc
      _ = ‖(a - p) + p‖ := congrArg (fun x : D => ‖x‖) (sub_add_cancel a p).symm
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hFix : ‖Bost.idemFix a - a‖ ≤ η / 16 := by
    refine (Bost.norm_idemFix_sub_le' (by linarith)).trans ?_
    calc
      _ ≤ L * (2 * (δ * L)) := mul_le_mul (by dsimp [L]; linarith)
        (mul_le_mul_of_nonneg_left hDefect (by norm_num)) (by positivity) (by linarith)
      _ = _ := by dsimp [L]; linear_combination 2 * hDL
  exact ⟨by linarith, (norm_sub_le_norm_sub_add_norm_sub _ a p).trans_lt (by linarith)⟩

private theorem eqOn_of_idempotent_fix {Z D : Type*} [Mul D] {a b q : Z → D} {K : Set Z}
    (ha : ∀ z ∈ K, a z = b z) (hb : ∀ z ∈ K, b z * b z = b z)
    (hq : ∀ z, a z * a z = a z → q z = a z) : ∀ z ∈ K, q z = b z := by
  intro z hz
  have h := ha z hz
  exact (hq z (h.symm ▸ hb z hz)).trans h

private theorem liftIdempotentFamilyOfApproximation {Source Target Scalar Z : Type*}
    [NormedRing Source] [NormedRing Target] [Ring Scalar] [TopologicalSpace Z] [CompactSpace Z]
    (m : Source → Target) (sourceScalar : Source →+* Scalar) (targetScalar : Target →+* Scalar)
    (p : Z → Target) (hp : Continuous p) (hPi : ∀ z, p z * p z = p z)
    (b : Z → Source) {K : Set Z} (hbI : ∀ z ∈ K, b z * b z = b z)
    (approximate : ∀ δ : ℝ, 0 < δ → ∃ a : Z → Source, Continuous a ∧
      (∀ z, sourceScalar (a z) = targetScalar (p z)) ∧ (∀ z ∈ K, a z = b z) ∧
      ∀ z, ‖m (a z) - p z‖ < δ)
    (correct : ∀ a : Z → Source, Continuous a →
      (∀ z, sourceScalar (a z) * sourceScalar (a z) = sourceScalar (a z)) →
      (∀ z, 4 * ‖m (a z) - m (a z) * m (a z)‖ < 1) →
      ∃ q : Z → Source, Continuous q ∧ (∀ z, q z * q z = q z) ∧
        (∀ z, sourceScalar (q z) = sourceScalar (a z)) ∧
        (∀ z, m (q z) = Bost.idemFix (m (a z))) ∧ ∀ z, a z * a z = a z → q z = a z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Z → Source, Continuous q ∧ (∀ z, q z * q z = q z) ∧
      (∀ z ∈ K, q z = b z) ∧ ∀ z, ‖m (q z) - p z‖ < ε := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hp.norm).bddAbove
  let C := max C₀ 0
  let L := 2 * C + 3
  let η := min ε 1
  let δ := η / (32 * L^2)
  have hC : 0 ≤ C := le_max_right _ _
  have hL : 3 ≤ L := by dsimp [L]; linarith
  have hη : 0 < η := lt_min hε zero_lt_one
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hDL : δ * L^2 = η / 32 := by dsimp only [δ]; field_simp
  obtain ⟨a, ha, hScalar, haK, hApprox⟩ := approximate δ hδ
  have hEstimate (z : Z) :=
    suspension_idempotent_correction_estimate (hPi z) ((hC₀ ⟨z, rfl⟩).trans (le_max_left _ _))
      (min_le_right _ _) hδ hDL (hApprox z)
  have hQ (z : Z) : sourceScalar (a z) * sourceScalar (a z) = sourceScalar (a z) := by
    rw [hScalar, ← map_mul, hPi]
  obtain ⟨q, hq, hqI, _, hqEval, hqFix⟩ := correct a ha hQ (fun z => (hEstimate z).1)
  refine ⟨q, hq, hqI, eqOn_of_idempotent_fix haK hbI hqFix, fun z => ?_⟩
  rw [hqEval]
  exact (hEstimate z).2.trans_le (min_le_left _ _)

theorem exists_suspensionIdempotentLiftAlong
    {ι Z : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → Matrix ι ι W) (hp : Continuous p) (hPi : ∀ z, p z*p z=p z)
    (b : Z → Matrix ι ι V) (hb : Continuous b)
    {E : Set Z} (hE : IsClosed E) (hbE : ∀ z ∈ E, (M) (b z)=p z)
    (hbI : ∀ z ∈ E, b z*b z=b z) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Z → Matrix ι ι V, Continuous q ∧ (∀ z, q z*q z=q z) ∧
      (∀ z ∈ E, q z=b z) ∧ (∀ z, ‖(M) (q z)-p z‖ < ε) := by
  by_cases hι : IsEmpty ι
  · let := hι
    exact ⟨b,hb,fun z => Subsingleton.elim _ _,fun _ _ => rfl,fun z => by
      rw [show (M) (b z)=p z from Subsingleton.elim _ _,sub_self,norm_zero]
      exact hε⟩
  let : Nonempty ι := not_isEmpty_iff.mp hι
  let m : Matrix ι ι V →ₐ[𝕜] Matrix ι ι W := (M)
  let sourceScalar : Matrix ι ι V →+* Matrix ι ι 𝕜 := (Q).toRingHom
  let targetScalar : Matrix ι ι W →+* Matrix ι ι 𝕜 := (R).toRingHom
  exact liftIdempotentFamilyOfApproximation m sourceScalar targetScalar p hp hPi b hbI
    (fun _ hδ => exists_unitizedMatrixApproximation (d) (hD) (denseRange_haarSuspensionComparison α μ)
      p hp b hb hE hbE hδ)
    (fun a ha hQ hDefect => exists_haarSuspensionMatrixCorrection α μ a ha hQ hDefect) hε

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

local notation "f" => unitizedComparisonContinuous (d) (hD)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem haarSuspension_hasRelativeProjectionLifts : HasRelativeProjectionLifts (f) := by
  intro ι Z _ _ _ _ _ p hp hPi E hE hpE ε hε
  let b : Z → Matrix (ι ⊕ ι) (ι ⊕ ι) V := fun _ => (reference V ι).val
  obtain ⟨q,hq,hqI,hqE,hClose⟩ := exists_suspensionIdempotentLiftAlong α μ p hp hPi b continuous_const
    hE (fun z hz => (congrArg Subtype.val (onProj_ref (f))).trans (hpE z hz).symm)
    (fun _ _ => (reference V ι).property) hε
  exact ⟨q,hq,hqI,hqE,hClose⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
private theorem interval_lerp_zero {D : Type*} [AddCommGroup D] [Module 𝕜 D] (x y : D) :
    x + (algebraMap ℝ 𝕜 ((0 : I) : ℝ)) • (y - x) = x := by
  rw [Set.Icc.coe_zero, map_zero, zero_smul, add_zero]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
private theorem interval_lerp_one {D : Type*} [AddCommGroup D] [Module 𝕜 D] (x y : D) :
    x + (algebraMap ℝ 𝕜 ((1 : I) : ℝ)) • (y - x) = y := by
  rw [Set.Icc.coe_one, map_one, one_smul, add_sub_cancel]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
private theorem cubeHomotopyLiftOfRelativeMatrixLifting {Source Target : Type*}
    [NormedRing Source] [NormedRing Target] [NormedAlgebra 𝕜 Source] [NormedAlgebra 𝕜 Target]
    (g : Source →A[𝕜] Target) {ι N : Type} [Fintype ι] [DecidableEq ι] [Finite N]
    (lift : ∀ (P : I × (N → I) → Matrix (ι ⊕ ι) (ι ⊕ ι) Target), Continuous P →
      (∀ z, P z * P z = P z) → ∀ (b : I × (N → I) → Matrix (ι ⊕ ι) (ι ⊕ ι) Source), Continuous b →
      ∀ {E : Set (I × (N → I))}, IsClosed E → (∀ z ∈ E, matrixAlgebraMap g.toAlgHom (b z) = P z) →
      (∀ z ∈ E, b z * b z = b z) → ∀ {ε : ℝ}, 0 < ε →
      ∃ r : I × (N → I) → Matrix (ι ⊕ ι) (ι ⊕ ι) Source, Continuous r ∧
        (∀ z, r z * r z = r z) ∧ (∀ z ∈ E, r z = b z) ∧
        ∀ z, ‖matrixAlgebraMap g.toAlgHom (r z) - P z‖ < ε)
    (p q : Cubes Source ι N) (h : GenLoop.Homotopic (onCubes g p) (onCubes g q)) :
    GenLoop.Homotopic p q := by
  obtain ⟨H⟩ := h
  let P (z : I × (N → I)) : Matrix (ι ⊕ ι) (ι ⊕ ι) Target := (H z).val
  have hP : Continuous P := H.continuous.subtype_val
  let E : Set (I × (N → I)) := Prod.fst ⁻¹' ({0} ∪ {1}) ∪ Prod.snd ⁻¹' Cube.boundary N
  have hBoundary : IsClosed (Cube.boundary N) := by
    have hB : Cube.boundary N = ⋃ i : N, (fun u : N → I => u i) ⁻¹' ({0,1} : Set I) := by
      ext u
      simp [Cube.boundary]
    rw [hB]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)
  have hE : IsClosed E := ((isClosed_singleton.union isClosed_singleton).preimage continuous_fst).union
    (hBoundary.preimage continuous_snd)
  let b (z : I × (N → I)) : Matrix (ι ⊕ ι) (ι ⊕ ι) Source :=
    (p z.2).val+(algebraMap ℝ 𝕜 (z.1 : ℝ)) • ((q z.2).val-(p z.2).val)
  have hpc : Continuous fun z : I × (N → I) => (p z.2).val :=
    p.val.continuous.subtype_val.comp continuous_snd
  have hqc : Continuous fun z : I × (N → I) => (q z.2).val :=
    q.val.continuous.subtype_val.comp continuous_snd
  have hsc : Continuous fun z : I × (N → I) => algebraMap ℝ 𝕜 (z.1 : ℝ) :=
    (continuous_algebraMap ℝ 𝕜).comp (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous b := hpc.add (hsc.smul (hqc.sub hpc))
  have hb₀ (z : N → I) : b (0,z)=(p z).val := interval_lerp_zero (𝕜 := 𝕜) (p z).val (q z).val
  have hb₁ (z : N → I) : b (1,z)=(q z).val := interval_lerp_one (𝕜 := 𝕜) (p z).val (q z).val
  have hbE (t : I) (z : N → I) (hz : z ∈ Cube.boundary N) : b (t,z)=(p z).val := by
    have he : (q z).val=(p z).val := congrArg Subtype.val ((q.property z hz).trans (p.property z hz).symm)
    change (p z).val+(algebraMap ℝ 𝕜 (t : ℝ)) • ((q z).val-(p z).val)=(p z).val
    rw [he, sub_self, smul_zero, add_zero]
  have hExact (z : I × (N → I)) (hz : z ∈ E) : matrixAlgebraMap g.toAlgHom (b z)=P z ∧ b z*b z=b z := by
    rcases z with ⟨t,z⟩
    rcases hz with (ht | ht) | hz
    · change t=0 at ht
      subst t
      rw [hb₀]
      exact ⟨(congrArg Subtype.val (H.apply_zero z)).symm,(p z).property⟩
    · change t=1 at ht
      subst t
      rw [hb₁]
      exact ⟨(congrArg Subtype.val (H.apply_one z)).symm,(q z).property⟩
    · rw [hbE t z hz]
      exact ⟨(congrArg Subtype.val (H.prop' t z hz)).symm,(p z).property⟩
  obtain ⟨r,hr,hrI,hrE,_⟩ := lift P hP (fun z => (H z).property)
    b hb hE (fun z hz => (hExact z hz).1) (fun z hz => (hExact z hz).2) zero_lt_one
  refine post_hom (fun z => ⟨r z,hrI z⟩) (hr.subtype_mk _)
    (fun z => Subtype.ext ((hrE (0,z) (Or.inl (Or.inl rfl))).trans (hb₀ z)))
    (fun z => Subtype.ext ((hrE (1,z) (Or.inl (Or.inr rfl))).trans (hb₁ z))) ?_
  intro t z hz
  exact Subtype.ext ((hrE (t,z) (Or.inr hz)).trans
    ((hbE t z hz).trans (congrArg Subtype.val (p.property z hz))))

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem haarSuspension_liftsCubeHomotopies
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Finite N] (p q : Cubes V ι N)
    (h : GenLoop.Homotopic (onCubes (f) p) (onCubes (f) q)) : GenLoop.Homotopic p q := by
  exact cubeHomotopyLiftOfRelativeMatrixLifting (f)
    (by
      intro P hP hPi b hb E hE hbE hbI ε hε
      exact exists_suspensionIdempotentLiftAlong α μ P hP hPi b hb hE hbE hbI hε) p q h

omit [NeZero (BottData.c 𝕜)] in
private theorem nonUnitalKComparisonMap_bijective_of_topK
    {X Y : Type*} [NonUnitalNormedRing X] [NonUnitalNormedRing Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]
    [IsScalarTower 𝕜 Y Y] [SMulCommClass 𝕜 Y Y] (g : X →ₙₐ[𝕜] Y) (hg : Continuous g) (j : ℤ)
    (h : Function.Bijective (TopK.map (unitizedComparisonContinuous g hg) j)) :
    Function.Bijective (nonUnitalKComparisonMap g hg j) :=
  kernelMap_bijective _ _ _ _ (nonUnitalKComparison_square g hg j) h Function.injective_id

omit [NeZero (BottData.c 𝕜)] in
theorem haarSuspensionK_bijective (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (d) (hD) j) :=
  nonUnitalKComparisonMap_bijective_of_topK (d) (hD) j
    (topK_bijective_of_relativeCubeHomotopyLifts (f) (haarSuspension_hasRelativeProjectionLifts α μ)
      (haarSuspension_liftsCubeHomotopies α μ) j)

def haarSuspensionKEquiv (j : ℤ) :=
  AddEquiv.ofBijective (nonUnitalKComparisonMap (d) (hD) j) (haarSuspensionK_bijective α μ j)

end Bost.LocallyCompact.HaarCrossedProduct
