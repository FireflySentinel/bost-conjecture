module

public import Bost.LocallyCompact.HaarWeightLimit
public import Bost.Analytic.VanishingWeightApproximation
public import Bost.Analytic.NonUnitalComparison
public import Bost.TopK.Sized

@[expose] public section

noncomputable section
open Set Filter Topology WithLp MeasureTheory MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator Topology.Homotopy NNReal
open Bost.Analytic Bost.TopK Bost.Spec Bost.Telescope

namespace Bost.LocallyCompact

private def matrixContinuousHom {𝕜 R S : Type*} [RCLike 𝕜] [NormedRing R] [NormedRing S]
    [NormedAlgebra 𝕜 R] [NormedAlgebra 𝕜 S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →A[𝕜] S) : Matrix ι ι R →A[𝕜] Matrix ι ι S :=
  ⟨f.toAlgHom.mapMatrix, continuous_matrix (fun i j => f.continuous.comp (continuous_id.matrix_elem i j))⟩

private theorem matrixContinuousHom_apply {𝕜 R S : Type*} [RCLike 𝕜] [NormedRing R] [NormedRing S]
    [NormedAlgebra 𝕜 R] [NormedAlgebra 𝕜 S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →A[𝕜] S) (x : Matrix ι ι R) (i j : ι) : matrixContinuousHom f x i j = f (x i j) := rfl

private theorem matrixContinuousHom_norm_le {𝕜 R S : Type*} [RCLike 𝕜] [NormedRing R] [NormedRing S]
    [NormedAlgebra 𝕜 R] [NormedAlgebra 𝕜 S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →A[𝕜] S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (x : Matrix ι ι R) : ‖matrixContinuousHom f x‖ ≤ ‖x‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => by
    exact_mod_cast (hf (x i j))

private theorem exists_nonUnitalK_of_family_lift {𝕜 : Type} {B : Type*}
    [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (E : ℕ → Type*) [∀ n, NonUnitalNormedRing (E n)] [∀ n, NormedSpace 𝕜 (E n)]
    [∀ n, IsScalarTower 𝕜 (E n) (E n)] [∀ n, SMulCommClass 𝕜 (E n) (E n)]
    (F : ∀ n, E n →ₙₐ[𝕜] B) (hF : ∀ n, Continuous (F n)) (j : ℤ)
    (hlift : ∀ {a}, ∀ p : Family 𝕜 (BanachUnitization 𝕜 B) j a,
      ∃ (n : ℕ) (q : Family 𝕜 (BanachUnitization 𝕜 (E n)) j a),
        GenLoop.Homotopic p (onFamily (unitizedComparisonContinuous (F n) (hF n)) q))
    (x : NonUnitalK 𝕜 (I := B) j) :
    ∃ (n : ℕ) (y : NonUnitalK 𝕜 (I := E n) j), nonUnitalKComparisonMap (F n) (hF n) j y = x := by
  obtain ⟨a, p, hp⟩ := exists_family x.val
  obtain ⟨n, q, hq⟩ := hlift p
  let f := unitizedComparisonContinuous (F n) (hF n)
  have hmap : TopK.map f j (classOf q) = x.val := by
    rw [map_classOf, hp]
    exact (classOf_hom hq).symm
  have hscalar := DFunLike.congr_fun (nonUnitalKComparison_square (F n) (hF n) j) (classOf q)
  change TopK.map (scalarQuotient 𝕜 (I := B)) j (TopK.map f j (classOf q)) = _ at hscalar
  rw [hmap, AddMonoidHom.mem_ker.mp x.property] at hscalar
  exact ⟨n, ⟨classOf q, AddMonoidHom.mem_ker.mpr hscalar.symm⟩, Subtype.ext hmap⟩

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]

open WeightedHaarCrossedProduct

local notation "U₀" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "U₁(" L ")" => BanachUnitization 𝕜 (WeightedHaarCrossedProduct α μ L)

def weightedForget (L : ContinuousLength G) : U₁(L) →A[𝕜] U₀ :=
  unitizedComparisonContinuous (unweightedAlgHom (L := L)) forgetWeight.continuous

def weightedDivide (L : ContinuousLength G) (n : ℕ) : U₁(L) →A[𝕜] U₁(dividedLength L n) := by
  let f := weightInclusion (α := α) (μ := μ) (dividedLength_le L n)
  let f' : WeightedHaarCrossedProduct α μ L →ₗ[𝕜] WeightedHaarCrossedProduct α μ (dividedLength L n) :=
    { toFun := f, map_add' := f.map_add, map_smul' := f.map_smul }
  exact unitizedComparisonContinuous f <| (f'.mkContinuous 1 <| fun x => by
    rw [one_mul]
    exact weightInclusion_norm_le (dividedLength_le L n) x).continuous

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] in
private theorem weightedDivide_norm_le (L : ContinuousLength G) (n : ℕ) (x : U₁(L)) :
    ‖weightedDivide L n x‖ ≤ ‖x‖ := by
  rw [unitization_norm_def, unitization_norm_def]
  change ‖(ofLp (weightedDivide L n x)).fst‖ + ‖(ofLp (weightedDivide L n x)).snd‖ ≤ _
  rw [show ofLp (weightedDivide L n x) = ⟨(ofLp x).fst, weightInclusion (dividedLength_le L n) (ofLp x).snd⟩
    from unitizedComparison_apply _ _]
  exact add_le_add le_rfl (weightInclusion_norm_le (dividedLength_le L n) (ofLp x).snd)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] in
private theorem weightedDivide_limit (L : ContinuousLength G) (x : U₁(L)) :
    Tendsto (fun n => ‖weightedDivide L n x‖) atTop (𝓝 ‖weightedForget L x‖) := by
  have h (n : ℕ) : ‖weightedDivide L n x‖ = ‖(ofLp x).fst‖ + ‖weightInclusion (dividedLength_le L n) (ofLp x).snd‖ := by
    rw [unitization_norm_def]
    change ‖(ofLp (weightedDivide L n x)).fst‖ + ‖(ofLp (weightedDivide L n x)).snd‖ = _
    rw [show ofLp (weightedDivide L n x) = ⟨(ofLp x).fst, weightInclusion (dividedLength_le L n) (ofLp x).snd⟩
      from unitizedComparison_apply _ _]
  have he : ‖weightedForget L x‖ = ‖(ofLp x).fst‖ + ‖toUnweighted (ofLp x).snd‖ := by
    rw [unitization_norm_def]
    change ‖(ofLp (weightedForget L x)).fst‖ + ‖(ofLp (weightedForget L x)).snd‖ = _
    rw [show ofLp (weightedForget L x) = ⟨(ofLp x).fst, unweightedAlgHom (ofLp x).snd⟩
      from unitizedComparison_apply _ _]
    rfl
  simpa only [h, he] using tendsto_const_nhds.add (tendsto_norm_dividedLength L (ofLp x).snd)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] in
private theorem weightedForget_divide (L : ContinuousLength G) (n : ℕ) (x : U₁(L)) :
    weightedForget (dividedLength L n) (weightedDivide L n x) = weightedForget L x := by
  apply ofLp_injective 1
  change ofLp (unitizedComparison unweightedAlgHom (weightedDivide L n x)) =
    ofLp (unitizedComparison unweightedAlgHom x)
  rw [unitizedComparison_apply, unitizedComparison_apply]
  rw [show ofLp (weightedDivide L n x) = ⟨(ofLp x).fst, weightInclusion (dividedLength_le L n) (ofLp x).snd⟩
    from unitizedComparison_apply _ _]
  exact Unitization.ext rfl (weightInclusion_unweighted _ _)

private def weightedCoordinates {E : Type*} [NonUnitalNormedRing E] [NormedSpace 𝕜 E] :
    BanachUnitization 𝕜 E ≃ₜ 𝕜 × E :=
  (uniformEquiv_unitization_addEquiv_prod 𝕜 E).toHomeomorph.trans (homeomorphProd 1 𝕜 E)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
private theorem weightedForget_denseRange (L : ContinuousLength G) : DenseRange (weightedForget (α := α) (μ := μ) L) := by
  let e : U₀ ≃ₜ 𝕜 × HaarCrossedProduct α μ := weightedCoordinates
  have hd : Dense (univ ×ˢ range (forgetWeight (α := α) (μ := μ) (L := L)) :
      Set (𝕜 × HaarCrossedProduct α μ)) := dense_univ.prod (denseRange_forgetWeight L)
  apply (hd.preimage e.isOpenMap).mono
  intro x hx
  have hx' : (ofLp x).snd ∈ range (forgetWeight (α := α) (μ := μ) (L := L)) := hx.2
  obtain ⟨y, hy⟩ := hx'
  refine ⟨toLp 1 (⟨(ofLp x).fst, y⟩ : Unitization 𝕜 _), ofLp_injective 1 ?_⟩
  exact (unitizedComparison_apply _ _).trans (Unitization.ext rfl hy)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] in
private theorem weightedForget_injective (L : ContinuousLength G) : Function.Injective (weightedForget (α := α) (μ := μ) L) := by
  intro x y h
  apply ofLp_injective 1
  have h' := congrArg (ofLp (p := 1)) h
  change ofLp (unitizedComparison unweightedAlgHom x) = ofLp (unitizedComparison unweightedAlgHom y) at h'
  rw [unitizedComparison_apply, unitizedComparison_apply] at h'
  have hx := congrArg (fun z : Unitization 𝕜 (HaarCrossedProduct α μ) => z.fst) h'
  have hy := congrArg (fun z : Unitization 𝕜 (HaarCrossedProduct α μ) => z.snd) h'
  exact Unitization.ext hx (toUnweighted_injective hy)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] in
private theorem weightedDivide_matrix_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ContinuousLength G) (x : Matrix ι ι (U₁(L))) :
    Tendsto (fun n => ‖matrixContinuousHom (weightedDivide L n) x‖) atTop
      (𝓝 ‖matrixContinuousHom (weightedForget L) x‖) := by
  let f (i : ι) (n : ℕ) : ℝ≥0 := ∑ j : ι, ‖weightedDivide L n (x i j)‖₊
  let b (i : ι) : ℝ≥0 := ∑ j : ι, ‖weightedForget L (x i j)‖₊
  have h (i : ι) : Tendsto (f i) atTop (𝓝 (b i)) := tendsto_finsetSum _ fun j _ =>
    NNReal.tendsto_coe.mp (weightedDivide_limit L (x i j))
  have hs := Tendsto.finset_sup_nhds_apply (s := (Finset.univ : Finset ι)) (fun i _ => h i)
  simpa only [Matrix.linfty_opNorm_def, f, b, matrixContinuousHom_apply] using
    NNReal.tendsto_coe.mpr hs

private theorem matrixContinuousHom_denseRange {𝕜 R S : Type*} [RCLike 𝕜] [NormedRing R] [NormedRing S]
    [NormedAlgebra 𝕜 R] [NormedAlgebra 𝕜 S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →A[𝕜] S) (hf : DenseRange f) : DenseRange (matrixContinuousHom (ι := ι) f) := by
  have hd : Dense (Set.pi univ fun _ : ι => Set.pi univ fun _ : ι => range f) :=
    dense_pi univ fun _ _ => dense_pi univ fun _ _ => hf
  apply hd.mono
  intro x hx
  have h (i j : ι) : x i j ∈ range f := (mem_pi.mp ((mem_pi.mp hx) i (mem_univ _))) j (mem_univ _)
  choose y hy using h
  exact ⟨Matrix.of y, Matrix.ext fun i j => hy i j⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G] in
private theorem weightedForget_matrix_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ContinuousLength G) : Function.Injective (matrixContinuousHom (ι := ι) (weightedForget (α := α) (μ := μ) L)) := by
  intro x y h
  exact Matrix.ext fun i j => weightedForget_injective L (congrArg (fun z : Matrix ι ι U₀ => z i j) h)

open scoped unitInterval in
private theorem closed_basedCubeBoundary {N : Type} [Fintype N] : IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i : N, (fun u : N → I => u i) ⁻¹' ({0, 1} : Set I) := by
    ext u
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

omit [NeZero (BottData.d 𝕜)] in
theorem exists_weightedFamily (L : ContinuousLength G) {j : ℤ} {a : ℕ}
    (p : Family 𝕜 U₀ j a) :
    ∃ (n : ℕ) (q : Family 𝕜 (U₁(dividedLength L n)) j a),
      GenLoop.Homotopic p (onFamily (weightedForget (dividedLength L n)) q) := by
  let ι := Width 𝕜 a
  let v := reference (U₁(L)) ι
  let F := matrixContinuousHom (ι := ι ⊕ ι) (weightedForget (α := α) (μ := μ) L)
  let P (n : ℕ) := matrixContinuousHom (ι := ι ⊕ ι) (weightedDivide (α := α) (μ := μ) L n)
  let J (n : ℕ) := matrixContinuousHom (ι := ι ⊕ ι) (weightedForget (α := α) (μ := μ) (dividedLength L n))
  have hJ n (x : Matrix (ι ⊕ ι) (ι ⊕ ι) (U₁(L))) : J n (P n x) = F x :=
    Matrix.ext fun i j => weightedForget_divide L n (x i j)
  have hP n : P n v.val = (reference (U₁(dividedLength L n)) ι).val :=
    onBase (ι := ι) (weightedDivide (α := α) (μ := μ) L n)
  have hFv : F v.val = (reference U₀ ι).val :=
    onBase (ι := ι) (weightedForget (α := α) (μ := μ) L)
  obtain ⟨n, q, H, hq, hqI, hqE, hH, hHI, h₀, h₁, hE⟩ := exists_idempotentDenseLift
    F (weightedForget_matrix_injective L) (matrixContinuousHom_denseRange _ (weightedForget_denseRange L))
    P J hJ (fun n => matrixContinuousHom_norm_le _ (weightedDivide_norm_le L n)) (weightedDivide_matrix_limit L)
    p.val.continuous.subtype_val (fun x => (p x).property) closed_basedCubeBoundary v.val v.property
    (fun x hx => (congrArg Subtype.val (p.property x hx)).trans hFv.symm)
  let q' : Family 𝕜 (U₁(dividedLength L n)) j a := ⟨⟨fun x => ⟨q x, hqI x⟩, hq.subtype_mk _⟩,
    fun x hx => Subtype.ext ((hqE x hx).trans (hP n))⟩
  exact ⟨n, q', post_hom (fun w => ⟨H w, hHI w⟩) (hH.subtype_mk _)
    (fun x => Subtype.ext (h₀ x)) (fun x => Subtype.ext (h₁ x))
    (fun t x hx => Subtype.ext ((hE t x hx).trans (congrArg Subtype.val (p.property x hx))))⟩

def weightedHaarKForget (L : ContinuousLength G) (j : ℤ) :
    NonUnitalK 𝕜 (I := WeightedHaarCrossedProduct α μ L) j →+
      NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j :=
  nonUnitalKComparisonMap unweightedAlgHom forgetWeight.continuous j

theorem exists_weightedHaarKForget_eq (L : ContinuousLength G) (j : ℤ)
    (x : NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j) :
    ∃ (n : ℕ) (y : NonUnitalK 𝕜 (I := WeightedHaarCrossedProduct α μ (dividedLength L n)) j),
      weightedHaarKForget (dividedLength L n) j y = x :=
  exists_nonUnitalK_of_family_lift (𝕜 := 𝕜) (B := HaarCrossedProduct α μ)
    (fun n => WeightedHaarCrossedProduct α μ (dividedLength L n))
    (fun _ => unweightedAlgHom) (fun _ => forgetWeight.continuous) j
    (fun p => exists_weightedFamily (α := α) (μ := μ) L p) x

theorem nonUnitalK_subsingleton_of_weightedHaarForget (L : ContinuousLength G) (j : ℤ)
    (hzero : ∀ n (y : NonUnitalK 𝕜 (I := WeightedHaarCrossedProduct α μ (dividedLength L n)) j),
      weightedHaarKForget (dividedLength L n) j y = 0) :
    Subsingleton (NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨n, y, hy⟩ := exists_weightedHaarKForget_eq L j x
  exact hy.symm.trans (hzero n y)

theorem nonUnitalK_subsingleton_of_weightedHaar (L : ContinuousLength G) (j : ℤ)
    (hzero : ∀ n, Subsingleton (NonUnitalK 𝕜 (I := WeightedHaarCrossedProduct α μ (dividedLength L n)) j)) :
    Subsingleton (NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨n, y, hy⟩ := exists_weightedHaarKForget_eq L j x
  rw [(hzero n).elim y 0, map_zero] at hy
  exact hy.symm

end Bost.LocallyCompact
