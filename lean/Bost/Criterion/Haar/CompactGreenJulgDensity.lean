module

public import Bost.Criterion.Haar.CompactGreenJulgRegular
public import Bost.KK.RealCStar.API
public import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Set Filter ContinuousMap Analytic Statement KK.RealCStar

theorem greenPartitionApprox {X D : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (f : C(X,D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PartitionOfUnity X X univ, ∃ I : Finset X,
      ∀ x, ‖f x - ∑ i ∈ I, p i x • f i‖ ≤ ε := by
  classical
  let U := fun i : X => f ⁻¹' Metric.ball (f i) ε
  have ho (i : X) : IsOpen (U i) := Metric.isOpen_ball.preimage f.continuous
  have hU : univ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self hε⟩
  obtain ⟨p,hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho hU
  let I := p.locallyFinite.finite_nonempty_of_compact.toFinset
  have hI (x : X) : Function.support (p · x) ⊆ I := by
    intro i hi
    exact p.locallyFinite.finite_nonempty_of_compact.mem_toFinset.mpr ⟨x,hi⟩
  have hp1 (x : X) : ∑ i ∈ I, p i x = 1 :=
    (finsum_eq_sum_of_support_subset _ (hI x)).symm.trans (p.sum_eq_one (mem_univ x))
  refine ⟨p,I,fun x => ?_⟩
  have he : f x - ∑ i ∈ I, p i x • f i = ∑ i ∈ I, p i x • (f x-f i) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hp1,one_smul]
  rw [he]
  calc
    _ ≤ ∑ i ∈ I, ‖p i x • (f x-f i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, p i x * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.nonneg i x)]
      by_cases hz : p i x = 0
      · simp [hz]
      · have h := Metric.mem_ball.mp (hp i (subset_closure hz))
        rw [dist_eq_norm] at h
        exact mul_le_mul_of_nonneg_left h.le (p.nonneg i x)
    _ = ε := by rw [← Finset.sum_mul,hp1,one_mul]

variable {𝕜 : Type} {B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]

local instance greenDensityReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance greenDensityTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenDensityMulTower : IsScalarTower ℝ B B := ⟨fun r b d => smul_mul_assoc (r : 𝕜) b d⟩
local instance greenDensitySmulComm : SMulCommClass ℝ B B := ⟨fun r b d => smul_comm (r : 𝕜) b d⟩
local instance greenDensityStar : StarModule ℝ B := ⟨fun r b => by
  change star ((r : 𝕜) • b) = (r : 𝕜) • star b
  rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]⟩

private def greenSeparatedCoefficient (φ ψ : C(G,ℝ)) : B →L[ℝ] C(G × G,B) :=
  ({ toFun := fun a => ⟨fun p => (φ p.1 * ψ p.2) • a,
       ((φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).smul continuous_const⟩
     map_add' a b := ContinuousMap.ext fun p => smul_add (φ p.1 * ψ p.2) a b
     map_smul' r a := ContinuousMap.ext fun p => smul_comm (φ p.1 * ψ p.2) r a } : B →ₗ[ℝ] C(G×G,B)).mkContinuous
    (‖φ‖ * ‖ψ‖) fun a => (ContinuousMap.norm_le _ (by positivity)).mpr fun p => by
      change ‖(φ p.1 * ψ p.2) • a‖ ≤ (‖φ‖*‖ψ‖)*‖a‖
      rw [norm_smul,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (φ.norm_coe_le_norm p.1) (ψ.norm_coe_le_norm p.2)
        (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

private def greenOneSidedKernel (φ : C(G,ℝ)) (b : C(G,B)) : C(G × G,B) :=
  ⟨fun p => φ p.1 • b p.2,(φ.continuous.comp continuous_fst).smul (b.continuous.comp continuous_snd)⟩

abbrev greenRankSpan : Submodule 𝕜 C(G × G,B) :=
  Submodule.span 𝕜 (range fun p : C(G,B) × C(G,B) => greenRankKernel p.1 p.2)

private theorem greenSeparatedCoefficient_mem_closure (φ ψ : C(G,ℝ)) (a : B) :
    greenSeparatedCoefficient (𝕜 := 𝕜) φ ψ a ∈ (greenRankSpan (𝕜 := 𝕜)).topologicalClosure := by
  let L := greenSeparatedCoefficient (𝕜 := 𝕜) (B := B) φ ψ
  refine map_mem_closure (f := L) L.continuous
    (mem_closure_range_mul_star (isCStar_real (Fact.out : IsCStar 𝕜 B)) a) ?_
  rintro _ ⟨⟨b,d⟩,rfl⟩
  let x : C(G,B) := ⟨fun t => φ t • b,φ.continuous.smul continuous_const⟩
  let y : C(G,B) := ⟨fun t => ψ t • d,ψ.continuous.smul continuous_const⟩
  apply Submodule.subset_span
  refine ⟨(x,y),ContinuousMap.ext fun p => ?_⟩
  change (φ p.1 • b) * star (ψ p.2 • d) = (φ p.1 * ψ p.2) • (b * star d)
  rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul]

private theorem greenOneSidedKernel_mem_closure (φ : C(G,ℝ)) (b : C(G,B)) :
    greenOneSidedKernel (𝕜 := 𝕜) φ b ∈ (greenRankSpan (𝕜 := 𝕜)).topologicalClosure := by
  classical
  change greenOneSidedKernel (𝕜 := 𝕜) φ b ∈
    closure ((greenRankSpan (𝕜 := 𝕜) (G := G) (B := B) : Submodule 𝕜 C(G × G,B)) : Set C(G × G,B))
  rw [← closure_closure,Metric.mem_closure_iff]
  intro ε hε
  let δ := ε / (‖φ‖+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p,I,hp⟩ := greenPartitionApprox b hδ
  let R := ∑ i ∈ I, greenSeparatedCoefficient (𝕜 := 𝕜) φ (p i) (b i)
  have hR : R ∈ (greenRankSpan (𝕜 := 𝕜)).topologicalClosure :=
    Submodule.sum_mem _ fun i _ => greenSeparatedCoefficient_mem_closure (𝕜 := 𝕜) φ (p i) (b i)
  refine ⟨R,hR,?_⟩
  rw [dist_eq_norm]
  have hle : ‖greenOneSidedKernel (𝕜 := 𝕜) φ b - R‖ ≤ ‖φ‖ * δ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    rintro ⟨s,t⟩
    have he : (greenOneSidedKernel (𝕜 := 𝕜) φ b - R) (s,t) =
        φ s • (b t - ∑ i ∈ I, p i t • b i) := by
      simp only [R,ContinuousMap.sub_apply,ContinuousMap.sum_apply]
      change φ s • b t - ∑ i ∈ I, (φ s * p i t) • b i = _
      simp only [mul_smul,Finset.smul_sum,smul_sub]
    rw [he,norm_smul]
    exact mul_le_mul (φ.norm_coe_le_norm s) (hp t) (norm_nonneg _) (norm_nonneg _)
  refine hle.trans_lt ?_
  dsimp [δ]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity : 0 < ‖φ‖+1)).mpr
  nlinarith

theorem greenRankSpan_dense : Dense
    ((greenRankSpan (𝕜 := 𝕜) (G := G) (B := B) : Submodule 𝕜 C(G × G,B)) : Set C(G × G,B)) := by
  classical
  intro K
  rw [← closure_closure,Metric.mem_closure_iff]
  intro ε hε
  let : NormedSpace ℝ C(G,B) := NormedSpace.restrictScalars ℝ 𝕜 _
  obtain ⟨p,I,hp⟩ := greenPartitionApprox K.curry (half_pos hε)
  let R := ∑ i ∈ I, greenOneSidedKernel (𝕜 := 𝕜) (p i) (K.curry i)
  have hR : R ∈ (greenRankSpan (𝕜 := 𝕜)).topologicalClosure :=
    Submodule.sum_mem _ fun i _ => greenOneSidedKernel_mem_closure (𝕜 := 𝕜) (p i) (K.curry i)
  refine ⟨R,hR,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  rintro ⟨s,t⟩
  have h := (K.curry s - ∑ i ∈ I, p i s • K.curry i).norm_coe_le_norm t
  have hle := h.trans (hp s)
  simpa only [R,ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.curry_apply,greenOneSidedKernel,ContinuousMap.coe_mk] using hle

open MeasureTheory MeasureTheory.Measure

variable [Group G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.WeaklyRegular]

theorem greenKernelOperator_compact (K : C(G × G,B)) :
    greenKernelOperator (𝕜 := 𝕜) μ K ∈ (greenRegularModule (𝕜 := 𝕜) (B := B) μ).compactOperators := by
  let F := greenKernelOperatorLinear (𝕜 := 𝕜) (B := B) μ
  let M := greenRegularModule (𝕜 := 𝕜) (B := B) μ
  have hspan : greenRankSpan (𝕜 := 𝕜) ≤ M.compactOperators.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change greenKernelOperator (𝕜 := 𝕜) μ (greenRankKernel a b) ∈ M.compactOperators
    rw [greenKernelOperator_rank]
    exact M.rankOne_mem_compact _ _
  exact closure_minimal hspan ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
    (greenRankSpan_dense (𝕜 := 𝕜) K)

end Bost.Criterion.Haar
