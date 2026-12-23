module

public import Bost.Lafforgue.Poincare.EquivariantApprox
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem sum_reindex_sigma {X : Type*} [AddCommMonoid X] {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (e : (Σ i,Fin (N i)) ≃ Fin (Fintype.card (Σ i,Fin (N i)))) (f : (Σ i,Fin (N i)) → X) :
    (∑ j,f (e.symm j)) = ∑ i,∑ j,f ⟨i,j⟩ := by
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sigma]

theorem amb_smul_add (c : ℂ) (f g : C.Amb) : c • (f+g)=c • f+c • g := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul c (f+g),AEEqFun.coeFn_add f g,AEEqFun.coeFn_add (c • f) (c • g),
    AEEqFun.coeFn_smul c f,AEEqFun.coeFn_smul c g] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,Pi.add_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply,smul_add]

theorem amb_smul_sum {ι : Type*} [Fintype ι] (c : ℂ) (f : ι → C.Amb) :
    c • (∑ i,f i) = ∑ i,c • f i := by
  classical
  generalize (Finset.univ : Finset ι) = I
  induction I using Finset.induction_on with
  | empty => simp [C.amb_smul_zero]
  | insert i I hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,C.amb_smul_add,ih]

theorem finRankOp_convex_sum {ι : Type*} [Fintype ι] (N : ι → ℕ) (a b : ∀ i, Fin (N i) → ℂ × (V → Lam V))
    (ha : ∀ i j,C.IsTestF (a i j).2) (c : ι → ℝ) (x : ℂ × C.Amb) (e : (Σ i,Fin (N i)) ≃ Fin (Fintype.card (Σ i,Fin (N i)))) :
    C.finRankOp (fun j => (c (e.symm j).1:ℂ) • a (e.symm j).1 (e.symm j).2) (fun j => b (e.symm j).1 (e.symm j).2) x =
      ∑ i,(c i:ℂ) • C.finRankOp (a i) (b i) x := by
  classical
  unfold finRankOp
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [Prod.smul_fst,smul_eq_mul]
    let f := fun k : (Σ i,Fin (N i)) => ((b k.1 k.2).1*x.1+C.pairing (b k.1 k.2).2 x.2)*((c k.1:ℂ)*(a k.1 k.2).1)
    change (∑ j,f (e.symm j)) = _
    rw [sum_reindex_sigma N e f]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    ring
  · rw [Prod.snd_sum]
    simp only [Prod.smul_snd]
    let f := fun k : (Σ i,Fin (N i)) => ((b k.1 k.2).1*x.1+C.pairing (b k.1 k.2).2 x.2) • C.ambOf ((c k.1:ℂ) • (a k.1 k.2).2)
    change (∑ j,f (e.symm j)) = _
    rw [sum_reindex_sigma N e f]
    apply Finset.sum_congr rfl
    intro i _
    rw [C.amb_smul_sum (c i:ℂ) (fun j => ((b i j).1*x.1+C.pairing (b i j).2 x.2) • C.ambOf (a i j).2)]
    apply Finset.sum_congr rfl
    intro j _
    let d := (b i j).1*x.1+C.pairing (b i j).2 x.2
    change d • C.ambOf ((c i:ℂ) • (a i j).2) = (c i:ℂ) • d • C.ambOf (a i j).2
    have he : C.ambOf ((c i:ℂ) • (a i j).2) = (c i:ℂ) • C.ambOf (a i j).2 := C.pt_ambOf_smul (c i:ℂ) (C.testF_aesm (ha i j))
    rw [he,C.amb_smul_smul,C.amb_smul_smul,mul_comm]

theorem convexSum_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∑ i,c i = 1) (a : ι → X) (M : ℝ) (ha : ∀ i,‖a i‖ ≤ c i*M) : ‖∑ i,a i‖ ≤ M := by
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ha i).trans_eq (by rw [← Finset.sum_mul,hc,one_mul]))

theorem convexSum_residual {X : Type*} [AddCommGroup X] [Module ℂ X] {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∑ i,c i = 1) (x : X) (a : ι → X) :
    (∑ i,(c i:ℂ) • (x-a i)) = x-∑ i,(c i:ℂ) • a i := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,← Complex.ofReal_sum,hc,Complex.ofReal_one,one_smul]

theorem EquivariantApproxAt.convex_sum {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {D : Submodule ℂ ((ℂ × C.wLp s p) × (ℂ × C.wLp s p))} {T : ℂ × C.Amb → ℂ × C.Amb} {g : Q} {ε : ℝ}
    {ι : Type*} [Fintype ι] (N : ι → ℕ) (a b : ∀ i,Fin (N i) → ℂ × (V → Lam V)) (ha : ∀ i j,C.IsTestF (a i j).2)
    (c : ι → ℝ) (hc : ∀ i,0 ≤ c i) (hsum : ∑ i,c i=1)
    (h : ∀ i,c i ≠ 0 → C.EquivariantApproxAt s p D T g ε (a i) (b i))
    (e : (Σ i,Fin (N i)) ≃ Fin (Fintype.card (Σ i,Fin (N i)))) :
    C.EquivariantApproxAt s p D T g ε (fun j => (c (e.symm j).1:ℂ) • a (e.symm j).1 (e.symm j).2)
      (fun j => b (e.symm j).1 (e.symm j).2) := by
  classical
  let U := fun x => C.conjOp T g (C.hatEmbed s p x)-T (C.hatEmbed s p x)
  let A := fun i x => C.finRankOp (a i) (b i) (C.hatEmbed s p x)
  have hzero (v : ℂ × C.Amb) : (0:ℂ) • v = 0 := Prod.ext (zero_mul _) (C.amb_zero_smul _)
  constructor
  · intro x
    have h₀ (i : ι) : ∃ y : ℂ × C.wLp s p, C.hatEmbed s p y = (c i:ℂ) • (U x-A i x) ∧ ‖y‖ ≤ c i*(ε*‖x‖) := by
      by_cases hi : c i = 0
      · exact ⟨0,by rw [hi,Complex.ofReal_zero,hzero,map_zero],by simp [hi]⟩
      · obtain ⟨y,hy,hyn⟩ := (h i hi).1 x
        refine ⟨(c i:ℂ) • y,by rw [map_smul,hy],?_⟩
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc i)]
        exact mul_le_mul_of_nonneg_left hyn (hc i)
    choose y hy hyn using h₀
    refine ⟨∑ i,y i,?_ ,convexSum_bound c hsum y _ hyn⟩
    rw [map_sum,C.finRankOp_convex_sum N a b ha c _ e]
    simp only [hy]
    exact convexSum_residual c hsum (U x) (fun i => A i x)
  · intro x hx
    have h₀ (i : ι) : ∃ y ∈ D, ∃ v : ℂ × C.wLp s p,
        C.hatEmbed s p y.1 = (c i:ℂ) • (U x.1-A i x.1) ∧ C.hatEmbed s p v = (c i:ℂ) • (U x.2-A i x.2) ∧
          ‖y.2+v‖ ≤ c i*(ε*‖x.1‖) := by
      by_cases hi : c i=0
      · exact ⟨0,D.zero_mem,0,by rw [hi,Complex.ofReal_zero,hzero]; exact map_zero _,by rw [hi,Complex.ofReal_zero,hzero,map_zero],by simp [hi]⟩
      · obtain ⟨y,hy,v,hy₁,hv,hn⟩ := (h i hi).2 x hx
        refine ⟨(c i:ℂ) • y,D.smul_mem _ hy,(c i:ℂ) • v,?_ ,?_ ,?_⟩
        · rw [Prod.smul_fst,map_smul,hy₁]
        · rw [map_smul,hv]
        · rw [Prod.smul_snd,← smul_add,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc i)]
          exact mul_le_mul_of_nonneg_left hn (hc i)
    choose y hy v hy₁ hv hn using h₀
    refine ⟨∑ i,y i,D.sum_mem fun i _ => hy i,∑ i,v i,?_ ,?_ ,?_⟩
    · rw [Prod.fst_sum,map_sum,C.finRankOp_convex_sum N a b ha c _ e]
      simp only [hy₁]
      exact convexSum_residual c hsum (U x.1) (fun i => A i x.1)
    · rw [map_sum,C.finRankOp_convex_sum N a b ha c _ e]
      simp only [hv]
      exact convexSum_residual c hsum (U x.2) (fun i => A i x.2)
    · rw [Prod.snd_sum,← Finset.sum_add_distrib]
      exact convexSum_bound c hsum _ _ hn

theorem JA_almost_equivariant_glue (K : Set (ℝ × ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.regionA z.1 z.2.1 z.2.2) (g : Q) (ε : ℝ)
    (hloc : ∀ z₀ ∈ K, ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)), (∀ i,C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧
      ∃ U ∈ 𝓝 z₀, ∃ W ∈ 𝓝 g, ∀ z ∈ U, ∀ g' ∈ W, ∀ (_ : Fact (1 ≤ z.2.2)), C.regionA z.1 z.2.1 z.2.2 →
        C.EquivariantApproxAt z.1 z.2.2 (C.EhatA z.1 z.2.1 z.2.2) (C.JAAmb z.2.1) g' ε a b) :
    ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)) (c : Fin N → ℝ × ℝ × ℝ≥0∞ → ℂ),
      (∀ i,C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧ (∀ i, ContinuousOn (c i) K) ∧
      ∃ U ∈ 𝓝 g, ∀ g' ∈ U, ∀ z ∈ K, ∀ (_ : Fact (1 ≤ z.2.2)),
        C.EquivariantApproxAt z.1 z.2.2 (C.EhatA z.1 z.2.1 z.2.2) (C.JAAmb z.2.1) g' ε (fun i => c i z • a i) b := by
  classical
  choose N a b hab U hU W hW hA using fun z : K => hloc z.1 z.2
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover (fun z : K => interior (U z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.2 ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.2 (hU ⟨z,hz⟩)⟩)
  let J := {z : K // z ∈ I}
  let : Fintype J := inferInstance
  let V := fun j : J => interior (U j.1)
  have hV : K ⊆ ⋃ j,V j := by
    intro z hz
    obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.1 (hI hz)
    exact mem_iUnion.2 ⟨⟨j,hj⟩,hz'⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite hK.isClosed V (fun _ => isOpen_interior) (locallyFinite_of_finite _) hV
  let n := fun j : J => N j.1
  let e := Fintype.equivFin (Σ j : J,Fin (n j))
  refine ⟨Fintype.card (Σ j : J,Fin (n j)),fun i => a (e.symm i).1.1 (e.symm i).2,fun i => b (e.symm i).1.1 (e.symm i).2,
    fun i z => ↑(ρ (e.symm i).1 z),fun i => hab _ _,fun i => (Complex.continuous_ofReal.comp (ρ (e.symm i).1).continuous).continuousOn,
    ⋂ j : J,W j.1,?_ ,?_⟩
  · exact (Filter.iInter_mem.2 (fun j : J => hW j.1))
  · intro g' hg' z hz inst
    apply EquivariantApproxAt.convex_sum C n (fun j => a j.1) (fun j => b j.1) (fun j i => (hab _ _).1) (fun j => ρ j z) (fun j => ρ.nonneg j z) _ _ e
    · simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hz
    · intro j hj
      have hz' : z ∈ V j := hρ j (subset_tsupport _ hj)
      exact hA j.1 z (interior_subset hz') g' (mem_iInter.1 hg' j) inst (hKr z hz)

end Chart

end Bost.Lafforgue
