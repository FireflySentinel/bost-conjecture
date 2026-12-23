module

public import OAI.Analysis.JiangSu.CentralSequences.QuasicentralResolvent

@[expose] public section

namespace OAI
noncomputable section
universe uD
namespace Pureness
structure ClosedStarIdeal (D : Type uD) [CStarAlgebra D] where
  ideal : TwoSidedIdeal D
  star_mem : ∀ {u : D}, u ∈ ideal → star u ∈ ideal
  isClosed : IsClosed (ideal : Set D)
end Pureness
namespace Pureness.ClosedStarIdeal
open Filter
open scoped Topology NNReal ENNReal
variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
variable (J : ClosedStarIdeal D)

def idealStarAlgebra : NonUnitalStarSubalgebra ℂ (D) where
  carrier := J.ideal
  zero_mem' := (J.ideal).zero_mem
  add_mem' := (J.ideal).add_mem
  mul_mem' {u v} _ hv := (J.ideal).mul_mem_left u v hv
  smul_mem' c u hu := by
    change c • u ∈ J.ideal
    rw [Algebra.smul_def]
    exact (J.ideal).mul_mem_left (algebraMap ℂ _ c) u hu
  star_mem' := J.star_mem

instance idealStarAlgebraCompleteSpace : CompleteSpace (J.idealStarAlgebra) :=
  (J.isClosed).completeSpace_coe
instance idealStarAlgebraCStar : NonUnitalCStarAlgebra (J.idealStarAlgebra) where
  norm_mul_self_le u := CStarRing.norm_mul_self_le u.1

instance idealPartialOrder : PartialOrder (J.idealStarAlgebra) :=
  CStarAlgebra.spectralOrder _
instance idealStarOrderedRing : StarOrderedRing (J.idealStarAlgebra) :=
  CStarAlgebra.spectralOrderedRing _

local instance : LE (J.idealStarAlgebra) := (J.idealPartialOrder).toLE
local instance : Preorder (J.idealStarAlgebra) := (J.idealPartialOrder).toPreorder

def idealInclusion : J.idealStarAlgebra →⋆ₙₐ[ℂ] D where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma idealInclusion_nonneg {e : J.idealStarAlgebra} (he : 0 ≤ e) :
    0 ≤ (e : D) :=
  by
    have hs : star (CFC.sqrt e)*CFC.sqrt e = e := by
      rw [(CFC.sqrt_nonneg e).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self e he]
    have hs' := congrArg Subtype.val hs
    rw [← hs']
    exact star_mul_self_nonneg _
end Pureness.ClosedStarIdeal
namespace Quasicentral

section
open Filter Topology Pureness
open scoped ComplexOrder NNReal

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma exists_strict_ideal_contraction (J : ClosedStarIdeal A) (W : Finset A)
    (hW : ∀ w∈W, w∈J.ideal) {ε : ℝ} (hε : 0<ε) :
    ∃ e : A, e∈J.ideal ∧ 0≤e ∧ ‖e‖<1 ∧
      ∀ w∈W, ‖star w*(1-e)*w‖<ε^2 := by
  let l := CStarAlgebra.approximateUnit J.idealStarAlgebra
  have hl := CStarAlgebra.increasingApproximateUnit J.idealStarAlgebra
  have hw (w : A) (hw : w∈W) :
      ∀ᶠ e : J.idealStarAlgebra in l, ‖star w*(1-(e:A))*w‖<ε^2 := by
    let w' : J.idealStarAlgebra := ⟨w,hW w hw⟩
    have ht := (tendsto_const_nhds (x := w')).sub (hl.tendsto_mul_right w')
    have ht' := (tendsto_const_nhds (x := star w')).mul ht
    have hn := (continuous_norm.tendsto (0 : J.idealStarAlgebra)).comp (by simpa using ht')
    simp only [norm_zero] at hn
    have hn' := hn.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    filter_upwards [hn'] with e he
    change ‖star w*(w-(e:A)*w)‖<ε^2 at he
    simpa only [mul_sub,sub_mul,mul_one,mul_assoc] using he
  have hall : ∀ᶠ e : J.idealStarAlgebra in l, ∀ w∈W, ‖star w*(1-(e:A))*w‖<ε^2 :=
    (eventually_all_finset W).mpr hw
  obtain ⟨e,⟨hp,hn⟩,he⟩ :=
    (CStarAlgebra.hasBasis_approximateUnit J.idealStarAlgebra).eventually_iff.mp hall
  refine ⟨e,e.2,J.idealInclusion_nonneg hp,hn,?_⟩
  exact he ⟨@le_refl _ J.idealPartialOrder.toPreorder e,by simpa only [Metric.mem_closedBall,dist_zero_right] using hn.le⟩

omit [PartialOrder A] [StarOrderedRing A] in
lemma ideal_conjugate_mem (J : ClosedStarIdeal A) (u : unitary A) {a : A}
    (ha : a∈J.ideal) : conjugate u a∈J.ideal :=
  J.ideal.mul_mem_right _ _ (J.ideal.mul_mem_left _ _ ha)

theorem exists_quasicentral_unitary_contraction (J : ClosedStarIdeal A)
    (K : Finset (unitary A)) (hKstar : ∀ u∈K, star u∈K)
    (W : Finset A) (hW : ∀ w∈W, w∈J.ideal) {ε : ℝ} (hε : 0<ε)
    {N : ℕ} (hN : 0<N) :
    ∃ e : A, e∈J.ideal ∧ 0≤e ∧ e≤1 ∧
      (∀ w∈W, ‖w-e*w‖≤ε) ∧
      (∀ u∈K, ‖(u:A)*e-e*(u:A)‖≤(N:ℝ)⁻¹) := by
  obtain ⟨e₀,he₀J,he₀,he₀n,he₀W⟩ := exists_strict_ideal_contraction J W hW hε
  obtain ⟨e,heJ,hep,he1,he₀e,heK⟩ := exists_logarithmic_contraction
    J.idealStarAlgebra J.isClosed K hKstar (fun u _ a ha => ideal_conjugate_mem J u ha)
    he₀J he₀ he₀n hN
  refine ⟨e,heJ,hep,he1,?_,heK⟩
  intro w hw
  exact CStarAlgebra.norm_sub_mul_self_le w he₀ ⟨he₀e,he1⟩ hε.le (he₀W w hw).le

theorem exists_quasicentral_contraction (J : ClosedStarIdeal A) (F W : Finset A)
    (hW : ∀ w∈W, w∈J.ideal) {ε : ℝ} (hε : 0<ε) :
    ∃ e : A, e∈J.ideal ∧ 0≤e ∧ e≤1 ∧
      (∀ w∈W, ‖w-e*w‖≤ε) ∧ (∀ a∈F, ‖a*e-e*a‖<ε) := by
  classical
  choose u c huc hc using (fun a : A => CStarAlgebra.exists_sum_four_unitary a)
  let K₀ : Finset (unitary A) := F.biUnion (fun a => Finset.univ.image (u a))
  let K := K₀ ∪ K₀.image star
  have huK (a : A) (ha : a∈F) (i : Fin 4) : u a i∈K :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  have hKs (v : unitary A) (hv : v∈K) : star v∈K := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_union_left _ (by simpa using hw)
  let M : ℝ := 1+∑ a∈F, 2*‖a‖
  have hM : 0<M := lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun a _ => by positivity)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (div_pos hε hM)
  have hn' : ((n+1:ℕ):ℝ)⁻¹ < ε/M := by simpa only [Nat.cast_add,Nat.cast_one,one_div] using hn
  obtain ⟨e,heJ,hep,he1,heW,heK⟩ := exists_quasicentral_unitary_contraction J K hKs W hW hε (Nat.succ_pos n)
  refine ⟨e,heJ,hep,he1,heW,?_⟩
  intro a ha
  have hMa : 2*‖a‖ ≤ M :=
    (Finset.single_le_sum (f := fun b : A => 2*‖b‖) (fun b _ => by positivity) ha).trans (le_add_of_nonneg_left zero_le_one)
  calc
    ‖a*e-e*a‖ = ‖∑ i : Fin 4, c a i • ((u a i:A)*e-e*(u a i:A))‖ := by
      congr 1
      conv_lhs => rw [huc a]
      simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_sub,Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin 4, ‖c a i‖*‖(u a i:A)*e-e*(u a i:A)‖ := by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun i : Fin 4 => c a i • ((u a i:A)*e-e*(u a i:A)))
    _ ≤ ∑ _i : Fin 4, (‖a‖/2)*((n+1:ℕ):ℝ)⁻¹ :=
      Finset.sum_le_sum fun i _ => mul_le_mul (hc a i) (heK _ (huK a ha i)) (norm_nonneg _) (by positivity)
    _ = 2*‖a‖*((n+1:ℕ):ℝ)⁻¹ := by simp; ring
    _ ≤ M*((n+1:ℕ):ℝ)⁻¹ := mul_le_mul_of_nonneg_right hMa (by positivity)
    _ < M*(ε/M) := mul_lt_mul_of_pos_left hn' hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

end
end Quasicentral
end
end OAI
