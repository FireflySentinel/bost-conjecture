module

public import Bost.Amenable.ProperSliceInductionScale

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.SliceData

open Bost.KK Bost.Statement Bost.Lafforgue.Dirac

private theorem weighted_error {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {I : Type*}
    [Fintype I] (a : B) (b : I → B) (p : I → ℝ) (hp : ∀ i,0≤p i)
    (hs : ∑ i,p i≤1) (ε : ℝ)
    (ha : (1-∑ i,p i)*‖a‖ ≤ (1-∑ i,p i)*ε)
    (hb : ∀ i, p i*‖a-b i‖≤p i*ε) :
    ‖a-∑ i,(p i:ℂ) • b i‖≤ε := by
  classical
  have he : a-∑ i,(p i:ℂ) • b i=
      ((1-∑ i,p i : ℝ):ℂ) • a+∑ i,(p i:ℂ) • (a-b i) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum,sub_smul,one_smul,smul_sub,
      Finset.sum_sub_distrib,Finset.sum_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖((1-∑ i,p i : ℝ):ℂ) • a‖ + ‖∑ i,(p i:ℂ) • (a-b i)‖ := norm_add_le _ _
    _ ≤ (1-∑ i,p i)*ε + ∑ i,p i*ε := by
      apply add_le_add
      · rwa [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs)]
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
        exact hb i
    _ = ε := by rw [← Finset.sum_mul]; ring

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] {P : ProperSupportedObject.{max u v,v} G} {K : Subgroup G}
  [IsClosed (K : Set G)] (D : SliceData P K)

local notation "A" => P.obj.alg.carrier
local notation "α₀" => P.obj.alg.action
local notation "X" => P.space
local notation "Y" => G ⧸ K
local notation "q" => D.ideal.fiberHom
local notation "B" => D.ideal.Fiber
local notation "β₀" => D.fiberAction
local notation "Ind" => Induced K β₀

omit [LocallyCompactSpace G] in
theorem sectionHom_eval_surjective (g : G) : Function.Surjective (fun a : A => (D.sectionHom a : G →ᵇ B) g) := by
  intro b
  obtain ⟨a,ha⟩ := D.ideal.fiberHom_surjective b
  refine ⟨α₀ g a,?_⟩
  dsimp only
  rw [D.sectionHom_apply,sectionValue,← (α₀).mul_apply,inv_mul_cancel,(α₀).one_apply,ha]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [IsClosed (K : Set G)] in
private theorem difference_norm_coset (F H : Ind) {g h : G} (he : (g:Y)=(h:Y)) :
    ‖(F : G →ᵇ B) g-(H : G →ᵇ B) g‖ = ‖(F : G →ᵇ B) h-(H : G →ᵇ B) h‖ := by
  let k : K := ⟨g⁻¹*h,QuotientGroup.eq.mp he⟩
  have hk : h=g*k := by change h=g*(g⁻¹*h); rw [mul_inv_cancel_left]
  rw [hk,F.apply_mul,H.apply_mul,← map_sub,(β₀).norm_apply]

omit [LocallyCompactSpace G] in
private theorem sectionHom_sum_apply {I : Type*} (s : Finset I) (a : I → A) (g : G) :
    (D.sectionHom (∑ i ∈ s,a i) : G →ᵇ B) g=∑ i ∈ s,(D.sectionHom (a i) : G →ᵇ B) g := by
  rw [D.sectionHom_apply]
  simp only [D.sectionHom_apply,sectionValue,map_sum]

theorem sectionHom_surjective : Function.Surjective D.sectionHom := by
  classical
  intro F
  have hh : F∈closure (range D.sectionHom) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨C,hC,hF⟩ := F.vanishes (ε/2) (half_pos hε)
    choose g hg using (fun y : Y => QuotientGroup.mk_surjective y)
    choose a ha using (fun y : Y => D.sectionHom_eval_surjective (g y) ((F : G →ᵇ B) (g y)))
    let O := fun y : Y => ((↑) : G → Y) '' {z : G | ‖(F : G →ᵇ B) z-(D.sectionHom (a y) : G →ᵇ B) z‖ < ε/2}
    have hO (y : Y) : IsOpen (O y) :=
      QuotientGroup.isOpenMap_coe _ (isOpen_lt
        ((F : G →ᵇ B).continuous.sub (D.sectionHom (a y) : G →ᵇ B).continuous).norm continuous_const)
    have hyO (y : Y) : y∈O y := by
      refine ⟨g y, ?_, hg y⟩
      change ‖(F : G →ᵇ B) (g y)-(D.sectionHom (a y) : G →ᵇ B) (g y)‖ < ε/2
      have he : (D.sectionHom (a y) : G →ᵇ B) (g y) = (F : G →ᵇ B) (g y) := ha y
      rw [he,sub_self,norm_zero]
      exact half_pos hε
    have hsmall (y : Y) (z : G) (hz : (z:Y)∈O y) :
        ‖(F : G →ᵇ B) z-(D.sectionHom (a y) : G →ᵇ B) z‖<ε/2 := by
      obtain ⟨w,hw,he⟩ := hz
      rw [difference_norm_coset D F (D.sectionHom (a y)) he.symm]
      exact hw
    obtain ⟨t,ht⟩ := hC.elim_finite_subcover O hO (fun y _ => mem_iUnion.mpr ⟨y,hyO y⟩)
    let I := ↥t
    have ht' : C ⊆ ⋃ i : I,O i.1 := by
      intro y hy
      obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (ht hy)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hyi⟩
    obtain ⟨ρ,hρ,_⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hC
      (fun i : I => O i.1) (fun i => hO i.1) (locallyFinite_of_finite _) ht'
    have hρI (i : I) (y : Y) : ρ i y∈Icc (0:ℝ) 1 := ⟨ρ.nonneg i y,ρ.le_one i y⟩
    choose b hb using fun i : I => D.baseScale_mem_range (ρ i) (hρI i) (a i.1)
    refine ⟨D.sectionHom (∑ i,b i),⟨_,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hm : ‖F-D.sectionHom (∑ i,b i)‖≤ε/2 := by
      apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
      intro z
      change ‖(F : G →ᵇ B) z - (D.sectionHom (∑ i,b i) : G →ᵇ B) z‖ ≤ ε/2
      rw [D.sectionHom_sum_apply]
      have hpoint (i : I) : (D.sectionHom (b i) : G →ᵇ B) z =
          (ρ i (z:Y):ℂ) • (D.sectionHom (a i.1) : G →ᵇ B) z := by
        rw [hb i,D.baseScale_apply]
      simp only [hpoint]
      apply weighted_error _ _ _ (fun i => ρ.nonneg i _) ?_ _ ?_ ?_
      · simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one (z:Y)
      · by_cases hz : (z:Y)∈C
        · rw [show ∑ i : I,ρ i (z:Y)=1 by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hz,
            sub_self,zero_mul,zero_mul]
        · exact mul_le_mul_of_nonneg_left (hF z hz).le (sub_nonneg.mpr
            (by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one (z:Y)))
      · intro i
        by_cases hi : ρ i (z:Y)=0
        · simp [hi]
        · have hz : (z:Y)∈O i.1 := hρ i (subset_closure (show (z:Y)∈Function.support (ρ i) from hi))
          exact mul_le_mul_of_nonneg_left (hsmall i.1 z hz).le (ρ.nonneg i _)
    exact hm.trans_lt (half_lt_self hε)
  exact D.sectionHom_closedRange.closure_subset hh

end Bost.Amenable.HigsonKasparov.SliceData
