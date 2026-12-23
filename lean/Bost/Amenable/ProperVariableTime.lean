module

public import Bost.Amenable.ProperSupportFibers
public import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty ENNReal

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

def scaleFiber (f : C(X,ℝ)) (hf : ∀ x, f x ∈ Icc 0 1) :
    A →L[ℂ] P.FiberProduct := by
  let q : A →ₗ[ℂ] P.FiberProduct :=
    { toFun := fun a => ⟨fun x => (f x:ℂ) • P.pointQuot x a, memℓp_infty ⟨‖a‖,by
        rintro _ ⟨x,rfl⟩
        dsimp only
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf x).2).trans
          ((P.pointIdeal x).fiberHom_norm_le a)⟩⟩
      map_add' := fun a b => by
        refine lp.ext (funext fun x => ?_)
        change (f x:ℂ) • P.pointQuot x (a+b) =
          (f x:ℂ) • P.pointQuot x a + (f x:ℂ) • P.pointQuot x b
        rw [map_add,smul_add]
      map_smul' := fun c a => by
        refine lp.ext (funext fun x => ?_)
        change (f x:ℂ) • P.pointQuot x (c • a) = c • ((f x:ℂ) • P.pointQuot x a)
        rw [map_smul,smul_comm] }
  exact q.mkContinuous 1 (fun a => by
    rw [one_mul]
    apply lp.norm_le_of_forall_le (norm_nonneg a)
    intro x
    change ‖(f x:ℂ) • P.pointQuot x a‖≤‖a‖
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x).2).trans
      ((P.pointIdeal x).fiberHom_norm_le a))

theorem scaleFiber_apply (f : C(X,ℝ)) (hf : ∀ x, f x ∈ Icc 0 1) (a : A) (x : X) :
    P.scaleFiber f hf a x = (f x:ℂ) • P.pointQuot x a := rfl

theorem scaleFiber_mem_range (f : C(X,ℝ)) (hf : ∀ x, f x ∈ Icc 0 1) (a : A) :
    P.scaleFiber f hf a ∈ range P.fiberProductHom := by
  have hclosed : IsClosed {z : A | P.scaleFiber f hf z ∈ range P.fiberProductHom} :=
    P.fiberProductHom_closedRange.preimage (P.scaleFiber f hf).continuous
  apply closure_minimal (s := {a : A | ∃ g b, P.centerHom g*b=a})
    (t := {z : A | P.scaleFiber f hf z ∈ range P.fiberProductHom}) ?_ hclosed (P.nondegenerate a)
  intro z hz
  obtain ⟨g,b,rfl⟩ := hz
  let g' := boundedC0RealMul f f.continuous 1 (fun x => by rw [abs_of_nonneg (hf x).1]; exact (hf x).2) g
  refine ⟨P.centerHom g'*b,lp.ext (funext fun x => ?_)⟩
  rw [P.fiberProductHom_apply,P.scaleFiber_apply,P.pointQuot_center_mul,P.pointQuot_center_mul,← smul_assoc]
  change (f x • g x) • P.pointQuot x b = ((f x:ℂ) • g x) • P.pointQuot x b
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

def scale (f : C(X,ℝ)) (hf : ∀ x, f x ∈ Icc 0 1) (a : A) : A :=
  Classical.choose (P.scaleFiber_mem_range f hf a)

theorem scale_fiber (f : C(X,ℝ)) (hf : ∀ x, f x ∈ Icc 0 1) (a : A) (x : X) :
    P.pointQuot x (P.scale f hf a) = (f x:ℂ) • P.pointQuot x a :=
  congrArg (fun q : P.FiberProduct => q x) (Classical.choose_spec (P.scaleFiber_mem_range f hf a))

open unitInterval

def samplingFiber (a : C(I,A)) (φ : C(X,I)) : P.FiberProduct :=
  ⟨fun x => P.pointQuot x (a (φ x)),memℓp_infty ⟨‖a‖,by
    rintro _ ⟨x,rfl⟩
    exact ((P.pointIdeal x).fiberHom_norm_le _).trans (ContinuousMap.norm_coe_le_norm a (φ x))⟩⟩

theorem samplingFiber_mem_range (a : C(I,A)) (φ : C(X,I)) :
    P.samplingFiber a φ ∈ range P.fiberProductHom := by
  classical
  apply P.fiberProductHom_closedRange.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let U : I → Set I := fun i => {t | dist (a t) (a i)<ε/2}
  have hU (i : I) : IsOpen (U i) := Metric.isOpen_ball.preimage a.continuous
  have hui (i : I) : i∈U i := by change dist (a i) (a i)<_; rw [dist_self]; exact half_pos hε
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hU (fun x _ => mem_iUnion.mpr ⟨x,hui x⟩)
  let J := ↥F
  have hcov : (univ : Set I) ⊆ ⋃ j : J,U j.1 := by
    intro t ht
    obtain ⟨j,hj,hjt⟩ := mem_iUnion₂.mp (hF ht)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hjt⟩
  obtain ⟨ρ,hρ,_⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space isCompact_univ
    (fun j : J => U j.1) (fun j => hU j.1) (locallyFinite_of_finite _) hcov
  let p (j : J) : C(X,ℝ) := (ρ j).comp φ
  have hp (j : J) (x : X) : p j x∈Icc 0 1 := ⟨ρ.nonneg j (φ x),ρ.le_one j (φ x)⟩
  let b : A := ∑ j : J,P.scale (p j) (hp j) (a j.1)
  refine ⟨P.fiberProductHom b,⟨b,rfl⟩,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  change ‖P.pointQuot x (a (φ x)) - P.pointQuot x b‖≤ε/2
  have hsum : ∑ j : J,p j x = 1 := by
    change ∑ j : J,ρ j (φ x) = 1
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ (φ x))
  have hsum' : ∑ j : J,(p j x:ℂ)=1 := by
    rw [← Complex.ofReal_sum,hsum,Complex.ofReal_one]
  rw [show P.pointQuot x b=∑ j : J,(p j x:ℂ) • P.pointQuot x (a j.1) from by
    unfold b
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => P.scale_fiber (p j) (hp j) (a j.1) x)]
  have he : P.pointQuot x (a (φ x)) - ∑ j : J,(p j x:ℂ) • P.pointQuot x (a j.1) =
      ∑ j : J,(p j x:ℂ) • (P.pointQuot x (a (φ x))-P.pointQuot x (a j.1)) := by
    rw [show ∑ j : J,(p j x:ℂ) • (P.pointQuot x (a (φ x))-P.pointQuot x (a j.1)) =
       (∑ j : J,(p j x:ℂ)) • P.pointQuot x (a (φ x)) - ∑ j : J,(p j x:ℂ) • P.pointQuot x (a j.1) from by
         simp only [smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]]
    rw [hsum',one_smul]
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : J,p j x*(ε/2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp j x).1]
      by_cases hz : p j x=0
      · rw [hz,zero_mul,zero_mul]
      · have hφ : φ x∈U j.1 := hρ j (subset_closure (show φ x∈Function.support (ρ j) from hz))
        apply mul_le_mul_of_nonneg_left _ (hp j x).1
        rw [← map_sub]
        exact ((P.pointIdeal x).fiberHom_norm_le _).trans (by
          have hh : dist (a (φ x)) (a j.1)<ε/2 := hφ
          simpa only [dist_eq_norm] using hh.le)
    _ = ε/2 := by rw [← Finset.sum_mul,hsum,one_mul]

def sample (a : C(I,A)) (φ : C(X,I)) : A :=
  Classical.choose (P.samplingFiber_mem_range a φ)

theorem sample_fiber (a : C(I,A)) (φ : C(X,I)) (x : X) :
    P.pointQuot x (P.sample a φ)=P.pointQuot x (a (φ x)) :=
  congrArg (fun q : P.FiberProduct => q x) (Classical.choose_spec (P.samplingFiber_mem_range a φ))

theorem continuous_sample (a : C(I,A)) (φ : C(X,I)) :
    Continuous (fun q : C(I,I) => P.sample a (q.comp φ)) := by
  apply Metric.continuous_iff.mpr
  intro q ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous a.continuous) _ (half_pos hε)
  refine ⟨δ,hδ,fun r hr => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (P.norm_le_of_pointQuot_norm_le _ (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  rw [map_sub,P.sample_fiber,P.sample_fiber,← map_sub]
  apply ((P.pointIdeal x).fiberHom_norm_le _).trans
  rw [← dist_eq_norm]
  exact (show dist (a (r (φ x))) (a (q (φ x))) < ε/2 from hd ((ContinuousMap.dist_apply_le_dist (φ x)).trans_lt hr)).le

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
