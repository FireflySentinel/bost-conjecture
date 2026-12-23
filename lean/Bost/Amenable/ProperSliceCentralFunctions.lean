module

public import Bost.Amenable.ProperSliceCentralIdeal
public import Bost.Analytic.C0OpenClosed
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {X : Type*} [TopologicalSpace X]

def boundedC0RealMul (φ : X → ℝ) (hφ : Continuous φ) (M : ℝ) (hM : ∀ x, |φ x| ≤ M)
    (f : C₀(X,ℂ)) : C₀(X,ℂ) where
  toFun x := φ x • f x
  continuous_toFun := hφ.smul f.continuous
  zero_at_infty' := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hf := (ZeroAtInftyContinuousMapClass.zero_at_infty f).norm
    rw [norm_zero] at hf
    have hh := hf.const_mul M
    rw [mul_zero] at hh
    exact squeeze_zero (fun x => norm_nonneg _) (fun x => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)) hh

theorem dense_compactC0 [T2Space X] [LocallyCompactSpace X] : Dense {f : C₀(X,ℂ) | HasCompactSupport f} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K := {x : X | ε/2≤‖f x‖}
  have hK : IsCompact K := Bost.Analytic.isCompact_c0_superlevel f (half_pos hε)
  obtain ⟨φ,hφK,_,hφc,hφI⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hφb (x : X) : |φ x|≤1 := by rw [abs_of_nonneg (hφI x).1]; exact (hφI x).2
  let g := boundedC0RealMul φ φ.continuous 1 hφb f
  have hgc : HasCompactSupport g := hφc.mono fun x hx hz => hx (by change φ x • f x=0; rw [hz,zero_smul])
  refine ⟨g,hgc,?_⟩
  rw [dist_eq_norm]
  have h : ‖f-g‖≤ε/2 := by
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    change ‖f x-φ x • f x‖≤ε/2
    by_cases hx : x∈K
    · rw [show φ x=1 from hφK hx,one_smul,sub_self,norm_zero]
      exact (half_pos hε).le
    · rw [show f x-φ x • f x=(1-φ x) • f x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hφI x).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hφI x).1])).trans (lt_of_not_ge hx).le
  exact h.trans_lt (half_lt_self hε)

namespace ProperSupportedObject

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
local notation "A" => P.obj.alg.carrier
local notation "X₀" => P.space

theorem fiber_center_norm_le (S : Set X₀) (hS : IsClosed S) (f : C₀(X₀,ℂ)) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ x ∈ S, ‖f x‖ < ε) : ‖(P.sliceIdeal S).fiberHom (P.centerHom f)‖ ≤ ε := by
  let K := {x : X₀ | ε ≤ ‖f x‖}
  have hK : IsCompact K := Bost.Analytic.isCompact_c0_superlevel f hε
  have hd : Disjoint K S := disjoint_left.mpr fun x hx hxs => (not_lt.mpr hx) (hf x hxs)
  obtain ⟨φ,hφK,hφS,hφ,hφI⟩ := exists_continuous_one_zero_of_isCompact hK hS hd
  have hφb (x : X₀) : |φ x|≤1 := (abs_of_nonneg (hφI x).1).le.trans (hφI x).2
  let g := boundedC0RealMul φ φ.continuous 1 hφb f
  have hg (x : X₀) (hx : x∈S) : g x=0 := by
    change φ x • f x=0
    rw [show φ x=0 from hφS hx,zero_smul]
  have he : (P.sliceIdeal S).fiberHom (P.centerHom g)=0 := P.sliceIdeal_center_zero S g hg
  have hq : (P.sliceIdeal S).fiberHom (P.centerHom (f-g))=(P.sliceIdeal S).fiberHom (P.centerHom f) := by rw [map_sub,map_sub,he,sub_zero]
  rw [← hq]
  refine ((P.sliceIdeal S).fiberHom_norm_le _).trans ((NonUnitalStarAlgHom.norm_apply_le P.centerHom _).trans ?_)
  apply (BoundedContinuousFunction.norm_le hε.le).mpr
  intro x
  change ‖f x - φ x • f x‖ ≤ ε
  by_cases hx : x ∈ K
  · rw [show φ x=1 from hφK hx,one_smul,sub_self,norm_zero]
    exact hε.le
  · rw [show f x-φ x • f x=(1-φ x) • f x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hφI x).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hφI x).1])).trans (lt_of_not_ge hx).le

end ProperSupportedObject
end Bost.Amenable.HigsonKasparov
