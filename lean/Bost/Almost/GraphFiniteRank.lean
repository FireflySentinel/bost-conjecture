module

public import Bost.Almost.GraphPair
public import Bost.LocallyCompact.HaarBanachOperator
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair ContinuousLinearMap

namespace Bost.Lafforgue

section Dual

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (P : Y →L[ℂ] X →L[ℂ] ℂ)
  (D : Submodule ℂ (X × X))

omit [CompleteSpace X] in
theorem graph_first_injective (h : ∀ u : X, (0,u) ∈ D → u = 0) :
    Function.Injective (fun x : D => x.val.1) := by
  intro x y hxy
  apply Subtype.ext
  refine Prod.ext hxy (sub_eq_zero.mp ?_)
  apply h
  change x.val.1 = y.val.1 at hxy
  have hx := D.sub_mem x.property y.property
  change (x.val.1-y.val.1,x.val.2-y.val.2) ∈ D at hx
  rwa [hxy,sub_self] at hx

omit [CompleteSpace X] [CompleteSpace Y] in
theorem graphDual_separates {hD : IsClosed (D : Set (X × X))}
    (hV : ∀ u : X, (0,u) ∈ D → u = 0)
    (hP : Function.Surjective P) (x : X) (hx : ∀ y : pairingDualGraph P D, P y.val.1 x = 0) : x = 0 := by
  by_contra h
  let : IsClosed (D : Set (X × X)) := hD
  have hz : (D.mkQL (0,x) : (X × X) ⧸ D) ≠ 0 := by
    intro he
    exact h (hV x ((Submodule.Quotient.mk_eq_zero D).mp he))
  obtain ⟨ℓ, hℓ, hn⟩ := exists_dual_vector ℂ (D.mkQL (0,x)) (norm_ne_zero_iff.mpr hz)
  let f := ℓ.comp D.mkQL
  obtain ⟨a,ha⟩ := hP (f.comp (ContinuousLinearMap.inr ℂ X X))
  obtain ⟨b,hb⟩ := hP (-f.comp (ContinuousLinearMap.inl ℂ X X))
  have hab : (a,b) ∈ pairingDualGraph P D := by
    intro w hw
    change P b w.1 = P a w.2
    rw [ha,hb,neg_apply,comp_apply,comp_apply]
    change -f (w.1,0) = f (0,w.2)
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← map_add]
    rw [show ((w.1,0) : X × X) + (0,w.2) = w from Prod.ext (add_zero _) (zero_add _)]
    change f w = 0
    change ℓ (D.mkQL w) = 0
    change ℓ (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero D).2 hw,map_zero]
  have he := hx ⟨(a,b),hab⟩
  change P a x = 0 at he
  rw [ha,comp_apply] at he
  change ℓ (D.mkQL (0,x)) = 0 at he
  rw [hn] at he
  exact hz (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp he))

omit [CompleteSpace X] [CompleteSpace Y] in
theorem graphDual_vertical_zero (hP : Function.Injective P)
    (hD : DenseRange (fun x : D => x.val.1)) (y : Y) (hy : (0,y) ∈ pairingDualGraph P D) : y = 0 := by
  apply hP
  apply ContinuousLinearMap.ext
  intro x
  have hzero : ∀ z : D, P y z.val.1 = 0 := by
    intro z
    have h := hy z.val z.property
    change P y z.val.1 = P 0 z.val.2 at h
    rwa [map_zero,zero_apply] at h
  have h : P y x = 0 := hD.induction_on x (isClosed_eq (P y).continuous continuous_const) hzero
  rw [map_zero,zero_apply]
  exact h

end Dual

section Rank

variable (E : BanachPair ℂ ℂ)
  (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
  (hsepR : ∀ x : E.Right, (∀ y : E.Left, E.pairing y x = 0) → x = 0)
  (hsepL : ∀ y : E.Left, (∀ x : E.Right, E.pairing y x = 0) → y = 0)

include hR hsepR hsepL in
theorem finiteRank_pair_compact (T : E.Operator) (hT : E.IsModuleOperator T)
    [FiniteDimensional ℂ (LinearMap.range T.2.toLinearMap)] : T ∈ E.compactOperators := by
  classical
  let W := LinearMap.range T.2.toLinearMap
  let P : E.Left →ₗ[ℂ] W →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun y w => E.pairing y w.val)
    (fun y z w => by simp [map_add]) (fun c y w => by simp [map_smul])
    (fun y w z => by simp [map_add]) (fun c y w => by simp [map_smul])
  have hP : Function.Surjective P := by
    apply LinearMap.flip_injective_iff₂.mp
    apply (injective_iff_map_eq_zero _).2
    intro w hw
    apply Subtype.ext
    exact hsepR w.val fun y => congrFun (congrArg (fun f : E.Left →ₗ[ℂ] ℂ => (f : E.Left → ℂ)) hw) y
  let b := Module.finBasis ℂ W
  choose a ha using fun i => hP (b.coord i)
  let U := ∑ i, E.rankOne (b i).val (T.1 (a i))
  have hU : U ∈ E.compactOperators := E.compactOperators.sum_mem fun i _ => E.rankOne_mem_compact _ _
  have hRight : U.2 = T.2 := by
    apply ContinuousLinearMap.ext
    intro x
    let v : W := ⟨T.2 x,⟨x,rfl⟩⟩
    change (∑ i, E.rankOne (b i).val (T.1 (a i))).2 x = v.val
    simp only [Prod.snd_sum, sum_apply, E.rankOne_right, hR,hT.pairing]
    have hcoord (i : Fin (Module.finrank ℂ W)) : E.pairing (a i) (T.2 x) = b.coord i v :=
      congrFun (congrArg (fun f : W →ₗ[ℂ] ℂ => (f : W → ℂ)) (ha i)) v
    simp only [hcoord]
    simpa only [Module.Basis.coord_apply,Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr v)
  have hLeft : U.1 = T.1 := by
    apply ContinuousLinearMap.ext
    intro y
    apply sub_eq_zero.mp
    apply hsepL
    intro x
    have hUmod := E.compact_isModuleOperator hU
    rw [map_sub,sub_apply,hUmod.pairing,hT.pairing,hRight,sub_self]
  exact (Prod.ext hLeft hRight) ▸ hU

end Rank

end Bost.Lafforgue
