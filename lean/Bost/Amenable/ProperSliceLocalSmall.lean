module

public import Bost.Amenable.ProperSliceCentralFunctions
public import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
local notation "A" => P.obj.alg.carrier
local notation "U" => Unitization ℂ A
local notation "X" => P.space

theorem centerUnit_norm_le (f : C₀(X,ℂ)) : ‖P.centerUnit f‖ ≤ ‖f‖ := by
  unfold centerUnit
  rw [Unitization.norm_inr]
  exact NonUnitalStarAlgHom.norm_apply_le P.centerHom f

theorem centerUnit_mul (f g : C₀(X,ℂ)) : P.centerUnit (f*g)=P.centerUnit f*P.centerUnit g := by
  unfold centerUnit
  rw [map_mul,Unitization.inr_mul]

theorem centerUnit_add (f g : C₀(X,ℂ)) : P.centerUnit (f+g)=P.centerUnit f+P.centerUnit g := by
  unfold centerUnit
  rw [map_add,Unitization.inr_add]

theorem centerUnit_star (f : C₀(X,ℂ)) : P.centerUnit (star f)=star (P.centerUnit f) := by
  unfold centerUnit
  rw [map_star,Unitization.inr_star]

def LocalSmallAt (a : U) (x : X) : Prop :=
  ∀ ε > 0, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
    ∀ h : C₀(X,ℂ), (∀ y ∉ O, h y=0) → ‖h‖≤1 → ‖P.centerUnit h*a‖≤ε

theorem sliceSpan_localSmallAt (S : Set X) {x : X} (hx : x∈S) {a : U} (ha : a∈P.sliceSpan S) : P.LocalSmallAt a x := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f,hf,b,rfl⟩ := ha
    intro ε hε
    let η := ε/(‖b‖+1)
    have hη : 0 < η := div_pos hε (by positivity)
    let O := {y : X | ‖f y‖ < η}
    refine ⟨O,isOpen_lt f.continuous.norm continuous_const,by change ‖f x‖ < η; rw [hf x hx,norm_zero]; exact hη,?_⟩
    intro h hh hnorm
    have hhf : ‖h*f‖ ≤ η := by
      apply (BoundedContinuousFunction.norm_le hη.le).mpr
      intro y
      change ‖h y * f y‖ ≤ η
      by_cases hy : y∈O
      · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((h.toBCF.norm_coe_le_norm y).trans hnorm) (norm_nonneg _)).trans (by simpa only [one_mul] using hy.le))
      · rw [hh y hy,zero_mul,norm_zero]
        exact hη.le
    rw [← mul_assoc,← P.centerUnit_mul]
    calc
      _ ≤ ‖P.centerUnit (h*f)‖*‖b‖ := norm_mul_le _ _
      _ ≤ η*‖b‖ := mul_le_mul_of_nonneg_right ((P.centerUnit_norm_le _).trans hhf) (norm_nonneg _)
      _ ≤ ε := by
        dsimp [η]
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
        nlinarith
  | zero =>
    intro ε hε
    exact ⟨univ,isOpen_univ,mem_univ x,fun h _ _ => by rw [mul_zero,norm_zero]; exact hε.le⟩
  | add a b ha hb h₁ h₂ =>
    intro ε hε
    obtain ⟨O,hO,hxO,hOa⟩ := h₁ (ε/2) (half_pos hε)
    obtain ⟨V,hV,hxV,hVb⟩ := h₂ (ε/2) (half_pos hε)
    refine ⟨O∩V,hO.inter hV,⟨hxO,hxV⟩,fun h hh hn => ?_⟩
    rw [mul_add]
    exact (norm_add_le _ _).trans ((add_le_add (hOa h (fun y hy => hh y (fun h => hy h.1)) hn)
      (hVb h (fun y hy => hh y (fun h => hy h.2)) hn)).trans_eq (by ring))
  | smul r a ha h =>
    intro ε hε
    let η := ε/(‖r‖+1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨O,hO,hxO,hOa⟩ := h η hη
    refine ⟨O,hO,hxO,fun f hf hn => ?_⟩
    rw [mul_smul_comm,norm_smul]
    calc
      _ ≤ ‖r‖*η := mul_le_mul_of_nonneg_left (hOa f hf hn) (norm_nonneg _)
      _ ≤ ε := by
        dsimp [η]
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        nlinarith

theorem sliceClosure_localSmallAt (S : Set X) {x : X} (hx : x∈S) {a : U} (ha : a∈P.sliceClosure S) : P.LocalSmallAt a x := by
  intro ε hε
  obtain ⟨b,hb,hab⟩ := Metric.mem_closure_iff.mp ha (ε/2) (half_pos hε)
  obtain ⟨O,hO,hxO,hOb⟩ := P.sliceSpan_localSmallAt S hx hb (ε/2) (half_pos hε)
  refine ⟨O,hO,hxO,fun h hh hn => ?_⟩
  have hdiff : ‖a-b‖ < ε/2 := by simpa only [dist_eq_norm,norm_sub_rev] using hab
  have hc : ‖P.centerUnit h‖≤1 := (P.centerUnit_norm_le h).trans hn
  calc
    ‖P.centerUnit h*a‖ = ‖P.centerUnit h*(a-b)+P.centerUnit h*b‖ := by congr 1; rw [mul_sub,sub_add_cancel]
    _ ≤ ‖P.centerUnit h*(a-b)‖+‖P.centerUnit h*b‖ := norm_add_le _ _
    _ ≤ ε/2+ε/2 := add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc).trans hdiff.le)) (hOb h hh hn)
    _ = ε := by ring

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
