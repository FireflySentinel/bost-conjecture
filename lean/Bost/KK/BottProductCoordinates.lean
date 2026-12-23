module

public import Bost.KK.BottCycleEssential
public import Bost.Criterion.Universal.HilbertTensorCorner
public import Bost.KK.BottCube
public import Bost.KK.BottClifford

@[expose] public noncomputable section

open ContinuousLinearMap Set TopologicalSpace
open scoped ZeroAtInfty InnerProductSpace BoundedContinuousFunction

namespace Bost.KK.BottProduct

open Analytic Statement Criterion.Universal Suspension BottClifford

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)


local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 Spin
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb M H
local notation "B" => C₀(openCube 8,A)
local notation "W" => C₀(openCube 8,HilbertModule.V L)
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

def coord (i : Spin) : (L).V →L[𝕜] A :=
  HilbertTensor.annihilate (selfEquivariantModule X.alg.action) (BottCycle.spinorSpace 𝕜 G)
    (EuclideanSpace.basisFun Spin 𝕜 i) ((EuclideanSpace.basisFun Spin 𝕜).orthonormal.1 i)

theorem coord_tmul (i : Spin) (w : H) (a : A) :
    coord X i (HilbertTensor.tmul M H w a) = w i • a := by
  rw [coord,HilbertTensor.annihilate_tmul,EuclideanSpace.basisFun_inner]

def sectionCoord (i : Spin) : W →L[𝕜] B := constField (coord X i)

theorem sectionCoord_apply (i : Spin) (e : W) (t : openCube 8) :
    sectionCoord X i e t = coord X i (e t) := rfl

theorem sectionCoord_weighted (i : Spin) (f : C₀(openCube 8,𝕜)) (w : H) (a : A) :
    sectionCoord X i (weighted f (HilbertTensor.tmul M H w a)) =
      weighted f (w i • a) := by
  ext t
  simp only [sectionCoord_apply,weighted_apply,map_smul]
  rw [coord_tmul X i w a]

theorem sum_coord_create (x : (L).V) :
    ∑ i : Spin, HilbertTensor.tmul M H (EuclideanSpace.basisFun Spin 𝕜 i) (coord X i x) = x := by
  have he : ∑ i : Spin, (HilbertTensor.tmul M H (EuclideanSpace.basisFun Spin 𝕜 i)).comp (coord X i) = 1 := by
    apply HilbertTensor.ext_tmul M H
    intro w a
    simp only [sum_apply,comp_apply,one_apply_eq_self]
    change ∑ i : Spin, HilbertTensor.tmul M H (EuclideanSpace.basisFun Spin 𝕜 i)
      (coord X i (HilbertTensor.tmul M H w a)) = HilbertTensor.tmul M H w a
    have hp : ∑ i : Spin, w i • EuclideanSpace.basisFun Spin 𝕜 i = w := by
      simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun Spin 𝕜).sum_repr w
    calc
      _ = ∑ i : Spin, HilbertTensor.tmul M H (w i • EuclideanSpace.basisFun Spin 𝕜 i) a := by
        apply Finset.sum_congr rfl
        intro i _
        rw [coord_tmul X i w a,map_smul,map_smul,smul_apply]
      _ = _ := by rw [← sum_apply,← map_sum,hp]
  have h := congrArg (fun T : (L).V →L[𝕜] (L).V => T x) he
  simpa only [sum_apply,comp_apply,one_apply_eq_self] using h

theorem inner_coord (x y : (L).V) :
    (L).inner x y = ∑ i : Spin, star (coord X i x) * coord X i y := by
  calc
    _ = (L).inner (∑ i : Spin, HilbertTensor.tmul M H (EuclideanSpace.basisFun Spin 𝕜 i) (coord X i x)) y := by rw [sum_coord_create]
    _ = _ := by
      rw [← (L).inner_star,show (L).inner y (∑ i : Spin, HilbertTensor.tmul M H (EuclideanSpace.basisFun Spin 𝕜 i) (coord X i x)) =
        (L).innerCLM y (∑ i : Spin, HilbertTensor.tmul M H (EuclideanSpace.basisFun Spin 𝕜 i) (coord X i x)) from rfl,map_sum,star_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (L).innerCLM y _ = (L).inner y _ from rfl,(L).inner_star]
      exact HilbertTensor.create_adjoint (selfEquivariantModule X.alg.action) (BottCycle.spinorSpace 𝕜 G)
        (EuclideanSpace.basisFun Spin 𝕜 i) ((EuclideanSpace.basisFun Spin 𝕜).orthonormal.1 i)
        (coord X i x) y

theorem section_inner_coord (x y : W) :
    inner0 L (openCube 8) x y = ∑ i : Spin, star (sectionCoord X i x) * sectionCoord X i y := by
  ext t
  let E : B →+ A := {toFun := fun f => f t, map_zero' := rfl, map_add' _ _ := rfl}
  change (L).inner (x t) (y t) = E (∑ i : Spin, star (sectionCoord X i x) * sectionCoord X i y)
  rw [map_sum]
  exact inner_coord X (x t) (y t)


theorem section_induction (p : W → Prop) (hp : IsClosed {e | p e})
    (h0 : p 0) (ha : ∀ e e', p e → p e' → p (e+e')) (hs : ∀ (c : 𝕜) e, p e → p (c • e))
    (he : ∀ (f : C₀(openCube 8,𝕜)) (w : H) (a : A), p (weighted f (HilbertTensor.tmul M H w a))) :
    ∀ e, p e := by
  let K := Submodule.span 𝕜 (range fun q : H × A => HilbertTensor.tmul M H q.1 q.2)
  have hd : Dense (K : Set (L).V) := HilbertTensor.dense_span_tmul M H
  let S := Submodule.span 𝕜 {e : W | ∃ w ∈ (K : Set (L).V), ∃ (g h : C₀(openCube 8,𝕜)),
    weighted (g * star h) w = e}
  have hS : Dense (S : Set W) := dense_weighted hd
  intro e
  apply closure_minimal (s := (S : Set W)) _ hp (hS e)
  intro e' h
  induction h using Submodule.span_induction with
  | mem e' h =>
    obtain ⟨w,hw,g,h,rfl⟩ := h
    change p (BottCycle.weightedCLM X (g*star h) w)
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨w,a⟩,rfl⟩ := hw
      exact he _ _ _
    | zero => rw [map_zero]; exact h0
    | add x y _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
    | smul c x _ hx => rw [map_smul]; exact hs _ _ hx
  | zero => exact h0
  | add x y _ _ hx hy => exact ha _ _ hx hy
  | smul c x _ hx => exact hs _ _ hx

end Bost.KK.BottProduct
