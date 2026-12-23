module

public import Bost.Criterion.Haar.Basis
public import Bost.Criterion.Haar.Inner

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  (V W : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "T" => tmul (𝕜 := 𝕜) B V.H

variable {ι κ : Type*} (b : HilbertBasis ι 𝕜 V.H) (p : ι)

omit [IsTopologicalGroup G] in
theorem unitary_rank (g : G) (x y : V.H) (a d : B) :
    multiplyUnitary V X g (tensorRank V X x y a d) =
      tensorRank V X x (V.U g⁻¹ y) a d := by
  apply Subtype.ext
  apply Subtype.ext
  change (M).rankOne ((T) x a) ((T) y d) * (unitaryAdj V X g).val =
    (M).rankOne ((T) x a) ((T) (V.U g⁻¹ y) d)
  rw [(M).rankOne_mul_adjointable,unitaryAdj_star]
  exact congrArg ((M).rankOne ((T) x a)) (unitary_tmul V X g⁻¹ y d)

omit [IsTopologicalGroup G] in
theorem tensorRank_at (a d : B) :
    (basisFamily V X b).includeEntry p p (a * star d) =
      tensorRank V X (b p) (b p) a d := by
  apply Subtype.ext
  apply Subtype.ext
  exact elementaryOp_rankOne V X (dir V b p) (dir V b p) a d

theorem twist_at (g : G) (a d : B) :
    (innerUntwisting V X).symm.transform g ((basisFamily V X b).includeEntry p p (a * star d)) =
      tensorRank V X (b p) (V.U g (b p)) a d := by
  have h := unitary_rank V X g⁻¹ (b p) (b p) a d
  rw [inv_inv] at h
  have hh := (congrArg (multiplyUnitary V X g⁻¹) (tensorRank_at V X b p a d)).trans h
  exact hh

omit [IsTopologicalGroup G] in
theorem extend_rank {Y Z : Type*} [NonUnitalNormedRing Y] [NormedSpace 𝕜 Y] [StarRing Y]
    [NonUnitalNormedRing Z] [NormedSpace 𝕜 Z] [StarRing Z]
    (l : B →L[𝕜] Y) (r : B →L[𝕜] Z) (f : Y →⋆ₙₐ[𝕜] Z) (hn : ∀ x, ‖f x‖ ≤ ‖x‖)
    (h : ∀ a d, f (l (a * star d)) = r (a * star d)) (a : B) : f (l a) = r a := by
  have hc : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => (hn x).trans_eq (one_mul _).symm
  refine closure_minimal (s := (Submodule.span 𝕜
    (Set.range fun z : B × B => z.1 * star z.2) : Set B)) ?_
    (isClosed_eq (hc.comp l.continuous) r.continuous)
    (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)
  intro x hx
  change f (l x) = r x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨z,t⟩,rfl⟩ := hx
    exact h z t
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul r x _ hx => simp only [map_smul,hx]

variable (c : HilbertBasis κ 𝕜 W.H) (q : κ)
  (f : EquivHom (stabilization V X) (stabilization W X))
  (i : V.H →ₗᵢ[𝕜] W.H) (hi : ∀ g x, i (V.U g x) = W.U g (i x))
  (hf : ∀ x y a d, f.toHom (tensorRank V X x y a d) = tensorRank W X (i x) (i y) a d)
  (hp : i (b p) = c q)

include hi hf hp in
theorem intertwine_entry (g : G) (a : B) :
    f.toHom ((innerUntwisting V X).symm.transform g
      ((basisFamily V X b).includeEntry p p a)) =
    (innerUntwisting W X).symm.transform g ((basisFamily W X c).includeEntry q q a) := by
  let l := ((innerUntwisting V X).symm.transform g).toLinearIsometry.toContinuousLinearMap.comp
    ((basisFamily V X b).includeEntry p p)
  let r := ((innerUntwisting W X).symm.transform g).toLinearIsometry.toContinuousLinearMap.comp
    ((basisFamily W X c).includeEntry q q)
  have ha (x y : B) : f.toHom (l (x * star y)) = r (x * star y) := by
    have h₂ := congrArg f.toHom (twist_at V X b p g x y)
    have h₃ := hf (b p) (V.U g (b p)) x y
    have h₄ := congrArg₂ (fun v w => tensorRank W X v w x y) hp
      ((hi g (b p)).trans (congrArg (W.U g) hp))
    have h₅ := h₂.trans (h₃.trans (h₄.trans (twist_at W X c q g x y).symm))
    exact h₅
  have h := extend_rank X l r f.toHom f.norm_le ha a
  exact h

end Bost.Criterion.Haar
