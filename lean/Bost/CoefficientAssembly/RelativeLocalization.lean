module

public import Bost.CoefficientAssembly.CrossedLocalizedCube
public import Bost.CoefficientAssembly.PositionedCube

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

open TopK GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {ι N : Type} [Fintype ι] [DecidableEq ι]

namespace CubePairPath

variable (P : CubePairPath (CrossedProduct α) ι N) (b : Proper.Simplex G)
  (l : C(N → I, ι → Proper.Simplex G))
  (hp : ∀ t x, (P.pos (t, x)).val ∈ crossedEndomorphisms α (l x))
  (hq : ∀ t x, (P.neg (t, x)).val ∈ crossedEndomorphisms α (l x))

def positionedFamily : C(I × (N → I), CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)) :=
  ⟨fun w => positionedPairDifference (l w.2) (P.pos w) (P.neg w) (hp w.1 w.2) (hq w.1 w.2),
    continuous_positionedPairDifference (l.continuous.comp continuous_snd)
      P.pos.continuous P.neg.continuous (fun w => hp w.1 w.2) (fun w => hq w.1 w.2)⟩

theorem positionedFamily_boundary (t : I) (x : N → I) (hx : x ∈ Cube.boundary N) :
    (P.positionedFamily l hp hq (t, x)).val.2 = reference _ ι := by
  change pairDifference (P.pos (t, x)) (P.neg (t, x)) = _
  rw [P.agree t x hx]
  exact Subtype.ext (difference_self (P.neg (t, x)).property)

def positionedAt (t : I) : CrossedCubes α b ι N :=
  positionedCube b ((P.positionedFamily l hp hq).comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩)
    (P.positionedFamily_boundary l hp hq t)

theorem positioned_homotopic : GenLoop.Homotopic (P.positionedAt b l hp hq 0) (P.positionedAt b l hp hq 1) :=
  post_hom (fun w => Quotient.mk _ (P.positionedFamily l hp hq w))
    (continuous_quotient_mk'.comp (P.positionedFamily l hp hq).continuous)
    (fun _ => rfl) (fun _ => rfl)
    (fun t x hx => crossedMk_eq_basepoint b _ (P.positionedFamily_boundary l hp hq t x hx))

end CubePairPath

namespace LocalizedCube

variable [BottData 𝕜] [NormOneClass A]
  {Z : Type*} [TopologicalSpace Z] {m : ℕ} {z : ι → EFin G}
  {q p : Z → Matrix ι ι (CrossedProduct α)} (h : CrossedLocalization α m z q p)
  (b : Proper.Simplex G) (z₀ : Z) (f : C(N → I, Z))
  (r : C(N → I, Fin (m + 1) → BR 𝕜))
  (hb : ∀ x ∈ Cube.boundary N, (q (f x) = q z₀ ∧ p (f x) = p z₀) ∨ ∃ k, 34 ≤ ‖r x k‖)
  (l : C(N → I, ι → Proper.Simplex G))
  (hq₁ : ∀ x, q (f x) ∈ crossedEndomorphisms α (l x))
  (hq₂ : ∀ x, q z₀ ∈ crossedEndomorphisms α (l x))
  (hp₁ : ∀ x, p (f x) ∈ crossedEndomorphisms α (l x))
  (hp₂ : ∀ x, p z₀ ∈ crossedEndomorphisms α (l x))
  (hid : ∀ x, q x * q x = q x)

def copiedPositions : C(N → I, Index 𝕜 ι (m + 1) → Proper.Simplex G) :=
  ⟨fun x i => l x (baseIndex (m + 1) i), continuous_pi fun i =>
    (continuous_apply (baseIndex (m + 1) i)).comp l.continuous⟩

include hq₁ hid in
theorem windows_control_pos (t : I) (x : N → I) :
    ((windows h z₀ f r hb hid).pos (t, x)).val ∈ crossedEndomorphisms α (copiedPositions (m := m) l x) :=
  (mem_crossedEndomorphisms _ _).2 (crossedMoveWindows_relative α
    ((mem_crossedEndomorphisms _ _).1 (hq₁ x)) z t (r x))

include hq₂ hid in
theorem windows_control_neg (t : I) (x : N → I) :
    ((windows h z₀ f r hb hid).neg (t, x)).val ∈ crossedEndomorphisms α (copiedPositions (m := m) l x) :=
  (mem_crossedEndomorphisms _ _).2 (crossedMoveWindows_relative α
    ((mem_crossedEndomorphisms _ _).1 (hq₂ x)) z t (r x))

include hq₁ hp₁ hid in
private theorem correction_control_pos (t : I) (x : N → I) :
    ((correction h z₀ f r hb hid).pos (t, x)).val ∈ crossedEndomorphisms α (copiedPositions (m := m) l x) :=
  (mem_crossedEndomorphisms _ _).2 (crossedCorrectionPath_relative α
    ((mem_crossedEndomorphisms _ _).1 (hq₁ x)) ((mem_crossedEndomorphisms _ _).1 (hp₁ x)) z t (r x))

include hq₂ hp₂ hid in
private theorem correction_control_neg (t : I) (x : N → I) :
    ((correction h z₀ f r hb hid).neg (t, x)).val ∈ crossedEndomorphisms α (copiedPositions (m := m) l x) :=
  (mem_crossedEndomorphisms _ _).2 (crossedCorrectionPath_relative α
    ((mem_crossedEndomorphisms _ _).1 (hq₂ x)) ((mem_crossedEndomorphisms _ _).1 (hp₂ x)) z t (r x))

def windowAt (t : I) : CrossedCubes α b (Index 𝕜 ι (m + 1)) N :=
  (windows h z₀ f r hb hid).positionedAt b (copiedPositions l)
    (windows_control_pos h z₀ f r hb l hq₁ hid) (windows_control_neg h z₀ f r hb l hq₂ hid) t

def relativeStart : CrossedCubes α b (Index 𝕜 ι (m + 1)) N :=
  windowAt h b z₀ f r hb l hq₁ hq₂ hid 0

private def correctionAt (t : I) : CrossedCubes α b (Index 𝕜 ι (m + 1)) N :=
  (correction h z₀ f r hb hid).positionedAt b (copiedPositions l)
    (correction_control_pos h z₀ f r hb l hq₁ hp₁ hid) (correction_control_neg h z₀ f r hb l hq₂ hp₂ hid) t

private theorem relativeFinish (hz : ∀ i, (z i).val.support.ncard ≤ m) :
    GenLoop.Homotopic (correctionAt h b z₀ f r hb l hq₁ hq₂ hp₁ hp₂ hid 1) (positioned h b z₀ f r hb hz) := by
  let H := correction h z₀ f r hb hid
  let y := copiedPositions (𝕜 := 𝕜) (m := m) l
  let c₁ := correction_control_pos h z₀ f r hb l hq₁ hp₁ hid
  let c₂ := correction_control_neg h z₀ f r hb l hq₂ hp₂ hid
  let S := fun x : N → I =>
    positionedPairDifference (finalSimplexLab m z (r x)) (localIdem h (f x) (r x))
      (localIdem h z₀ (r x))
      ((mem_crossedEndomorphisms _ _).2 (h.simplex_positions α (f x) (r x)))
      ((mem_crossedEndomorphisms _ _).2 (h.simplex_positions α z₀ (r x)))
  have hIdem : Continuous (fun w : Z × (Fin (m+1) → BR 𝕜) => localIdem h w.1 w.2) :=
    h.continuous_projection.subtype_mk _
  have hcS : Continuous S := continuous_positionedPairDifference
    (continuous_pi fun i => (continuous_finalSimplexLab m z hz i).comp r.continuous)
    (hIdem.comp (f.continuous.prodMk r.continuous))
    (hIdem.comp (continuous_const.prodMk r.continuous)) _ _
  let A₁ := (H.positionedFamily y c₁ c₂).comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have hmat (x : N → I) : (A₁ x).val.2 = (S x).val.2 := by
    apply Subtype.ext
    change difference (crossedCorrectionPath α z (q (f x)) (p (f x)) 1 (r x))
      (crossedCorrectionPath α z (q z₀) (p z₀) 1 (r x)) =
      difference (crossedProjection α z (p (f x)) (r x)) (crossedProjection α z (p z₀) (r x))
    exact congrArg₂ difference (h.finish (f x) (r x)) (h.finish z₀ (r x))
  have hb₁ (x) (hx : x ∈ Cube.boundary N) : (A₁ x).val.2 = reference _ _ :=
    H.positionedFamily_boundary y c₁ c₂ 1 x hx
  have hb₂ (x) (hx : x ∈ Cube.boundary N) : (S x).val.2 = reference _ _ := (hmat x).symm.trans (hb₁ x hx)
  exact positionedCube_homotopic_of_matrix_eq b A₁ ⟨S, hcS⟩ hb₁ hb₂ hmat

private theorem windowHomotopy :
    GenLoop.Homotopic (relativeStart h b z₀ f r hb l hq₁ hq₂ hid)
      (windowAt h b z₀ f r hb l hq₁ hq₂ hid 1) :=
  (windows h z₀ f r hb hid).positioned_homotopic b (copiedPositions l)
    (windows_control_pos h z₀ f r hb l hq₁ hid) (windows_control_neg h z₀ f r hb l hq₂ hid)

private theorem correctionHomotopy :
    GenLoop.Homotopic (correctionAt h b z₀ f r hb l hq₁ hq₂ hp₁ hp₂ hid 0)
      (correctionAt h b z₀ f r hb l hq₁ hq₂ hp₁ hp₂ hid 1) :=
  (correction h z₀ f r hb hid).positioned_homotopic b (copiedPositions l)
    (correction_control_pos h z₀ f r hb l hq₁ hp₁ hid) (correction_control_neg h z₀ f r hb l hq₂ hp₂ hid)

private theorem windowJoin : GenLoop.Homotopic (windowAt h b z₀ f r hb l hq₁ hq₂ hid 1)
    (correctionAt h b z₀ f r hb l hq₁ hq₂ hp₁ hp₂ hid 0) := by
  let W := windows h z₀ f r hb hid
  let H := correction h z₀ f r hb hid
  let y := copiedPositions (𝕜 := 𝕜) (m := m) l
  let w₁ := windows_control_pos h z₀ f r hb l hq₁ hid
  let w₂ := windows_control_neg h z₀ f r hb l hq₂ hid
  let c₁ := correction_control_pos h z₀ f r hb l hq₁ hp₁ hid
  let c₂ := correction_control_neg h z₀ f r hb l hq₂ hp₂ hid
  let U := (W.positionedFamily y w₁ w₂).comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  let V := (H.positionedFamily y c₁ c₂).comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩
  have hbU (x : N → I) (hx : x ∈ Cube.boundary N) : (U x).val.2 = reference _ _ :=
    W.positionedFamily_boundary y w₁ w₂ 1 x hx
  have hbV (x : N → I) (hx : x ∈ Cube.boundary N) : (V x).val.2 = reference _ _ :=
    H.positionedFamily_boundary y c₁ c₂ 0 x hx
  have hm (x : N → I) : (U x).val.2 = (V x).val.2 := by
    apply Subtype.ext
    change difference (crossedMoveWindows α z (q (f x)) 1 (r x))
      (crossedMoveWindows α z (q z₀) 1 (r x)) =
      difference (crossedCorrectionPath α z (q (f x)) (p (f x)) 0 (r x))
        (crossedCorrectionPath α z (q z₀) (p z₀) 0 (r x))
    exact congrArg₂ difference (h.join (f x) (r x)).symm (h.join z₀ (r x)).symm
  exact positionedCube_homotopic_of_matrix_eq b U V hbU hbV hm

include hp₁ hp₂ in
theorem relativeStart_homotopic (hz : ∀ i, (z i).val.support.ncard ≤ m) :
    GenLoop.Homotopic (relativeStart h b z₀ f r hb l hq₁ hq₂ hid) (positioned h b z₀ f r hb hz) := by
  have hc := correctionHomotopy h b z₀ f r hb l hq₁ hq₂ hp₁ hp₂ hid
  have hf := relativeFinish h b z₀ f r hb l hq₁ hq₂ hp₁ hp₂ hid hz
  have hw := windowHomotopy h b z₀ f r hb l hq₁ hq₂ hid
  have hj := windowJoin h b z₀ f r hb l hq₁ hq₂ hp₁ hp₂ hid
  exact hw.trans (hj.trans (hc.trans hf))

variable (F : C(I × (N → I), Z))
  (hF : ∀ t x, x ∈ Cube.boundary N →
    (q (F (t, x)) = q z₀ ∧ p (F (t, x)) = p z₀) ∨ ∃ k, 34 ≤ ‖r x k‖)

theorem positioned_nullhomotopic (hz : ∀ i, (z i).val.support.ncard ≤ m)
    (h₁ : ∀ x, p (F (1, x)) = p z₀) :
    GenLoop.Homotopic
      (positioned h b z₀ (F.comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩)
        r (hF 0) hz) GenLoop.const := by
  let H (w : I × (N → I)) :=
    positionedPairDifference (finalSimplexLab m z (r w.2)) (localIdem h (F w) (r w.2))
      (localIdem h z₀ (r w.2))
      ((mem_crossedEndomorphisms _ _).2 (h.simplex_positions α (F w) (r w.2)))
      ((mem_crossedEndomorphisms _ _).2 (h.simplex_positions α z₀ (r w.2)))
  have hIdem : Continuous (fun w : Z × (Fin (m+1) → BR 𝕜) => localIdem h w.1 w.2) :=
    h.continuous_projection.subtype_mk _
  have hcr : Continuous (fun w : I × (N → I) => r w.2) := r.continuous.comp continuous_snd
  have hH : Continuous H := continuous_positionedPairDifference
    (continuous_pi fun i => (continuous_finalSimplexLab m z hz i).comp hcr)
    (hIdem.comp (F.continuous.prodMk hcr)) (hIdem.comp (continuous_const.prodMk hcr)) _ _
  have hbH (t : I) (x : N → I)
      (hx : p (F (t, x)) = p z₀ ∨ ∃ k, 34 ≤ ‖r x k‖) :
      (H (t,x)).val.2 = reference _ _ := by
    change pairDifference (localIdem h (F (t,x)) (r x)) (localIdem h z₀ (r x)) = _
    have he : localIdem h (F (t,x)) (r x) = localIdem h z₀ (r x) := by
      rcases hx with hh | ⟨k, hk⟩
      · exact Subtype.ext (congrArg (fun p' => crossedProjection α z p' (r x)) hh)
      · exact Subtype.ext (crossedProjection_eq_of_large α z (p (F (t,x))) (p z₀) (r x) k hk)
    rw [he]
    exact Subtype.ext (difference_self (localIdem h z₀ (r x)).property)
  refine post_hom (fun w => Quotient.mk _ (H w)) (continuous_quotient_mk'.comp hH) (fun _ => rfl) ?_ ?_
  · intro x
    exact crossedMk_eq_basepoint b _ (hbH 1 x (.inl (h₁ x)))
  · intro t x hx
    exact crossedMk_eq_basepoint b _ (hbH t x ((hF t x hx).imp And.right id))

end LocalizedCube

end Bost.CoefficientAssembly
