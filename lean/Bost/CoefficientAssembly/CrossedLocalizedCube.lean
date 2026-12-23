module

public import Bost.CoefficientAssembly.CrossedSurjectivity
public import Bost.CoefficientAssembly.PairBott
public import Bost.Graded.Localization.Crossed

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

open TopK GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] [NormOneClass A]
  {α : IsometricAction 𝕜 G A} {ι N : Type} [Fintype ι] [DecidableEq ι]

def positionedPairDifference {X : Type*} [MulAction G X] [TopologicalSpace X]
    (y : ι → X) (p q : Idempotent (CrossedProduct α) ι)
    (hp : p.val ∈ crossedEndomorphisms α y) (hq : q.val ∈ crossedEndomorphisms α y) :
    CrossedPositioned α X (ι ⊕ ι) := by
  refine ⟨(Sum.elim y y, pairDifference p q), ?_⟩
  change Ctrl (Sum.elim y y) (onMatrix (continuousDiagonal α) (difference p.val q.val))
  rw [onDifference]
  exact difference_controlled hp hq

omit [BottData 𝕜] [NormOneClass A] in
theorem continuous_positionedPairDifference {X Z : Type*} [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace Z] {y : Z → ι → X} {p q : Z → Idempotent (CrossedProduct α) ι}
    (hy : Continuous y) (hp : Continuous p) (hq : Continuous q)
    (hpc : ∀ z, (p z).val ∈ crossedEndomorphisms α (y z))
    (hqc : ∀ z, (q z).val ∈ crossedEndomorphisms α (y z)) :
    Continuous fun z => positionedPairDifference (y z) (p z) (q z) (hpc z) (hqc z) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    rintro (i | i) <;> exact (continuous_apply i).comp hy
  · exact (continuous_difference hp.subtype_val hq.subtype_val).subtype_mk _

section Pair

variable {R : Type*} [NormedRing R]

structure CubePairPath (R : Type*) [NormedRing R] (ι N : Type) [Fintype ι] where
  pos : C(I × (N → I), Idempotent R ι)
  neg : C(I × (N → I), Idempotent R ι)
  agree : ∀ t x, x ∈ Cube.boundary N → pos (t, x) = neg (t, x)

def CubePairPath.cube (P : CubePairPath R ι N) (t : I) : TopK.Cubes R ι N :=
  TopK.pairDifferenceCube (P.pos.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩)
    (P.neg.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩) (P.agree t)

@[simp] theorem CubePairPath.cube_apply (P : CubePairPath R ι N) (t : I) (x : N → I) :
    P.cube t x = pairDifference (P.pos (t, x)) (P.neg (t, x)) := rfl

theorem CubePairPath.homotopic (P : CubePairPath R ι N) :
    GenLoop.Homotopic (P.cube 0) (P.cube 1) := by
  refine post_hom (fun w => pairDifference (P.pos w) (P.neg w))
    ((continuous_difference P.pos.continuous.subtype_val P.neg.continuous.subtype_val).subtype_mk _)
    (fun _ => rfl) (fun _ => rfl) ?_
  intro t x hx
  rw [P.agree t x hx]
  exact Subtype.ext (difference_self (P.neg (t, x)).property)

end Pair

namespace LocalizedCube

variable {Z : Type*} [TopologicalSpace Z] {m : ℕ} {z : ι → EFin G}
  {q p : Z → Matrix ι ι (CrossedProduct α)} (h : CrossedLocalization α m z q p)
  (b : Proper.Simplex G) (z₀ : Z) (f : C((N → I), Z))
  (r : C((N → I), Fin (m + 1) → BR 𝕜))
  (hb : ∀ x ∈ Cube.boundary N, (q (f x) = q z₀ ∧ p (f x) = p z₀) ∨ ∃ k, 34 ≤ ‖r x k‖)

def localIdem (x : Z) (s : Fin (m + 1) → BR 𝕜) :
    Idempotent (CrossedProduct α) (Index 𝕜 ι (m + 1)) :=
  ⟨crossedProjection α z (p x) s, h.idempotent x s⟩

theorem continuous_localIdem :
    Continuous fun w : Z × (Fin (m + 1) → BR 𝕜) => localIdem h w.1 w.2 :=
  h.continuous_projection.subtype_mk _

def positioned (hz : ∀ i, (z i).val.support.ncard ≤ m) :
    CrossedCubes α b (Index 𝕜 ι (m + 1)) N := by
  let F := fun x : N → I =>
    positionedPairDifference (finalSimplexLab m z (r x)) (localIdem h (f x) (r x))
      (localIdem h z₀ (r x))
      ((mem_crossedEndomorphisms _ _).mpr (CrossedLocalization.simplex_positions α h (f x) (r x)))
      ((mem_crossedEndomorphisms _ _).mpr (CrossedLocalization.simplex_positions α h z₀ (r x)))
  have hF : Continuous F := continuous_positionedPairDifference
    (continuous_pi fun i => (continuous_finalSimplexLab m z hz i).comp r.continuous)
    ((continuous_localIdem h).comp (f.continuous.prodMk r.continuous))
    ((continuous_localIdem h).comp (continuous_const.prodMk r.continuous)) _ _
  refine ⟨⟨fun x => Quotient.mk _ (F x), continuous_quotient_mk'.comp hF⟩, ?_⟩
  intro x hx
  apply crossedMk_eq_basepoint
  change pairDifference (localIdem h (f x) (r x)) (localIdem h z₀ (r x)) = _
  have he : localIdem h (f x) (r x) = localIdem h z₀ (r x) := by
    rcases hb x hx with hh | ⟨k, hk⟩
    · exact Subtype.ext (congrArg (fun p' => crossedProjection α z p' (r x)) hh.2)
    · exact Subtype.ext (crossedProjection_eq_of_large α z (p (f x)) (p z₀) (r x) k hk)
  rw [he]
  exact Subtype.ext (difference_self (localIdem h z₀ (r x)).property)

include hb in
theorem window_agree (hid : ∀ x, q x * q x = q x) (t) (x : N → I)
    (hx : x ∈ Cube.boundary N) :
    crossedMoveWindows α z (q (f x)) t (r x) = crossedMoveWindows α z (q z₀) t (r x) := by
  rcases hb x hx with hh | ⟨k, hk⟩
  · rw [hh.1]
  · exact (crossedComparison_eq_of_large α z (hid (f x)) (hid z₀)
      (p (f x)) (p z₀) t (r x) k hk).1

include hb in
theorem correction_agree (hid : ∀ x, q x * q x = q x) (t) (x : N → I)
    (hx : x ∈ Cube.boundary N) :
    crossedCorrectionPath α z (q (f x)) (p (f x)) t (r x) =
      crossedCorrectionPath α z (q z₀) (p z₀) t (r x) := by
  rcases hb x hx with hh | ⟨k, hk⟩
  · rw [hh.1, hh.2]
  · exact (crossedComparison_eq_of_large α z (hid (f x)) (hid z₀)
      (p (f x)) (p z₀) t (r x) k hk).2

def windows (hid : ∀ x, q x * q x = q x) :
    CubePairPath (CrossedProduct α) (Index 𝕜 ι (m + 1)) N where
  pos :=
    ⟨fun w => ⟨crossedMoveWindows α z (q (f w.2)) w.1 (r w.2),
      h.idempotent_windows (f w.2) w.1 (r w.2)⟩,
      (h.continuous_windows.comp (continuous_fst.prodMk
        ((f.continuous.comp continuous_snd).prodMk (r.continuous.comp continuous_snd)))).subtype_mk _⟩
  neg :=
    ⟨fun w => ⟨crossedMoveWindows α z (q z₀) w.1 (r w.2),
      h.idempotent_windows z₀ w.1 (r w.2)⟩,
      (h.continuous_windows.comp (continuous_fst.prodMk
        (continuous_const.prodMk (r.continuous.comp continuous_snd)))).subtype_mk _⟩
  agree := fun t x hx => Subtype.ext (window_agree z₀ f r hb hid t x hx)

def correction (hid : ∀ x, q x * q x = q x) :
    CubePairPath (CrossedProduct α) (Index 𝕜 ι (m + 1)) N where
  pos :=
    ⟨fun w => ⟨crossedCorrectionPath α z (q (f w.2)) (p (f w.2)) w.1 (r w.2),
      h.idempotent_correction (f w.2) w.1 (r w.2)⟩,
      (h.continuous_correction.comp (continuous_fst.prodMk
        ((f.continuous.comp continuous_snd).prodMk (r.continuous.comp continuous_snd)))).subtype_mk _⟩
  neg :=
    ⟨fun w => ⟨crossedCorrectionPath α z (q z₀) (p z₀) w.1 (r w.2),
      h.idempotent_correction z₀ w.1 (r w.2)⟩,
      (h.continuous_correction.comp (continuous_fst.prodMk
        (continuous_const.prodMk (r.continuous.comp continuous_snd)))).subtype_mk _⟩
  agree := fun t x hx => Subtype.ext (correction_agree z₀ f r hb hid t x hx)

def iteratedBott (hid : ∀ x, q x * q x = q x) :
    TopK.Cubes (CrossedProduct α) (Index 𝕜 ι (m + 1)) N :=
  (windows h z₀ f r hb hid).cube 0

theorem iteratedBott_apply (hid : ∀ x, q x * q x = q x) (x : N → I) :
    (iteratedBott h z₀ f r hb hid x).val =
      difference (crossedBottIter α (q (f x)) (m + 1) (r x))
        (crossedBottIter α (q z₀) (m + 1) (r x)) := by
  change difference (crossedMoveWindows α z (q (f x)) 0 (r x))
    (crossedMoveWindows α z (q z₀) 0 (r x)) = _
  rw [h.start, h.start]

theorem compare (hz : ∀ i, (z i).val.support.ncard ≤ m) (hid : ∀ x, q x * q x = q x) :
    GenLoop.Homotopic (iteratedBott h z₀ f r hb hid)
      (crossedImage (positioned h b z₀ f r hb hz)) := by
  let W := windows h z₀ f r hb hid
  let H := correction h z₀ f r hb hid
  have hj : W.cube 1 = H.cube 0 := by
    apply GenLoop.ext
    intro x
    apply Subtype.ext
    change difference (crossedMoveWindows α z (q (f x)) 1 (r x))
      (crossedMoveWindows α z (q z₀) 1 (r x)) =
      difference (crossedCorrectionPath α z (q (f x)) (p (f x)) 0 (r x))
        (crossedCorrectionPath α z (q z₀) (p z₀) 0 (r x))
    rw [h.join, h.join]
  have hf : H.cube 1 = crossedImage (positioned h b z₀ f r hb hz) := by
    apply GenLoop.ext
    intro x
    apply Subtype.ext
    change difference (crossedCorrectionPath α z (q (f x)) (p (f x)) 1 (r x))
      (crossedCorrectionPath α z (q z₀) (p z₀) 1 (r x)) =
      difference (crossedProjection α z (p (f x)) (r x)) (crossedProjection α z (p z₀) (r x))
    rw [h.finish, h.finish]
  rw [← hf]
  change GenLoop.Homotopic (W.cube 0) (H.cube 1)
  exact W.homotopic.trans (by rw [hj]; exact H.homotopic)

end LocalizedCube

end Bost.CoefficientAssembly
