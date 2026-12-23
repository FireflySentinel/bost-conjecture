module

public import Bost.Graph.Evaluation
public import Bost.Graph.Flatten
public import Bost.Finite.Classes
public import Bost.CoefficientAssembly.PairBott

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator
open Bost.TopK Bost.Spec Bost.Analytic Bost.KTheory Bost.Finite
open Bost.Period (changeAxes)

namespace Bost.Graph


section Evaluate

variable {E Q R S : Type*} [NormedRing E] [NormedRing Q] [NormedRing R] [NormedRing S]
  [NormedAlgebra ℂ E] [NormedAlgebra ℂ Q] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]
  {q : E →A[ℂ] Q} {r : R →A[ℂ] S} {b : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem evaluated_zero (V : Evaluation q r (axis ℂ 0 (b + 1)))
    (s : Q →A[ℂ] E) (hs : q.comp s = ContinuousAlgHom.id ℂ Q)
    (hv : Subsingleton (RelativeK q 0)) (P : Proj E ι) (hp : onProj q P = reference Q ι)
    (p : Cubes R ι (axis ℂ 0 (b + 1)))
    (he : ∀ y, onProj (V.ev y) P = p y) : classAt b p = 0 := by
  let Y := axis ℂ 0 (b + 1)
  let Z := Fin 0
  let c := constCube ℂ P
  have hc : IsNormalized q c := fun _ => hp
  have hn : axisSize ℂ 0 (b + 1) = bdim ℂ * (b + 1) := by
    simpa only [Nat.zero_add, show axisSize ℂ 0 0 = 0 by rfl] using
      (axisSize_add (𝕜 := ℂ) (j := 0) 0 (b + 1))
  have hz := transfer_zero V s hs (axisEnum ℂ 0 (b + 1)) hn 0 hv
    (m := 0) (Cubes.susp (𝕜 := ℂ) c) (normalized_susp _ hc)
  let e : Y ⊕ Z ≃ Y := Equiv.sumEmpty Y Z
  let e' : Y ⊕ (Z ⊕ B ℂ) ≃ axis ℂ 0 (b + 1 + 1) :=
    (Equiv.sumAssoc Y Z (B ℂ)).symm.trans (Equiv.sumCongr e (Equiv.refl _))
  have hg : changeAxes e' (V.cube (Cubes.susp (𝕜 := ℂ) c) (normalized_susp _ hc)) =
      Cubes.susp (𝕜 := ℂ) p := by
    apply GenLoop.ext
    intro z
    change onProj (V.ev (fun k => z (.inl k))) (bott (expand 1 (fun i : B ℂ => z (.inr i))) P) =
      bott (expand 1 (fun i : B ℂ => z (.inr i))) (p (fun k => z (.inl k)))
    rw [onBott, he]
  have hz' {a : ℕ} (d : Y ⊕ (Z ⊕ B ℂ) ≃ axis ℂ 0 (a + 1))
      (h : classAt a (changeAxes d (V.cube (Cubes.susp (𝕜 := ℂ) c) (normalized_susp _ hc))) = 0) :
      classAt b p = 0 := by
    have hx := shift_loop (d.symm.trans e')
      (changeAxes d (V.cube (Cubes.susp (𝕜 := ℂ) c) (normalized_susp _ hc)))
    rw [h, map_zero, TopK.changeAxes_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm,
      Equiv.refl_trans, hg, classAt_susp] at hx
    exact hx.symm
  exact hz' _ hz

end Evaluate

section Difference

variable {E Q : Type*} [NormedRing E] [NormedRing Q] [NormedAlgebra ℂ E] [NormedAlgebra ℂ Q]

def singletonIdem (a : E) (ha : a * a = a) : Idempotent E Unit :=
  ⟨Matrix.of fun _ _ => a, Matrix.ext fun _ _ => by simp [Matrix.mul_apply, ha]⟩

def singletonDifference (a c : E) (ha : a * a = a) (hc : c * c = c) : Proj E Unit :=
  pairDifference (singletonIdem a ha) (singletonIdem c hc)

theorem singletonDifference_normalized (q : E →A[ℂ] Q) (a c : E) (ha : a * a = a)
    (hc : c * c = c) (he : q a = q c) :
    onProj q (singletonDifference a c ha hc) = reference Q Unit := by
  apply Subtype.ext
  change onMatrix q (difference (singletonIdem a ha).val (singletonIdem c hc).val) = _
  have he' : onMatrix q (singletonIdem a ha).val = onMatrix q (singletonIdem c hc).val :=
    Matrix.ext fun _ _ => he
  rw [onDifference, he']
  exact difference_self ((map_mul (onMatrix q) _ _).symm.trans
    (congrArg (onMatrix q) (singletonIdem c hc).property))

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem singletonDifference_eval (ev : E →A[ℂ] Matrix κ κ R) (a c : E)
    (ha : a * a = a) (hc : c * c = c) (v w : Idempotent R κ)
    (hv : ev a = v.val) (hw : ev c = w.val) :
    relabel (Equiv.punitProd κ : Unit × κ ≃ κ)
      (flattenProj (onProj ev (singletonDifference a c ha hc))) = pairDifference v w := by
  apply Subtype.ext
  let e : Unit × κ ≃ κ := Equiv.punitProd κ
  change flatEquiv (sumFlat e) (onMatrix ev
    (difference (singletonIdem a ha).val (singletonIdem c hc).val)) = difference v.val w.val
  refine (congrArg (flatEquiv (sumFlat e))
    (onDifference ev (singletonIdem a ha).val (singletonIdem c hc).val)).trans
    ((flatEquiv_difference e _ _).trans ?_)
  exact congrArg₂ difference (Matrix.ext fun i j => congrFun (congrFun hv i) j)
    (Matrix.ext fun i j => congrFun (congrFun hw i) j)

end Difference

section Pair

variable {E Q R S : Type*} [NormedRing E] [NormedRing Q] [NormedRing R] [NormedRing S]
  [NormedAlgebra ℂ E] [NormedAlgebra ℂ Q] [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {q : E →A[ℂ] Q} {r : Matrix κ κ R →A[ℂ] S} {b : ℕ}

theorem pairVanishing_of_eval (V : Evaluation q r (axis ℂ 0 (b + 1)))
    (s : Q →A[ℂ] E) (hs : q.comp s = ContinuousAlgHom.id ℂ Q)
    (hv : Subsingleton (RelativeK q 0)) (a : E) (ha : a * a = a)
    (v w : C(axis ℂ 0 (b + 1) → I, Idempotent R κ))
    (he : ∀ x ∈ Cube.boundary (axis ℂ 0 (b + 1)), v x = w x)
    (h₁ : ∀ y, V.ev y a = (v y).val) (h₂ : ∀ y, V.ev y (s (q a)) = (w y).val) :
    classAt (𝕜 := ℂ) (j := 0) b (pairDifferenceCube v w he) = 0 := by
  let c := s (q a)
  have hc : c * c = c :=
    (map_mul (s.comp q) a a).symm.trans (congrArg (s.comp q) ha)
  let P := singletonDifference a c ha hc
  have hp : onProj q P = reference Q Unit :=
    singletonDifference_normalized q a c ha hc (congrArg (fun f : Q →A[ℂ] Q => f (q a)) hs.symm)
  let p : Cubes (Matrix κ κ R) Unit (axis ℂ 0 (b + 1)) :=
    ⟨⟨fun y => onProj (V.ev y) P, V.continuous_evProj.comp (continuous_id.prodMk continuous_const)⟩,
      fun y hy => by
        obtain ⟨ψ, hψ⟩ := V.bdry y hy
        change onProj (V.ev y) P = _
        rw [hψ, onProj_comp, hp, onProj_ref]⟩
  have hz := evaluated_zero V s hs hv P hp p (fun _ => rfl)
  have hf := classAt_flattenCube_eq_zero b p hz
  let e : Unit × κ ≃ κ := Equiv.punitProd κ
  have heq : Cubes.inCoords e (flattenCube p) = pairDifferenceCube v w he :=
    GenLoop.ext _ _ fun y => singletonDifference_eval (V.ev y) a c ha hc (v y) (w y) (h₁ y) (h₂ y)
  exact (congrArg (classAt (𝕜 := ℂ) (j := 0) b) heq.symm).trans
    ((classAt_inCoords b e (flattenCube p)).trans hf)

end Pair

end Bost.Graph
