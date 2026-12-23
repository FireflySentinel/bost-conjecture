module

public import Bost.KTheory.ComplexClutchExponential
public import Bost.KTheory.ClutchLaurent

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.KTheory.Toeplitz

namespace Bost.KTheory

set_option synthInstance.maxSize 1024

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem exponentialCircle_neg (t : I) :
    (exponentialCircleUnit t).val =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((-1:ℤ):ℂ)*((t:ℝ):ℂ)) := by
  change Complex.exp ((-2 * Real.pi * (t:ℝ) : ℝ) * Complex.I) = _
  congr 1
  push_cast
  ring

private theorem exponentialCircle_pos (t : I) :
    ((exponentialCircleUnit t)⁻¹).val =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((1:ℤ):ℂ)*((t:ℝ):ℂ)) := by
  change (Complex.exp ((-2 * Real.pi * (t:ℝ) : ℝ) * Complex.I))⁻¹ = _
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

omit [NormOneClass A] [Nonempty ι] in
private theorem eval_pair_pos (p : Proj A ι) (n : ℕ) (t : I) :
    evalLaurent (clutchLaurent n p 1) ((t:ℝ):LoopCircle) =
      fromBlocks (fromBlocks (projectionLoopUnit p (exponentialCircleUnit t)).val 0 0
        ((projectionLoopUnit (reference A ι) (exponentialCircleUnit t))⁻¹).val) 0 0 1 := by
  rw [clutchLaurent,pairMonomial,evalLaurent_sub,evalLaurent_add,evalLaurent_one]
  change evalLaurent (monomial (positiveClutchProjection n) 1) _ +
    evalLaurent (monomial (negativeClutchProjection n p) (-1)) _ - 1 = _
  rw [evalLaurent_monomial_interval,evalLaurent_monomial_interval,← exponentialCircle_pos,← exponentialCircle_neg]
  apply Matrix.ext
  rintro ((i|i)|i) ((j|j)|j) <;>
    simp [positiveClutchProjection,negativeClutchProjection,projectionLoopUnit,Matrix.one_apply] <;>
    abel

omit [NormOneClass A] [Nonempty ι] in
private theorem eval_pair_neg (p : Proj A ι) (n : ℕ) (t : I) :
    evalLaurent (clutchLaurent n p (-1)) ((t:ℝ):LoopCircle) =
      fromBlocks (fromBlocks ((projectionLoopUnit p (exponentialCircleUnit t))⁻¹).val 0 0
        (projectionLoopUnit (reference A ι) (exponentialCircleUnit t)).val) 0 0 1 := by
  rw [clutchLaurent,pairMonomial,evalLaurent_sub,evalLaurent_add,evalLaurent_one]
  change evalLaurent (monomial (positiveClutchProjection n) (-1)) _ +
    evalLaurent (monomial (negativeClutchProjection n p) 1) _ - 1 = _
  rw [evalLaurent_monomial_interval,evalLaurent_monomial_interval,← exponentialCircle_neg,← exponentialCircle_pos]
  apply Matrix.ext
  rintro ((i|i)|i) ((j|j)|j) <;>
    simp [positiveClutchProjection,negativeClutchProjection,projectionLoopUnit,Matrix.one_apply] <;>
    abel

private theorem stable_bott_of_nonempty {N : Type} [Fintype N] (p : Cubes A ι N)
    (hp : StablyNull (Cubes.susp (𝕜 := ℂ) p)) : StablyNull p := by
  obtain ⟨n,J,hJ0,hJ1,hJS,hJrel⟩ := complexBottSplitHomotopy p hp
  let X := (N→I)⊕Unit
  let D := Matrix (ClutchIndexType ι n) (ClutchIndexType ι n) A
  let e : (I×X)×I → I×(X×I) := fun z => (z.1.1,z.1.2,z.2)
  have he : Continuous e := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  let F : C((I×X)×I,D) := ⟨fun z => (J (e z)).val,Units.continuous_val.comp (J.continuous.comp he)⟩
  let G : C((I×X)×I,D) := ⟨fun z => ((J (e z))⁻¹).val,Units.continuous_val.comp (J.continuous.comp he).inv⟩
  have hF (z : I×X) : F (z,0)=F (z,1) := by
    change (J (z.1,z.2,0)).val = (J (z.1,z.2,1)).val
    rw [(hJS z.2 z.1).1,(hJS z.2 z.1).2]
  have hG (z : I×X) : G (z,0)=G (z,1) := by
    change ((J (z.1,z.2,0))⁻¹).val = ((J (z.1,z.2,1))⁻¹).val
    rw [(hJS z.2 z.1).1,(hJS z.2 z.1).2]
  let f := closedLoopFamily F hF
  let g := closedLoopFamily G hG
  have hf := continuous_closedLoopFamily F hF
  have hg := continuous_closedLoopFamily G hG
  have hfg (w : I×X) : f w * g w = 1 := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨v,rfl⟩ := loopCircle_surjective t
    change f w _ * g w _ = 1
    rw [show f w _ = F (w,v) from closedLoopFamily_apply F hF w v,
        show g w _ = G (w,v) from closedLoopFamily_apply G hG w v]
    exact Units.mul_inv (J (e (w,v)))
  have hgf (w : I×X) : g w * f w = 1 := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨v,rfl⟩ := loopCircle_surjective t
    change g w _ * f w _ = 1
    rw [show f w _ = F (w,v) from closedLoopFamily_apply F hF w v,
        show g w _ = G (w,v) from closedLoopFamily_apply G hG w v]
    exact Units.inv_mul (J (e (w,v)))
  have hf0 (x : X) : f (0,x) = evalLaurent (clutchLaurent n (clutchAuxFamily p x) 1) := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨v,rfl⟩ := loopCircle_surjective t
    change f (0,x) _ = _
    rw [show f (0,x) _ = F ((0,x),v) from closedLoopFamily_apply F hF (0,x) v,eval_pair_pos]
    exact hJ0 x v
  have hg0 (x : X) : g (0,x) = evalLaurent (clutchLaurent n (clutchAuxFamily p x) (-1)) := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨v,rfl⟩ := loopCircle_surjective t
    change g (0,x) _ = _
    rw [show g (0,x) _ = G ((0,x),v) from closedLoopFamily_apply G hG (0,x) v,eval_pair_neg]
    let u := projectionLoopUnit (clutchAuxFamily p x) (exponentialCircleUnit v)
    let w := projectionLoopUnit (reference A ι) (exponentialCircleUnit v)
    have hj : J (0,x,v) = clutchDiagUnit (clutchDiagUnit u w⁻¹) 1 := by
      apply Units.ext
      exact hJ0 x v
    change ((J (0,x,v))⁻¹).val = _
    rw [hj]
    rfl
  have hf1 (x : X) : f (1,x)=1 := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨v,rfl⟩ := loopCircle_surjective t
    change f (1,x) _ = 1
    rw [show f (1,x) _ = F ((1,x),v) from closedLoopFamily_apply F hF (1,x) v]
    change (J (1,x,v)).val = 1
    rw [hJ1]
    rfl
  have hg1 (x : X) : g (1,x)=1 := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨v,rfl⟩ := loopCircle_surjective t
    change g (1,x) _ = 1
    rw [show g (1,x) _ = G ((1,x),v) from closedLoopFamily_apply G hG (1,x) v]
    change ((J (1,x,v))⁻¹).val = 1
    rw [hJ1,inv_one]
    rfl
  have hrel (x : N→I) (hx : x∈Cube.boundary N) (s : I) :
      f (s,.inl x)=f (s,.inr ()) ∧ g (s,.inl x)=g (s,.inr ()) := by
    constructor
    · apply ContinuousMap.ext
      intro t
      obtain ⟨v,rfl⟩ := loopCircle_surjective t
      change f (s,.inl x) _ = f (s,.inr ()) _
      rw [show f (s,.inl x) _ = F ((s,.inl x),v) from closedLoopFamily_apply F hF (s,.inl x) v,
        show f (s,.inr ()) _ = F ((s,.inr ()),v) from closedLoopFamily_apply F hF (s,.inr ()) v]
      exact congrArg Units.val (hJrel x hx s v)
    · apply ContinuousMap.ext
      intro t
      obtain ⟨v,rfl⟩ := loopCircle_surjective t
      change g (s,.inl x) _ = g (s,.inr ()) _
      rw [show g (s,.inl x) _ = G ((s,.inl x),v) from closedLoopFamily_apply G hG (s,.inl x) v,
        show g (s,.inr ()) _ = G ((s,.inr ()),v) from closedLoopFamily_apply G hG (s,.inr ()) v]
      exact congrArg (fun u : Dˣ => (u⁻¹).val) (hJrel x hx s v)
  exact stablyNull_of_laurentClutch p n hf hg hfg hgf hf0 hg0 hf1 hg1 hrel

omit [Nonempty ι] in
theorem complex_stable_bott_cancel {N : Type} [Fintype N] (p : Cubes A ι N)
    (hp : StablyNull (Cubes.susp (𝕜 := ℂ) p)) : StablyNull p := by
  by_cases h : Nonempty ι
  · let := h
    exact stable_bott_of_nonempty p hp
  · let : IsEmpty ι := not_nonempty_iff.mp h
    have he : p = GenLoop.const := GenLoop.ext _ _ fun _ => Subtype.ext (Subsingleton.elim _ _)
    rw [he]
    exact stablyNull_of_homotopic (GenLoop.Homotopic.refl _)

end Bost.KTheory
