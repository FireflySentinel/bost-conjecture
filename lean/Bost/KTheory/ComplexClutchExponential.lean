module

public import Bost.KTheory.ComplexClutch
public import Bost.KTheory.BottCircleHomotopy

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.KTheory

set_option synthInstance.maxSize 1024

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {ι : Type} [Fintype ι] [DecidableEq ι]

theorem continuous_projectionLoopUnit {W : Type} [Fintype W] [DecidableEq W] :
    Continuous fun z : Proj A W × ℂˣ => projectionLoopUnit z.1 z.2 := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun z : Proj A W × ℂˣ => z.2.val • z.1.val + (1-z.1.val)
  have hp := continuous_subtype_val.comp (continuous_fst : Continuous fun z : Proj A W × ℂˣ => z.1)
  exact ((Units.continuous_val.comp continuous_snd).smul hp).add (continuous_const.sub hp)

def exponentialCircleUnit (t : I) : ℂˣ := Units.mk0
  (Complex.exp ((-2 * Real.pi * (t:ℝ) : ℝ) * Complex.I)) (Complex.exp_ne_zero _)

theorem complexBottExponentialHomotopy {N : Type} [Fintype N] (p : Cubes A ι N)
    (hp : StablyNull (Cubes.susp (𝕜 := ℂ) p)) :
    ∃ n : ℕ, ∃ J : C(I × ((N → I) × I),
      (Matrix (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) A)ˣ),
      (∀ x t, (J (0,x,t)).val = fromBlocks
        (fromBlocks ((projectionLoopUnit (p x) (exponentialCircleUnit t)).val *
          ((projectionLoopUnit (reference A ι) (exponentialCircleUnit t))⁻¹).val) 0 0 1) 0 0 1) ∧
      (∀ x t, J (1,x,t)=1) ∧
      (∀ x t, x ∈ Cube.boundary N ∨ t=0 ∨ t=1 → ∀ s, J (s,x,t)=1) := by
  obtain ⟨n,J,hJ0,hJ1,hJS⟩ := complexBottClutchHomotopy p hp
  let Z := (N → I) × I
  let W := ι ⊕ ι
  let T := (W ⊕ W) ⊕ Fin n
  let U : C(I × Z,(Matrix T T A)ˣ) := ⟨fun w =>
    clutchDiagUnit (clutchDiagUnit
      (projectionLoopUnit (p w.2.1) (bottCircleHomotopy w.1 w.2.2) *
        (projectionLoopUnit (reference A ι) (bottCircleHomotopy w.1 w.2.2))⁻¹)
      (1 : (Matrix W W A)ˣ)) (1 : (Matrix (Fin n) (Fin n) A)ˣ), by
      have hc := continuous_bottCircleHomotopy.comp
        (continuous_fst.prodMk (continuous_snd.snd : Continuous (fun w : I × Z => w.2.2)))
      have hp := continuous_projectionLoopUnit.comp ((p.val.continuous.comp continuous_snd.fst).prodMk hc)
      have hq := (continuous_projectionLoopUnit (A:=A) (W:=ι)).comp ((continuous_const : Continuous fun _ : I×Z => reference A ι).prodMk hc)
      exact continuous_diagUnit.comp ((continuous_diagUnit.comp ((hp.mul hq.inv).prodMk continuous_const)).prodMk continuous_const)⟩
  have hcircle (t : I) : bottCircleHomotopy 0 t = cubeCircle t := by
    apply Units.ext
    exact bottCircleHomotopy_zero t
  have hcircle' (t : I) : bottCircleHomotopy 1 t = exponentialCircleUnit t := by
    apply Units.ext
    exact bottCircleHomotopy_one t
  have hU0 (z : Z) : U (0,z) = J (0,z) := by
    apply Units.ext
    rw [hJ0 z.1 z.2]
    change fromBlocks (fromBlocks ((projectionLoopUnit (p z.1) (bottCircleHomotopy 0 z.2)).val *
        ((projectionLoopUnit (reference A ι) (bottCircleHomotopy 0 z.2))⁻¹).val) 0 0 1) 0 0 1 = _
    rw [hcircle]
  have hU1 (z : Z) : (U (1,z)).val = fromBlocks (fromBlocks
      ((projectionLoopUnit (p z.1) (exponentialCircleUnit z.2)).val *
        ((projectionLoopUnit (reference A ι) (exponentialCircleUnit z.2))⁻¹).val) 0 0 1) 0 0 1 := by
    change fromBlocks (fromBlocks ((projectionLoopUnit (p z.1) (bottCircleHomotopy 1 z.2)).val *
        ((projectionLoopUnit (reference A ι) (bottCircleHomotopy 1 z.2))⁻¹).val) 0 0 1) 0 0 1 = _
    rw [hcircle']
  have hUS (z : Z) (hz : z.1 ∈ Cube.boundary N ∨ z.2=0 ∨ z.2=1) (s : I) : U (s,z)=1 := by
    apply Units.ext
    change fromBlocks (fromBlocks ((projectionLoopUnit (p z.1) (bottCircleHomotopy s z.2)).val *
        ((projectionLoopUnit (reference A ι) (bottCircleHomotopy s z.2))⁻¹).val) 0 0 1) 0 0 1 = _
    rcases hz with hz|hz|hz
    · have h : p z.1 = reference A ι := p.property _ hz
      rw [h, Units.mul_inv,fromBlocks_one,fromBlocks_one]
      rfl
    · rw [hz,bottCircleHomotopy_left]
      simp [projectionLoopUnit, fromBlocks_one]
    · rw [hz,bottCircleHomotopy_right]
      simp [projectionLoopUnit, fromBlocks_one]
  let S : Set Z := {z | z.1 ∈ Cube.boundary N ∨ z.2=0 ∨ z.2=1}
  let a : C(Z,(Matrix T T A)ˣ) := U.comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩
  let b : C(Z,(Matrix T T A)ˣ) := J.comp ⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩
  let H : ContinuousMap.HomotopyRel b a S :=
    ⟨⟨U,hU0,fun _ => rfl⟩,fun s z hz => (hUS z hz s).trans (hJS z.1 z.2 hz 0).symm⟩
  let K : ContinuousMap.HomotopyRel b (ContinuousMap.const Z 1) S :=
    ⟨⟨J,fun _=>rfl,fun z=>hJ1 z.1 z.2⟩,fun s z hz=> (hJS z.1 z.2 hz s).trans (hJS z.1 z.2 hz 0).symm⟩
  let V := H.symm.trans K
  refine ⟨n,V.toHomotopy.toContinuousMap,?_,?_,?_⟩
  · intro x t
    exact (congrArg Units.val (V.apply_zero (x,t))).trans (hU1 (x,t))
  · intro x t
    exact V.apply_one (x,t)
  · intro x t hz s
    exact (V.prop' s (x,t) hz).trans (hUS (x,t) hz 1)


omit [CompleteSpace A] in
private theorem projectionLoop_one (p : Proj A ι) : projectionLoopUnit p 1 = 1 := by
  apply Units.ext
  change (1:ℂ) • p.val + (1-p.val) = 1
  simp

private theorem exponentialCircleUnit_zero : exponentialCircleUnit 0 = 1 := by
  apply Units.ext
  simp [exponentialCircleUnit]

private theorem exponentialCircleUnit_one : exponentialCircleUnit 1 = 1 := by
  apply Units.ext
  change Complex.exp ((-2 * Real.pi * ((1:I):ℝ) : ℝ) * Complex.I) = 1
  have he : (((-2 * Real.pi * ((1:I):ℝ) : ℝ) : ℂ) * Complex.I) =
      -(2 * (Real.pi:ℂ) * Complex.I) := by push_cast; simp
  rw [he,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]

theorem exponentialCircleUnit_continuous : Continuous exponentialCircleUnit := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun t : I => Complex.exp ((-2 * Real.pi * (t:ℝ) : ℝ) * Complex.I)
  fun_prop

def rotationUnit (s : I) (u v : (Matrix (ι⊕ι) (ι⊕ι) A)ˣ) :
    (Matrix ((ι⊕ι)⊕(ι⊕ι)) ((ι⊕ι)⊕(ι⊕ι)) A)ˣ :=
  clutchDiagUnit u 1 * clutchTurnUnit (scalarAt ℂ A (ι⊕ι) s) *
    clutchDiagUnit v 1 * (clutchTurnUnit (scalarAt ℂ A (ι⊕ι) s))⁻¹

omit [CompleteSpace A] in
theorem rotationUnit_zero (u v : (Matrix (ι⊕ι) (ι⊕ι) A)ˣ) :
    rotationUnit 0 u v = clutchDiagUnit (u*v) 1 := by
  apply Units.ext
  change fromBlocks u.val 0 0 1 * turn (scalarAt ℂ A (ι⊕ι) 0) *
    fromBlocks v.val 0 0 1 * turn (-scalarAt ℂ A (ι⊕ι) 0) = _
  rw [scalarAt_zero,neg_zero,turn_zero]
  simp [clutchDiagUnit,fromBlocks_multiply]

omit [CompleteSpace A] in
theorem rotationUnit_one (u v : (Matrix (ι⊕ι) (ι⊕ι) A)ˣ) :
    rotationUnit 1 u v = clutchDiagUnit u v := by
  apply Units.ext
  change fromBlocks u.val 0 0 1 * turn (scalarAt ℂ A (ι⊕ι) 1) *
    fromBlocks v.val 0 0 1 * turn (-scalarAt ℂ A (ι⊕ι) 1) = _
  rw [scalarAt_one]
  rw [show fromBlocks u.val 0 0 (1 : Matrix (ι⊕ι) (ι⊕ι) A) * turn 1 * fromBlocks v.val 0 0 1 * turn (-1) =
    fromBlocks u.val 0 0 1 * (turn 1 * fromBlocks v.val 0 0 1 * turn (-1)) by simp only [mul_assoc]]
  have h : turn (1 : Matrix (ι⊕ι) (ι⊕ι) A) * fromBlocks v.val 0 0 1 * turn (-1) =
      fromBlocks (1 : Matrix (ι⊕ι) (ι⊕ι) A) 0 0 v.val := swung_one v.val 1
  rw [h]
  simp [clutchDiagUnit,fromBlocks_multiply]

omit [CompleteSpace A] in
theorem rotationUnit_identity (s : I) :
    rotationUnit (A:=A) (ι:=ι) s 1 1 = 1 := by
  have h : clutchDiagUnit (1 : (Matrix (ι⊕ι) (ι⊕ι) A)ˣ) (1 : (Matrix (ι⊕ι) (ι⊕ι) A)ˣ) = 1 := by
    apply Units.ext
    exact fromBlocks_one
  simp [rotationUnit,h]

theorem continuous_rotationUnit : Continuous fun z : I × (Matrix (ι⊕ι) (ι⊕ι) A)ˣ × (Matrix (ι⊕ι) (ι⊕ι) A)ˣ =>
    rotationUnit z.1 z.2.1 z.2.2 := by
  let W := (Matrix (ι⊕ι) (ι⊕ι) A)ˣ
  have hT : Continuous fun z : I × W × W => clutchTurnUnit (scalarAt ℂ A (ι⊕ι) z.1) :=
    continuous_turnUnit.comp ((continuous_scalarAt ℂ (A:=A) (ι:=ι⊕ι)).comp continuous_fst)
  have hU : Continuous fun z : I × W × W => clutchDiagUnit z.2.1 (1:W) :=
    continuous_diagUnit.comp (continuous_snd.fst.prodMk continuous_const)
  have hV : Continuous fun z : I × W × W => clutchDiagUnit z.2.2 (1:W) :=
    continuous_diagUnit.comp (continuous_snd.snd.prodMk continuous_const)
  exact ((hU.mul hT).mul hV).mul hT.inv


private def extensionClutchHomeo (X : Type) [TopologicalSpace X] :
    I × ((X⊕Unit)×I) ≃ₜ (I×(X×I))⊕(I×(Unit×I)) :=
  ((Homeomorph.refl I).prodCongr Homeomorph.sumProdDistrib).trans Homeomorph.prodSumDistrib

private theorem homotopy_symm_trans_fixed {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D]
    {a b c : C(Z,D)} (H : a.Homotopy b) (K : a.Homotopy c)
    (z : Z) (d : D) (hH : ∀ s, H (s,z)=d) (hK : ∀ s, K (s,z)=d) (s : I) :
    (H.symm.trans K) (s,z)=d := by
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hH _
  · exact hK _

private theorem homotopy_symm_trans_equal {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D]
    {a b c : C(Z,D)} (H : a.Homotopy b) (K : a.Homotopy c)
    (z z' : Z) (hH : ∀ s, H (s,z)=H (s,z')) (hK : ∀ s, K (s,z)=K (s,z')) (s : I) :
    (H.symm.trans K) (s,z)=(H.symm.trans K) (s,z') := by
  simp only [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hH _
  · exact hK _

theorem complexBottSplitHomotopy {N : Type} [Fintype N] (p : Cubes A ι N)
    (hp : StablyNull (Cubes.susp (𝕜 := ℂ) p)) :
    ∃ n : ℕ, ∃ J : C(I × (((N → I)⊕Unit) × I),
      (Matrix (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) A)ˣ),
      (∀ x t, (J (0,x,t)).val = fromBlocks (fromBlocks
        (projectionLoopUnit (Sum.elim p (fun _ : Unit => reference A ι) x) (exponentialCircleUnit t)).val
        0 0 ((projectionLoopUnit (reference A ι) (exponentialCircleUnit t))⁻¹).val) 0 0 1) ∧
      (∀ x t, J (1,x,t)=1) ∧
      (∀ x s, J (s,x,0)=1 ∧ J (s,x,1)=1) ∧
      (∀ x∈Cube.boundary N,∀ s t,J (s,.inl x,t)=J (s,.inr (),t)) := by
  obtain ⟨n,J,hJ0,hJ1,hJS⟩ := complexBottExponentialHomotopy p hp
  let X := (N→I)⊕Unit
  let Z := X×I
  let W := ι⊕ι
  let T := (W⊕W)⊕Fin n
  let D := (Matrix T T A)ˣ
  let p' : X → Proj A ι := Sum.elim p (fun _ => reference A ι)
  have hp' : Continuous p' := continuous_sum_dom.mpr ⟨p.val.continuous,continuous_const⟩
  have hKcont : Continuous (Sum.elim (fun w : I×((N→I)×I) => J w) (fun _ : I×(Unit×I) => (1:D))) :=
    continuous_sum_dom.mpr ⟨J.continuous, continuous_const⟩
  let K : C(I×Z,D) := ⟨fun w => Sum.elim J (fun _ : I×(Unit×I) => 1) (extensionClutchHomeo (N→I) w),
    hKcont.comp (extensionClutchHomeo _).continuous⟩
  have hK0 (x : X) (t : I) : (K (0,x,t)).val = fromBlocks (fromBlocks
      ((projectionLoopUnit (p' x) (exponentialCircleUnit t)).val *
        ((projectionLoopUnit (reference A ι) (exponentialCircleUnit t))⁻¹).val) 0 0 1) 0 0 1 := by
    rcases x with x|⟨⟩
    · exact hJ0 x t
    · change (1 : Matrix T T A) = fromBlocks (fromBlocks ((projectionLoopUnit
        (reference A ι) (exponentialCircleUnit t)).val *
        ((projectionLoopUnit (reference A ι) (exponentialCircleUnit t))⁻¹).val) 0 0 1) 0 0 1
      rw [Units.mul_inv,fromBlocks_one,fromBlocks_one]
  have hK1 (x : X) (t : I) : K (1,x,t)=1 := by
    rcases x with x|⟨⟩
    · exact hJ1 x t
    · rfl
  have hKS (x : X) (s : I) : K (s,x,0)=1 ∧ K (s,x,1)=1 := by
    rcases x with x|⟨⟩
    · exact ⟨hJS x 0 (Or.inr (Or.inl rfl)) s,hJS x 1 (Or.inr (Or.inr rfl)) s⟩
    · exact ⟨rfl,rfl⟩
  have hKrel (x : N→I) (hx : x∈Cube.boundary N) (s t : I) : K (s,.inl x,t)=K (s,.inr (),t) :=
    hJS x t (Or.inl hx) s
  let V : C(I×Z,D) := ⟨fun w => clutchDiagUnit (rotationUnit w.1
      (projectionLoopUnit (p' w.2.1) (exponentialCircleUnit w.2.2))
      ((projectionLoopUnit (reference A ι) (exponentialCircleUnit w.2.2))⁻¹)) 1, by
    have hc : Continuous fun w : I×Z => exponentialCircleUnit w.2.2 :=
      exponentialCircleUnit_continuous.comp continuous_snd.snd
    have hu : Continuous fun w : I×Z => projectionLoopUnit (p' w.2.1) (exponentialCircleUnit w.2.2) :=
      (continuous_projectionLoopUnit (A:=A) (W:=ι)).comp ((hp'.comp continuous_snd.fst).prodMk hc)
    have hv : Continuous fun w : I×Z => projectionLoopUnit (reference A ι) (exponentialCircleUnit w.2.2) :=
      (continuous_projectionLoopUnit (A:=A) (W:=ι)).comp ((continuous_const : Continuous fun _ : I×Z => reference A ι).prodMk hc)
    exact continuous_diagUnit.comp ((continuous_rotationUnit.comp
      (continuous_fst.prodMk (hu.prodMk hv.inv))).prodMk continuous_const)⟩
  have hV0 (z : Z) : V (0,z)=K (0,z) := by
    apply Units.ext
    change (clutchDiagUnit (rotationUnit 0 (projectionLoopUnit (p' z.1) (exponentialCircleUnit z.2))
      ((projectionLoopUnit (reference A ι) (exponentialCircleUnit z.2))⁻¹)) 1).val = _
    rw [rotationUnit_zero,hK0 z.1 z.2]
    rfl
  have hV1 (z : Z) : (V (1,z)).val = fromBlocks (fromBlocks
      (projectionLoopUnit (p' z.1) (exponentialCircleUnit z.2)).val
      0 0 ((projectionLoopUnit (reference A ι) (exponentialCircleUnit z.2))⁻¹).val) 0 0 1 := by
    change (clutchDiagUnit (rotationUnit 1 (projectionLoopUnit (p' z.1) (exponentialCircleUnit z.2))
      ((projectionLoopUnit (reference A ι) (exponentialCircleUnit z.2))⁻¹)) 1).val = _
    rw [rotationUnit_one]
    rfl
  have hVS (x : X) (s : I) : V (s,x,0)=1 ∧ V (s,x,1)=1 := by
    constructor <;> apply Units.ext
    · change (clutchDiagUnit (rotationUnit s (projectionLoopUnit (p' x) (exponentialCircleUnit 0))
        ((projectionLoopUnit (reference A ι) (exponentialCircleUnit 0))⁻¹)) 1).val = _
      rw [exponentialCircleUnit_zero,projectionLoop_one,projectionLoop_one,inv_one,rotationUnit_identity]
      exact fromBlocks_one
    · change (clutchDiagUnit (rotationUnit s (projectionLoopUnit (p' x) (exponentialCircleUnit 1))
        ((projectionLoopUnit (reference A ι) (exponentialCircleUnit 1))⁻¹)) 1).val = _
      rw [exponentialCircleUnit_one,projectionLoop_one,projectionLoop_one,inv_one,rotationUnit_identity]
      exact fromBlocks_one
  have hVrel (x : N→I) (hx : x∈Cube.boundary N) (s t : I) : V (s,.inl x,t)=V (s,.inr (),t) := by
    have h : p x = reference A ι := p.property _ hx
    change clutchDiagUnit (rotationUnit s (projectionLoopUnit (p x) (exponentialCircleUnit t))
      ((projectionLoopUnit (reference A ι) (exponentialCircleUnit t))⁻¹)) 1 = _
    rw [h]
    rfl
  let a : C(Z,D) := V.comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩
  let b : C(Z,D) := K.comp ⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩
  let hV : ContinuousMap.Homotopy b a := ⟨V,hV0,fun _=>rfl⟩
  let hK : ContinuousMap.Homotopy b (ContinuousMap.const Z 1) := ⟨K,fun _=>rfl,fun z=>hK1 z.1 z.2⟩
  let L := hV.symm.trans hK
  refine ⟨n,L.toContinuousMap,?_,?_,?_,?_⟩
  · intro x t
    exact (congrArg Units.val (L.apply_zero (x,t))).trans (hV1 (x,t))
  · intro x t
    exact L.apply_one (x,t)
  · intro x s
    exact ⟨homotopy_symm_trans_fixed hV hK (x,0) 1 (fun t=>(hVS x t).1) (fun t=>(hKS x t).1) s,
      homotopy_symm_trans_fixed hV hK (x,1) 1 (fun t=>(hVS x t).2) (fun t=>(hKS x t).2) s⟩
  · intro x hx s t
    exact homotopy_symm_trans_equal hV hK (.inl x,t) (.inr (),t)
      (fun s=>hVrel x hx s t) (fun s=>hKrel x hx s t) s

end Bost.KTheory
