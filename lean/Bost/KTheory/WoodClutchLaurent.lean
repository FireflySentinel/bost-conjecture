module

public import Bost.KTheory.WoodClutchTransport
public import Bost.KTheory.RealLoopExtension
public import Bost.KTheory.ComplexMatrix
public import Bost.KTheory.ClutchLaurent
public import Bost.KTheory.ComplexClutchExponential

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Analytic Bost.KTheory.Toeplitz
open Bost.KTheory.WoodProjection Bost.KTheory.WoodScalarClutch Bost.KTheory.WoodClutchTransport

namespace Bost.KTheory.WoodClutchLaurent

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {N : Type} [Fintype N]

private theorem continuous_phaseUnit : Continuous phaseUnit := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact continuous_phase

private theorem phaseUnit_zero : phaseUnit 0=1 := Units.ext phase_zero
private theorem phaseUnit_one : phaseUnit 1=-1 := Units.ext phase_one

omit [NormOneClass A] [CompleteSpace A] [Nonempty ι] in
private theorem projectionLoop_fixed (p : Proj A ι) (t : I) (ht : t=0∨t=1) :
    (conjugateAlg (A:=A)).toRingHom.mapMatrix (projectionLoopUnit (onProj inclUnit p) (phaseUnit t)).val =
      (projectionLoopUnit (onProj inclUnit p) (phaseUnit t)).val := by
  let c := (conjugateAlg (A:=A)).toRingHom.mapMatrix (m:=ι⊕ι)
  have hp : c (onProj inclUnit p).val = (onProj inclUnit p).val := by
    apply Matrix.ext
    intro i j
    exact conjugate_inclUnit (p.val i j)
  rcases ht with rfl|rfl
  · rw [phaseUnit_zero]
    change c ((1:ℂ) • (onProj inclUnit p).val + (1-(onProj inclUnit p).val)) =
      (1:ℂ) • (onProj inclUnit p).val + (1-(onProj inclUnit p).val)
    simp
  · rw [phaseUnit_one]
    change c ((-1:ℂ) • (onProj inclUnit p).val + (1-(onProj inclUnit p).val)) =
      (-1:ℂ) • (onProj inclUnit p).val + (1-(onProj inclUnit p).val)
    rw [neg_one_smul,map_add,map_sub,map_one,map_neg,hp]

private theorem conjugate_unit_inv_fixed {D : Type*} [Ring D] (c : D→+*D) (u : Dˣ)
    (h : c u.val=u.val) : c (u⁻¹).val=(u⁻¹).val := by
  have hu : Units.map c.toMonoidHom u=u := Units.ext h
  have hu' := congrArg (fun w : Dˣ => (w⁻¹).val) hu
  rw [←map_inv] at hu'
  change c (u⁻¹).val=(u⁻¹).val at hu'
  exact hu'

omit [NormOneClass A] [CompleteSpace A] in
private theorem conjugate_diag_fixed {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (u : (Matrix κ κ (Cplx A))ˣ) (v : (Matrix τ τ (Cplx A))ˣ)
    (hu : (conjugateAlg (A:=A)).toRingHom.mapMatrix u.val=u.val)
    (hv : (conjugateAlg (A:=A)).toRingHom.mapMatrix v.val=v.val) :
    (conjugateAlg (A:=A)).toRingHom.mapMatrix (clutchDiagUnit u v).val=(clutchDiagUnit u v).val := by
  apply Matrix.ext
  rintro (i|i) (j|j)
  · exact congrFun (congrFun hu i) j
  · change (conjugateAlg (A:=A)).toRingHom 0 = 0
    exact map_zero _
  · change (conjugateAlg (A:=A)).toRingHom 0 = 0
    exact map_zero _
  · exact congrFun (congrFun hv i) j

omit [NormOneClass A] [CompleteSpace A] [Nonempty ι] in
private theorem rotationUnit_fixed (s t : I) (ht : t=0∨t=1) (p : Proj A ι) :
    (conjugateAlg (A:=A)).toRingHom.mapMatrix (Bost.KTheory.rotationUnit s
      (projectionLoopUnit (onProj inclUnit p) (phaseUnit t))
      ((projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit t))⁻¹)).val =
      (Bost.KTheory.rotationUnit s (projectionLoopUnit (onProj inclUnit p) (phaseUnit t))
        ((projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit t))⁻¹)).val := by
  let c := (conjugateAlg (A:=A)).toRingHom
  let u := projectionLoopUnit (onProj inclUnit p) (phaseUnit t)
  let v := (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit t))⁻¹
  let w := clutchTurnUnit (scalarAt ℂ (Cplx A) (ι⊕ι) s)
  have hu : c.mapMatrix u.val=u.val := projectionLoop_fixed p t ht
  have hv : c.mapMatrix v.val=v.val := conjugate_unit_inv_fixed _ _ (projectionLoop_fixed (reference A ι) t ht)
  have hw : c.mapMatrix w.val=w.val := by
    change c.mapMatrix (turn (scalarAt ℂ (Cplx A) (ι⊕ι) s))=_
    have hs : c.mapMatrix (scalarAt ℂ (Cplx A) (ι⊕ι) s) = scalarAt ℂ (Cplx A) (ι⊕ι) s := by
      apply Matrix.ext
      intro i j
      change c (((s:ℝ):ℂ) • (1:Matrix (ι⊕ι) (ι⊕ι) (Cplx A)) i j)=_
      apply Cplx.ext <;> by_cases h : i=j <;> simp [Matrix.one_apply,h,scalarAt,c,conjugateAlg,WoodReal.conjugate]
    have hu' : c.mapMatrix (upper (-scalarAt ℂ (Cplx A) (ι⊕ι) s)) =
        upper (-scalarAt ℂ (Cplx A) (ι⊕ι) s) := by
      apply Matrix.ext
      rintro (i|i) (j|j)
      · simp [upper,RingHom.mapMatrix_apply,Matrix.one_apply]
      · change c (-(scalarAt ℂ (Cplx A) (ι⊕ι) s i j))=_
        rw [map_neg]
        exact congrArg Neg.neg (congrFun (congrFun hs i) j)
      · change c 0=0; exact map_zero c
      · simp [upper,RingHom.mapMatrix_apply,Matrix.one_apply]
    have hl' : c.mapMatrix (lower (scalarAt ℂ (Cplx A) (ι⊕ι) s)) =
        lower (scalarAt ℂ (Cplx A) (ι⊕ι) s) := by
      apply Matrix.ext
      rintro (i|i) (j|j)
      · simp [lower,RingHom.mapMatrix_apply,Matrix.one_apply]
      · change c 0=0; exact map_zero c
      · exact congrFun (congrFun hs i) j
      · simp [lower,RingHom.mapMatrix_apply,Matrix.one_apply]
    simp only [turn,map_mul,hu',hl']
    rfl
  change c.mapMatrix ((clutchDiagUnit u 1).val*w.val*(clutchDiagUnit v 1).val*(w⁻¹).val)=_
  rw [map_mul,map_mul,map_mul,conjugate_diag_fixed u 1 hu (map_one _),hw,
    conjugate_diag_fixed v 1 hv (map_one _),conjugate_unit_inv_fixed _ _ hw]
  rfl

private theorem complexifyLaurent_monomial {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (p : E) (k : ℤ) :
    complexifyLaurent (monomial p k) = monomial (Cplx.incl p) k := by
  apply Ell1.ext
  intro l
  rw [complexifyLaurent_apply]
  change cplxInclRingHom ((monomial p k) l) = (monomial (cplxInclRingHom p) k) l
  simp only [monomial,Ell1.add_apply,Ell1.single_apply]
  split_ifs <;> simp only [map_add,map_sub,map_one,map_zero]

private theorem complexifyLaurent_pair {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (p q : E) (k : ℤ) :
    complexifyLaurent (pairMonomial p q k) = pairMonomial (Cplx.incl p) (Cplx.incl q) k := by
  simp only [pairMonomial,map_sub,map_add,map_one,complexifyLaurent_monomial]

private theorem phase_half_exp (t : I) (ht : (t:ℝ)≤1/2) :
    (phaseUnit ⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩).val =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((1:ℤ):ℂ)*((t:ℝ):ℂ)) := by
  change Complex.exp (((Real.pi*(2*(t:ℝ)):ℝ):ℂ)*Complex.I)=_
  congr 1
  push_cast
  ring

private theorem phase_half_exp_inv (t : I) (ht : (t:ℝ)≤1/2) :
    ((phaseUnit ⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩)⁻¹).val =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((-1:ℤ):ℂ)*((t:ℝ):ℂ)) := by
  rw [Units.val_inv_eq_inv_val,phase_half_exp t ht,← Complex.exp_neg]
  congr 1
  push_cast
  ring

omit [NormOneClass A] [CompleteSpace A] in
private theorem matrixComplexEquiv_symm_incl {κ : Type} [Fintype κ] [DecidableEq κ]
    (m : Matrix κ κ A) : matrixComplexEquiv.symm (Cplx.incl m) = m.map inclUnit := rfl

omit [NormOneClass A] [Nonempty ι] in
private theorem eval_real_pair (p : Proj A ι) (n : ℕ) (t : I) (ht : (t:ℝ)≤1/2)
    (k : ℤ) (hk : k=1∨k=(-1)) :
    let z := phaseUnit ⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩
    evalLaurent (complexifyLaurent (clutchLaurent n p k)) ((t:ℝ):LoopCircle) =
      matrixComplexEquiv (fromBlocks (fromBlocks
        (projectionLoopUnit (onProj inclUnit p) (if k=1 then z⁻¹ else z)).val 0 0
        (projectionLoopUnit (onProj inclUnit (reference A ι)) (if k=1 then z else z⁻¹)).val) 0 0
        (1:Matrix (Fin n) (Fin n) (Cplx A))) := by
  dsimp only
  rw [clutchLaurent,complexifyLaurent_pair,pairMonomial,evalLaurent_sub,evalLaurent_add,evalLaurent_one]
  change evalLaurent (monomial (Cplx.incl (positiveClutchProjection n)) k) _ +
    evalLaurent (monomial (Cplx.incl (negativeClutchProjection n p)) (-k)) _ - 1 = _
  rcases hk with rfl|rfl <;>
    rw [evalLaurent_monomial_interval,evalLaurent_monomial_interval] <;>
    first | rw [← phase_half_exp t ht,←phase_half_exp_inv t ht] | rw [neg_neg,←phase_half_exp_inv t ht,←phase_half_exp t ht]
  all_goals
    apply (matrixComplexEquiv (A:=A)).symm.injective
    simp only [AlgEquiv.symm_apply_apply,map_sub,map_add,map_one,map_smul,matrixComplexEquiv_symm_incl]
    apply Matrix.ext
    rintro ((i|i)|i) ((j|j)|j) <;>
      simp [positiveClutchProjection,negativeClutchProjection,projectionLoopUnit,onProj,onMatrix,Matrix.one_apply] <;>
      abel

private theorem homotopy_symm_trans_rel {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D]
    {a b c : C(Z,D)} (l : b.Homotopy a) (m : b.Homotopy c) (x y : Z)
    (hl : ∀ t,l (t,x)=l (t,y)) (hm : ∀ t,m (t,x)=m (t,y)) (s : I) :
    (l.symm.trans m) (s,x)=(l.symm.trans m) (s,y) := by
  simp only [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hl _
  · exact hm _

private theorem homotopy_symm_trans_pred {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D]
    {a b c : C(Z,D)} (l : b.Homotopy a) (m : b.Homotopy c) (x : Z) (P : D→Prop)
    (hl : ∀ t,P (l (t,x))) (hm : ∀ t,P (m (t,x))) (s : I) : P ((l.symm.trans m) (s,x)) := by
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hl _
  · exact hm _

omit [Fintype N] [NormOneClass A] [Nonempty ι] in
private theorem woodSplitHomotopy_reindexed (p : Cubes A ι N) (k : ℕ)
    (K : C(I×(((N→I)⊕Unit)×I),(Matrix (ClutchIndexType ι k) (ClutchIndexType ι k) (Cplx A))ˣ))
    (hK0 : ∀ x z, K (0,x,z) = clutchDiagUnit (clutchDiagUnit
      (projectionLoopUnit (onProj inclUnit (clutchAuxFamily p x)) (phaseUnit z) *
        (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit z))⁻¹) 1) 1)
    (hK1 : ∀ x z,K (1,x,z)=1)
    (hKr : ∀ x∈Cube.boundary N,∀ s z,K (s,.inl x,z)=K (s,.inr (),z))
    (hKf : ∀ x s z,z=0∨z=1 → (conjugateAlg (A:=A)).toRingHom.mapMatrix (K (s,x,z)).val=(K (s,x,z)).val) :
    ∃ H : C(I×(((N→I)⊕Unit)×I),(Matrix (ClutchIndexType ι k) (ClutchIndexType ι k) (Cplx A))ˣ),
      (∀ x z,H (0,x,z)=clutchDiagUnit (clutchDiagUnit
        (projectionLoopUnit (onProj inclUnit (clutchAuxFamily p x)) (phaseUnit z))
        (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit z))⁻¹) 1) ∧
      (∀ x z,H (1,x,z)=1) ∧
      (∀ x∈Cube.boundary N,∀ s z,H (s,.inl x,z)=H (s,.inr (),z)) ∧
      (∀ x s z,z=0∨z=1 → (conjugateAlg (A:=A)).toRingHom.mapMatrix (H (s,x,z)).val=(H (s,x,z)).val) := by
  let T := ClutchIndexType ι k
  let X := (N→I)⊕Unit
  let Z := X×I
  let D := (Matrix T T (Cplx A))ˣ
  let p' : X→Proj (Cplx A) ι := fun x => onProj inclUnit (clutchAuxFamily p x)
  have hp' : Continuous p' := (onProj_continuous (ι:=ι) (inclUnit (A:=A))).comp (continuous_clutchAuxFamily p)
  let V : C(I×Z,D) := ⟨fun w => clutchDiagUnit (Bost.KTheory.rotationUnit w.1
    (projectionLoopUnit (p' w.2.1) (phaseUnit w.2.2))
    (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit w.2.2))⁻¹) 1, by
    have hc := continuous_phaseUnit.comp (continuous_snd.snd : Continuous fun w : I×Z => w.2.2)
    have hu := continuous_projectionLoopUnit.comp ((hp'.comp continuous_snd.fst).prodMk hc)
    have hv := (continuous_projectionLoopUnit (A:=Cplx A) (W:=ι)).comp ((continuous_const : Continuous fun _ : I×Z => onProj inclUnit (reference A ι)).prodMk hc)
    exact continuous_diagUnit.comp ((continuous_rotationUnit.comp (continuous_fst.prodMk (hu.prodMk hv.inv))).prodMk continuous_const)⟩
  have hV0 (w : Z) : V (0,w)=K (0,w) := by
    change clutchDiagUnit (Bost.KTheory.rotationUnit 0 (projectionLoopUnit (p' w.1) (phaseUnit w.2))
      (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit w.2))⁻¹) 1 = _
    rw [rotationUnit_zero,hK0]
  have hV1 (w : Z) : V (1,w)=clutchDiagUnit (clutchDiagUnit
        (projectionLoopUnit (p' w.1) (phaseUnit w.2))
        (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit w.2))⁻¹) 1 := by
    change clutchDiagUnit (Bost.KTheory.rotationUnit 1 _ _) 1 = _
    rw [rotationUnit_one]
  have hVr (x : N→I) (hx : x∈Cube.boundary N) (s z : I) : V (s,.inl x,z)=V (s,.inr (),z) := by
    have he : p' (.inl x)=p' (.inr ()) := congrArg (onProj inclUnit) (p.property x hx)
    change clutchDiagUnit (Bost.KTheory.rotationUnit s (projectionLoopUnit (p' (.inl x)) (phaseUnit z)) _) 1 =
      clutchDiagUnit (Bost.KTheory.rotationUnit s (projectionLoopUnit (p' (.inr ())) (phaseUnit z)) _) 1
    rw [he]
  have hVf (x : X) (s z : I) (hz : z=0∨z=1) :
      (conjugateAlg (A:=A)).toRingHom.mapMatrix (V (s,x,z)).val=(V (s,x,z)).val :=
    conjugate_diag_fixed _ 1 (rotationUnit_fixed s z hz (clutchAuxFamily p x)) (map_one _)
  let a : C(Z,D) := V.comp ⟨fun w => (1,w),continuous_const.prodMk continuous_id⟩
  let b : C(Z,D) := K.comp ⟨fun w => (0,w),continuous_const.prodMk continuous_id⟩
  let l : b.Homotopy a := ⟨V,hV0,fun _=>rfl⟩
  let m : b.Homotopy (ContinuousMap.const Z 1) := ⟨K,fun _=>rfl,fun w=>hK1 w.1 w.2⟩
  let H := l.symm.trans m
  refine ⟨H.toContinuousMap,?_,?_,?_,?_⟩
  · intro x z
    exact (H.apply_zero (x,z)).trans (hV1 (x,z))
  · intro x z
    exact H.apply_one (x,z)
  · intro x hx s z
    exact homotopy_symm_trans_rel l m (.inl x,z) (.inr (),z) (fun t => hVr x hx t z) (fun t => hKr x hx t z) s
  · intro x s z hz
    exact homotopy_symm_trans_pred l m (x,z)
      (fun u : D => (conjugateAlg (A:=A)).toRingHom.mapMatrix u.val=u.val)
      (fun t => hVf x t z hz) (fun t => hKf x t z hz) s


omit [Fintype N] [NormOneClass A] [Nonempty ι] in
private theorem woodSplitHomotopy (p : Cubes A ι N) (n : ℕ)
    (J : C(I×(((N→I)⊕Unit)×I),
      (Matrix ((width ι⊕width ι)⊕Fin n) ((width ι⊕width ι)⊕Fin n) (Cplx A))ˣ))
    (h0 : ∀ x z, (J (0,x,z)).val =
      (paddedUnit (Fin n) (woodClutchUnit z 1 (clutchAuxFamily p x))).val.toBlocks₁₁)
    (h1 : ∀ x z,J (1,x,z)=1)
    (hrel : ∀ x∈Cube.boundary N,∀ s z,J (s,.inl x,z)=J (s,.inr (),z))
    (hfix : ∀ x s z,z=0∨z=1 → (conjugateAlg (A:=A)).toRingHom.mapMatrix (J (s,x,z)).val=(J (s,x,z)).val) :
    let k := Fintype.card ((ι⊕ι)⊕Fin n)
    ∃ H : C(I×(((N→I)⊕Unit)×I),(Matrix (ClutchIndexType ι k) (ClutchIndexType ι k) (Cplx A))ˣ),
      (∀ x z,H (0,x,z)=clutchDiagUnit (clutchDiagUnit
        (projectionLoopUnit (onProj inclUnit (clutchAuxFamily p x)) (phaseUnit z))
        (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit z))⁻¹) 1) ∧
      (∀ x z,H (1,x,z)=1) ∧
      (∀ x∈Cube.boundary N,∀ s z,H (s,.inl x,z)=H (s,.inr (),z)) ∧
      (∀ x s z,z=0∨z=1 → (conjugateAlg (A:=A)).toRingHom.mapMatrix (H (s,x,z)).val=(H (s,x,z)).val) := by
  let k := Fintype.card ((ι⊕ι)⊕Fin n)
  let T := ClutchIndexType ι k
  let X := (N→I)⊕Unit
  let Z := X×I
  let D := (Matrix T T (Cplx A))ˣ
  let e := woodPaddedTopEquiv ι n
  let r := Matrix.reindexRingEquiv (Cplx A) e
  let K : C(I×Z,D) := ⟨fun w => Units.map r.toRingHom.toMonoidHom (J w), by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    exact (Units.continuous_val.comp J.continuous).matrix_submatrix e.symm e.symm⟩
  have hK0 (x : X) (z : I) : K (0,x,z) = clutchDiagUnit (clutchDiagUnit
      (projectionLoopUnit (onProj inclUnit (clutchAuxFamily p x)) (phaseUnit z) *
        (projectionLoopUnit (onProj inclUnit (reference A ι)) (phaseUnit z))⁻¹) 1) 1 := by
    apply Units.ext
    change r (J (0,x,z)).val = _
    rw [h0]
    exact (woodPaddedUnit_upper z (clutchAuxFamily p x) n).trans (by rw [onProj_ref]; rfl)
  have hK1 (x : X) (z : I) : K (1,x,z)=1 := by
    change Units.map r.toRingHom.toMonoidHom (J (1,x,z))=1
    rw [h1,map_one]
  have hKr (x : N→I) (hx : x∈Cube.boundary N) (s z : I) : K (s,.inl x,z)=K (s,.inr (),z) :=
    congrArg (Units.map r.toRingHom.toMonoidHom) (hrel x hx s z)
  have hKf (x : X) (s z : I) (hz : z=0∨z=1) :
      (conjugateAlg (A:=A)).toRingHom.mapMatrix (K (s,x,z)).val=(K (s,x,z)).val := by
    change r ((conjugateAlg (A:=A)).toRingHom.mapMatrix (J (s,x,z)).val) = r (J (s,x,z)).val
    rw [hfix x s z hz]
  exact woodSplitHomotopy_reindexed p k K hK0 hK1 hKr hKf

omit [Fintype N] in
theorem stablyNull_of_woodClutchHomotopy (p : Cubes A ι N) (n : ℕ)
    (J : C(I×(((N→I)⊕Unit)×I),
      (Matrix ((width ι⊕width ι)⊕Fin n) ((width ι⊕width ι)⊕Fin n) (Cplx A))ˣ))
    (h0 : ∀ x z, (J (0,x,z)).val =
      (paddedUnit (Fin n) (woodClutchUnit z 1 (clutchAuxFamily p x))).val.toBlocks₁₁)
    (h1 : ∀ x z,J (1,x,z)=1)
    (hrel : ∀ x∈Cube.boundary N,∀ s z,J (s,.inl x,z)=J (s,.inr (),z))
    (hfix : ∀ x s z,z=0∨z=1 → (conjugateAlg (A:=A)).toRingHom.mapMatrix (J (s,x,z)).val = (J (s,x,z)).val) :
    StablyNull p := by
  obtain ⟨H,hH0,hH1,hHr,hHf⟩ := woodSplitHomotopy p n J h0 h1 hrel hfix
  let k := Fintype.card ((ι⊕ι)⊕Fin n)
  let X := (N→I)⊕Unit
  let T := ClutchIndexType ι k
  let e : (I×X)×I→I×(X×I) := fun w => (w.1.1,w.1.2,w.2)
  have he : Continuous e := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  let φ := matrixComplexEquiv (A:=A) (ι:=T)
  let F : C((I×X)×I,Cplx (Matrix T T A)) :=
    ⟨fun w => φ ((H (e w))⁻¹).val, matrixComplexEquiv_continuous.comp (Units.continuous_val.comp (H.continuous.comp he).inv)⟩
  let G : C((I×X)×I,Cplx (Matrix T T A)) :=
    ⟨fun w => φ (H (e w)).val, matrixComplexEquiv_continuous.comp (Units.continuous_val.comp (H.continuous.comp he))⟩
  have hFfix (w : I×X) (z : I) (hz : z=0∨z=1) : cplxConjugation (F (w,z))=F (w,z) := by
    change cplxConjugation (φ ((H (w.1,w.2,z))⁻¹).val)=φ ((H (w.1,w.2,z))⁻¹).val
    rw [←matrixComplexEquiv_conj]
    exact congrArg φ (conjugate_unit_inv_fixed _ _ (hHf w.2 w.1 z hz))
  have hGfix (w : I×X) (z : I) (hz : z=0∨z=1) : cplxConjugation (G (w,z))=G (w,z) := by
    change cplxConjugation (φ (H (w.1,w.2,z)).val)=φ (H (w.1,w.2,z)).val
    rw [←matrixComplexEquiv_conj]
    exact congrArg φ (hHf w.2 w.1 z hz)
  let f := halfLoopFamily F (fun w=>hFfix w 0 (Or.inl rfl)) (fun w=>hFfix w 1 (Or.inr rfl))
  let g := halfLoopFamily G (fun w=>hGfix w 0 (Or.inl rfl)) (fun w=>hGfix w 1 (Or.inr rfl))
  have hf : Continuous f := continuous_halfLoopFamily _ _ _
  have hg : Continuous g := continuous_halfLoopFamily _ _ _
  have hfg (w : I×X) : f w*g w=1 := by
    apply halfLoopFamily_mul_one
    intro t
    change φ ((H (w.1,w.2,t))⁻¹).val * φ (H (w.1,w.2,t)).val = 1
    rw [←map_mul,Units.inv_mul,map_one]
  have hgf (w : I×X) : g w*f w=1 := by
    apply halfLoopFamily_mul_one
    intro t
    change φ (H (w.1,w.2,t)).val * φ ((H (w.1,w.2,t))⁻¹).val = 1
    rw [←map_mul,Units.mul_inv,map_one]
  have hf0 (x : X) : f (0,x)=evalLaurent (complexifyLaurent (clutchLaurent k (clutchAuxFamily p x) 1)) := by
    apply halfLoopFamily_eq_realLaurent
    intro t ht
    let z : I := ⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩
    rw [eval_real_pair _ _ _ ht 1 (Or.inl rfl)]
    change φ ((H (0,x,z))⁻¹).val = _
    rw [hH0]
    rfl
  have hg0 (x : X) : g (0,x)=evalLaurent (complexifyLaurent (clutchLaurent k (clutchAuxFamily p x) (-1))) := by
    apply halfLoopFamily_eq_realLaurent
    intro t ht
    let z : I := ⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩
    rw [eval_real_pair _ _ _ ht (-1) (Or.inr rfl)]
    change φ (H (0,x,z)).val = _
    rw [hH0]
    rfl
  have hf1 (x : X) : f (1,x)=1 := by
    apply halfLoopFamily_one
    intro t
    change φ ((H (1,x,t))⁻¹).val = 1
    rw [hH1,inv_one]
    exact map_one φ
  have hg1 (x : X) : g (1,x)=1 := by
    apply halfLoopFamily_one
    intro t
    change φ (H (1,x,t)).val = 1
    rw [hH1]
    exact map_one φ
  have hrel' (x : N→I) (hx : x∈Cube.boundary N) (s : I) :
      f (s,.inl x)=f (s,.inr ()) ∧ g (s,.inl x)=g (s,.inr ()) := by
    constructor
    · apply halfLoopFamily_parameter_eq
      intro t
      change φ ((H (s,.inl x,t))⁻¹).val=φ ((H (s,.inr (),t))⁻¹).val
      rw [hHr x hx]
    · apply halfLoopFamily_parameter_eq
      intro t
      change φ (H (s,.inl x,t)).val=φ (H (s,.inr (),t)).val
      rw [hHr x hx]
  have hfr : ∀ w t, cplxConjugation (f w (-t)) = f w t :=
    halfLoopFamily_reality F (fun w=>hFfix w 0 (Or.inl rfl)) (fun w=>hFfix w 1 (Or.inr rfl))
  have hgr : ∀ w t, cplxConjugation (g w (-t)) = g w t :=
    halfLoopFamily_reality G (fun w=>hGfix w 0 (Or.inl rfl)) (fun w=>hGfix w 1 (Or.inr rfl))
  clear_value f g
  exact stablyNull_of_real_laurentClutch p k hf hg hfg hgf hfr hgr hf0 hg0 hf1 hg1 hrel'

end Bost.KTheory.WoodClutchLaurent
