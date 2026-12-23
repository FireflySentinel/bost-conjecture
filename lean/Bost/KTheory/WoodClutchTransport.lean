module

public import Bost.KTheory.WoodClutchTransportCore

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Analytic
open Bost.KTheory.WoodProjection Bost.KTheory.WoodScalarClutch Bost.KTheory.WoodClutchProjection

namespace Bost.KTheory.WoodClutchTransport

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {ι : Type} [Fintype ι] [DecidableEq ι]

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

local notation "W" => ι⊕ι
local notation "μ" => width ι ⊕ width ι
local notation "R" => Matrix μ μ (Cplx A)
local notation "L" => Matrix (μ⊕μ) (μ⊕μ) (Cplx A)

private theorem turn_diag_upper {D : Type*} [Ring D] {κ : Type} [Fintype κ] [DecidableEq κ]
    (q : Matrix κ κ D) (hq : q*q=q) (u : (Matrix κ κ D)ˣ)
    (hu : u.val*q=q*u.val) :
    (clutchTurnUnit (1-q)*clutchDiagUnit u 1*(clutchTurnUnit (1-q))⁻¹).val.toBlocks₁₁ =
      q*u.val + (1-q) := by
  change (turn (1-q) * fromBlocks u.val 0 0 1 * ((clutchTurnUnit (1-q))⁻¹).val).toBlocks₁₁ = _
  rw [turn_idem (comp_idem hq),clutch_turnUnit_inv_idem (comp_idem hq)]
  simp only [sub_sub_cancel,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.mul_one,zero_add,add_zero,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.toBlocks_fromBlocks₁₁]
  have he : q*(u.val*q)=q*u.val := by rw [hu,←mul_assoc,hq]
  rw [mul_assoc q u.val q,he,comp_idem hq]

section ComplexEndpoint
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
local notation "Rg" => Matrix μ μ D
private theorem differenceUnit_commutes_top (z : I) (p : Proj D ι) :
    (woodDifferenceUnit z 1 p).val * base μ D =
      base μ D * (woodDifferenceUnit z 1 p).val := by
  apply clutchConjugation_fixed
  rw [differenceUnit_conjugation,clutchProj_tone,projectionDifference_self]
  rfl

private theorem differenceUnit_upper (z : I) (p : Proj D ι) :
    (woodDifferenceUnit z 1 p).val.toBlocks₁₁ =
      (clutchProj z 0 p).val * (woodRotationUnit z 1).val + (1-(clutchProj z 0 p).val) := by
  unfold woodDifferenceUnit
  apply turn_diag_upper _ (clutchProj z 0 p).property
  rw [woodRotation_intertwines,clutchProj_tone]

private theorem differenceUnit_upper_inv (z : I) (p : Proj D ι) :
    ((woodDifferenceUnit z 1 p)⁻¹).val.toBlocks₁₁ =
      (clutchProj z 0 p).val * ((woodRotationUnit z 1)⁻¹).val + (1-(clutchProj z 0 p).val) := by
  let q := (clutchProj z 0 p).val
  let u := woodRotationUnit (ι:=ι) (D:=D) z 1
  let T := clutchTurnUnit (1-q)
  have h : (woodDifferenceUnit z 1 p)⁻¹ = T*clutchDiagUnit u⁻¹ 1*T⁻¹ := by
    change (T*clutchDiagUnit u 1*T⁻¹)⁻¹ = _
    have hd : (clutchDiagUnit u (1:Rgˣ))⁻¹ = clutchDiagUnit u⁻¹ 1 := Units.ext rfl
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,hd,mul_assoc]
  rw [h]
  apply turn_diag_upper _ (clutchProj z 0 p).property
  have hcomm : u.val*q=q*u.val := by
    rw [show u.val=(woodRotationUnit z 1).val from rfl,woodRotation_intertwines z 1 p,clutchProj_tone]
  calc
    (u⁻¹).val*q = (u⁻¹).val*q*(u.val*(u⁻¹).val) := by rw [Units.mul_inv,Matrix.mul_one]
    _ = (u⁻¹).val*(q*u.val)*(u⁻¹).val := by simp only [mul_assoc]
    _ = (u⁻¹).val*(u.val*q)*(u⁻¹).val := by rw [←hcomm]
    _ = q*(u⁻¹).val := by rw [←mul_assoc (u⁻¹).val u.val q,Units.inv_mul,Matrix.one_mul]

end ComplexEndpoint

section ComplexRaw
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
omit [CompleteSpace D] in
theorem relativeClutchUnit_upper_raw (z : I) (p : Proj D ι) :
    (relativeClutchUnit z 1 p).val.toBlocks₁₁ =
      ((clutchProj z 0 (p)).val*(woodRotationUnit z 1).val +
        (1-(clutchProj z 0 (p)).val)) *
      ((clutchProj z 0 (reference D ι)).val*((woodRotationUnit z 1)⁻¹).val +
        (1-(clutchProj z 0 (reference D ι)).val)) := by
  unfold relativeClutchUnit
  rw [Units.val_mul,upperProduct (differenceUnit_commutes_top z _) (inverse_commutes _ (differenceUnit_commutes_top z _)),
    differenceUnit_upper,differenceUnit_upper_inv]

end ComplexRaw

def woodClutchIndices (ι : Type) :
    (width ι ⊕ width ι) ≃ ((ι⊕ι)⊕(ι⊕ι))⊕(ι⊕ι) :=
  (WoodProjection.shuffle (ι:=ι)).symm.trans
    { toFun := fun x => if x.2=1 then .inl (.inl x.1) else if x.2=0 then .inl (.inr x.1) else .inr x.1
      invFun := Sum.elim (Sum.elim (fun i => (i,1)) (fun i => (i,0))) (fun i => (i,2))
      left_inv := by rintro ⟨i,k⟩; fin_cases k <;> rfl
      right_inv := by rintro ((i|i)|i) <;> rfl }

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem woodIndices_raw₁ (i : ι⊕ι) :
    (WoodProjection.shuffle (ι:=ι)).symm ((woodClutchIndices ι).symm (.inl (.inl i))) = (i,1) := by
  unfold woodClutchIndices
  exact (WoodProjection.shuffle (ι:=ι)).symm_apply_apply (i,1)
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem woodIndices_raw₂ (i : ι⊕ι) :
    (WoodProjection.shuffle (ι:=ι)).symm ((woodClutchIndices ι).symm (.inl (.inr i))) = (i,0) := by
  unfold woodClutchIndices
  exact (WoodProjection.shuffle (ι:=ι)).symm_apply_apply (i,0)
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem woodIndices_raw₃ (i : ι⊕ι) :
    (WoodProjection.shuffle (ι:=ι)).symm ((woodClutchIndices ι).symm (.inr i)) = (i,2) := by
  unfold woodClutchIndices
  exact (WoodProjection.shuffle (ι:=ι)).symm_apply_apply (i,2)

def phaseUnit (z : I) : ℂˣ :=
  ⟨phase z,star (phase z),phase_normsq z,(mul_comm _ _).trans (phase_normsq z)⟩

def diag3 {D : Type*} [Ring D] (a b c : Matrix W W D) :
    Matrix ((W⊕W)⊕W) ((W⊕W)⊕W) D :=
  fromBlocks (fromBlocks a 0 0 b) 0 0 c

omit [Fintype ι] in
private theorem diag3_one {D : Type*} [Ring D] : diag3 (ι:=ι) (1:Matrix W W D) 1 1=1 := by
  simp [diag3,fromBlocks_one]

omit [Fintype ι] [DecidableEq ι] in
private theorem diag3_add {D : Type*} [Ring D] (a b c a' b' c' : Matrix W W D) :
    diag3 a b c + diag3 a' b' c'=diag3 (a+a') (b+b') (c+c') := by
  simp [diag3,fromBlocks_add]

private theorem diag3_mul {D : Type*} [Ring D] (a b c a' b' c' : Matrix W W D) :
    diag3 a b c * diag3 a' b' c'=diag3 (a*a') (b*b') (c*c') := by
  simp [diag3,fromBlocks_multiply]

omit [Fintype ι] [DecidableEq ι] in
private theorem diag3_sub {D : Type*} [Ring D] (a b c a' b' c' : Matrix W W D) :
    diag3 a b c - diag3 a' b' c'=diag3 (a-a') (b-b') (c-c') := by
  apply Matrix.ext
  rintro ((i|i)|i) ((j|j)|j) <;> simp [diag3]

section Reindex
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
private theorem rotation_reindex (z : I) :
    Matrix.reindexRingEquiv D (woodClutchIndices ι) (woodRotationUnit z 1).val =
      diag3 ((phase z) • (1:Matrix W W D)) 1 ((star (phase z)) • 1) := by
  apply Matrix.ext
  rintro ((i|i)|i) ((j|j)|j)
  all_goals
    change skron (𝕜:=ℂ) (1:Matrix W W D) (rotation z 1) _ _ = _
    rw [rotation_one]
    simp [skron_apply,diag3]

private theorem rotation_inv_reindex (z : I) :
    Matrix.reindexRingEquiv D (woodClutchIndices ι) ((woodRotationUnit z 1)⁻¹).val =
      diag3 ((star (phase z)) • (1:Matrix W W D)) 1 ((phase z) • 1) := by
  apply Matrix.ext
  rintro ((i|i)|i) ((j|j)|j)
  all_goals
    change skron (𝕜:=ℂ) (1:Matrix W W D) (rotation z 1)ᴴ _ _ = _
    rw [rotation_one,Matrix.diagonal_conjTranspose]
    simp [skron_apply,diag3]

private theorem clutchProj_initial_reindex (z : I) (p : Proj D ι) :
    Matrix.reindexRingEquiv D (woodClutchIndices ι) (clutchProj z 0 p).val =
      diag3 p.val p.val (base ι D) := by
  apply Matrix.ext
  rintro ((i|i)|i) ((j|j)|j)
  all_goals
    change (skron (𝕜:=ℂ) p.val (clutchP z 0) +
      skron (𝕜:=ℂ) (base ι D) (1-clutchP z 0) : Matrix (W×Fin 3) (W×Fin 3) D) _ _ = _
    rw [clutchP_zero]
    simp [skron_apply,WoodScalarClutch.initial,Matrix.sub_apply,diag3]

end Reindex

section ComplexUpper
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
omit [CompleteSpace D] in
theorem relativeClutchUnit_upper (z : I) (p : Proj D ι) :
    Matrix.reindexRingEquiv D (woodClutchIndices ι) (relativeClutchUnit z 1 p).val.toBlocks₁₁ =
      fromBlocks (fromBlocks
        ((projectionLoopUnit (p) (phaseUnit z)).val *
          ((projectionLoopUnit (reference D ι) (phaseUnit z))⁻¹).val) 0 0 1) 0 0 1 := by
  let P := p
  let q := reference D ι
  let f := Matrix.reindexRingEquiv D (woodClutchIndices ι)
  rw [relativeClutchUnit_upper_raw,map_mul]
  change f ((clutchProj z 0 P).val*(woodRotationUnit z 1).val + (1-(clutchProj z 0 P).val)) *
    f ((clutchProj z 0 (reference D ι)).val*((woodRotationUnit z 1)⁻¹).val +
      (1-(clutchProj z 0 (reference D ι)).val)) = _
  rw [map_add,map_add,map_mul,map_mul,map_sub,map_sub,map_one,
    clutchProj_initial_reindex,clutchProj_initial_reindex,rotation_reindex,rotation_inv_reindex]
  rw [← diag3_one,diag3_mul,diag3_mul,diag3_sub,diag3_sub,diag3_add,diag3_add,diag3_mul]
  simp only [mul_smul_comm,Matrix.mul_one,add_sub_cancel,diag3]
  have he : ((star (phase z)) • (base ι D) + (1-base ι D)) *
      ((phase z) • (base ι D) + (1-base ι D)) = 1 := by
    change ((projectionLoopUnit q (phaseUnit z))⁻¹).val * (projectionLoopUnit q (phaseUnit z)).val = 1
    exact Units.inv_mul _
  rw [he]
  rfl


end ComplexUpper

set_option backward.isDefEq.respectTransparency true in
theorem woodClutchUnit_upper [CompleteSpace A] (z : I) (p : Proj A ι) :
    Matrix.reindexRingEquiv (Cplx A) (woodClutchIndices ι) (woodClutchUnit z 1 p).val.toBlocks₁₁ =
      fromBlocks (fromBlocks
        ((projectionLoopUnit (onProj inclUnit p) (phaseUnit z)).val *
          ((projectionLoopUnit (reference (Cplx A) ι) (phaseUnit z))⁻¹).val) 0 0 1) 0 0 1 :=
  relativeClutchUnit_upper (D:=Cplx A) (ι:=ι) z (onProj inclUnit p)

def woodPaddedTopEquiv (ι : Type) [Fintype ι] (n : ℕ) :
    ((width ι⊕width ι)⊕Fin n) ≃ ClutchIndexType ι (Fintype.card ((ι⊕ι)⊕Fin n)) :=
  ((Equiv.sumCongr (woodClutchIndices ι) (Equiv.refl (Fin n))).trans
    (Equiv.sumAssoc ((ι⊕ι)⊕(ι⊕ι)) (ι⊕ι) (Fin n))).trans
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ((ι⊕ι)⊕Fin n)))


private theorem woodPadded_reindex {D : Type*} [Ring D] (n : ℕ)
    (v : Matrix μ μ D) (w : Matrix (W⊕W) (W⊕W) D)
    (hv : Matrix.reindexRingEquiv D (woodClutchIndices ι) v = fromBlocks w 0 0 (1:Matrix W W D)) :
    Matrix.reindexRingEquiv D (woodPaddedTopEquiv ι n) (fromBlocks v 0 0 (1:Matrix (Fin n) (Fin n) D)) =
      fromBlocks w 0 0 1 := by
  let e := Equiv.sumCongr (woodClutchIndices ι) (Equiv.refl (Fin n))
  let d₁ := Equiv.sumAssoc ((ι⊕ι)⊕(ι⊕ι)) (ι⊕ι) (Fin n)
  let d₂ := Equiv.sumCongr (Equiv.refl (W⊕W)) (Fintype.equivFin (W⊕Fin n))
  have he (v : Matrix μ μ D) :
      Matrix.reindexRingEquiv D e (fromBlocks v 0 0 (1 : Matrix (Fin n) (Fin n) D)) =
        fromBlocks (Matrix.reindexRingEquiv D (woodClutchIndices ι) v) 0 0 1 := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> rfl
  have hd₁ (v : Matrix (W⊕W) (W⊕W) D) :
      Matrix.reindexRingEquiv D d₁ (fromBlocks (fromBlocks v 0 0 (1:Matrix W W D)) 0 0
        (1:Matrix (Fin n) (Fin n) D)) = fromBlocks v 0 0 (fromBlocks 1 0 0 1) := by
    apply Matrix.ext
    rintro (i|(i|i)) (j|(j|j)) <;> rfl
  have hd₂ (v : Matrix (W⊕W) (W⊕W) D) :
      Matrix.reindexRingEquiv D d₂ (fromBlocks v 0 0 (1:Matrix (W⊕Fin n) (W⊕Fin n) D)) =
        fromBlocks v 0 0 1 := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> try rfl
    change (1:Matrix (W⊕Fin n) (W⊕Fin n) D) ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm j) = _
    simp [Matrix.one_apply]
  change Matrix.reindexRingEquiv D ((e.trans d₁).trans d₂) _ = _
  rw [←Matrix.reindexRingEquiv_trans_reindexRingEquiv,←Matrix.reindexRingEquiv_trans_reindexRingEquiv]
  rw [RingEquiv.trans_apply,RingEquiv.trans_apply,he,hv,hd₁,fromBlocks_one,hd₂]

set_option backward.isDefEq.respectTransparency true in
theorem woodPaddedUnit_upper [CompleteSpace A] (z : I) (p : Proj A ι) (n : ℕ) :
    Matrix.reindexRingEquiv (Cplx A) (woodPaddedTopEquiv ι n)
      (paddedUnit (Fin n) (woodClutchUnit z 1 p)).val.toBlocks₁₁ =
      fromBlocks (fromBlocks
        ((projectionLoopUnit (onProj inclUnit p) (phaseUnit z)).val *
          ((projectionLoopUnit (reference (Cplx A) ι) (phaseUnit z))⁻¹).val) 0 0 1) 0 0 1 := by
  rw [paddedUnit_upper (A:=Cplx A) (τ:=μ) (κ:=Fin n)]
  exact woodPadded_reindex (D:=Cplx A) n _ _ (woodClutchUnit_upper z p)

end Bost.KTheory.WoodClutchTransport
