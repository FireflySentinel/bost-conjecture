module

public import Bost.KTheory.WoodClutchProjection
public import Bost.KTheory.ComplexClutch
public import Bost.KTheory.ClutchToeplitzEnd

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
section Complex

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]

local notation "Rg" => Matrix μ μ D
local notation "Lg" => Matrix (μ⊕μ) (μ⊕μ) D

def rawRotationUnit (z t : I) : (Matrix (W×Fin 3) (W×Fin 3) D)ˣ where
  val := skron (𝕜:=ℂ) 1 (rotation z t)
  inv := skron (𝕜:=ℂ) 1 (rotation z t)ᴴ
  val_inv := by rw [skron_mul,Matrix.one_mul,rotation_inv_right,clutch_skron_identity]
  inv_val := by rw [skron_mul,Matrix.one_mul,rotation_inv_left,clutch_skron_identity]

def woodRotationUnit (z t : I) : Rgˣ :=
  Units.map (Matrix.reindexRingEquiv D (WoodProjection.shuffle (ι:=ι))).toRingHom.toMonoidHom (rawRotationUnit z t)

private theorem rawRotation_intertwines (z t : I) (p : Proj D ι) :
    (rawRotationUnit z t).val * clutchRaw z 0 p = clutchRaw z t p * (rawRotationUnit z t).val := by
  have h : rotation z t * initial = clutchP z t * rotation z t := by
    rw [clutchP,Matrix.mul_assoc (rotation z t * initial),rotation_inv_left,Matrix.mul_one]
  have hc : rotation z t * (1-initial) = (1-clutchP z t) * rotation z t := by
    rw [mul_sub,sub_mul,Matrix.mul_one,Matrix.one_mul,h]
  change skron (𝕜:=ℂ) (1 : Matrix W W D) (rotation z t) *
      (skron p.val (clutchP z 0) + skron (base ι D) (1-clutchP z 0)) =
    (skron p.val (clutchP z t) + skron (base ι D) (1-clutchP z t)) *
      skron (𝕜:=ℂ) (1 : Matrix W W D) (rotation z t)
  rw [clutchP_zero, mul_add, add_mul, skron_mul, skron_mul, skron_mul, skron_mul,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,h,hc]

theorem woodRotation_intertwines (z t : I) (p : Proj D ι) :
    (woodRotationUnit z t).val * (clutchProj z 0 p).val =
      (clutchProj z t p).val * (woodRotationUnit z t).val := by
  let f := Matrix.reindexRingEquiv D (WoodProjection.shuffle (ι:=ι))
  change f (rawRotationUnit z t).val * f (clutchRaw z 0 p) =
    f (clutchRaw z t p) * f (rawRotationUnit z t).val
  rw [←map_mul,←map_mul,rawRotation_intertwines]

theorem woodRotation_conjugation (z t : I) (p : Proj D ι) :
    clutchConjugation (woodRotationUnit z t) (clutchProj z 0 p).val =
      (clutchProj z t p).val := by
  rw [clutchConjugation,woodRotation_intertwines,mul_assoc,Units.mul_inv,Matrix.mul_one]

theorem woodRotation_zero (z : I) : woodRotationUnit (D:=D) (ι:=ι) z 0 = 1 := by
  apply Units.ext
  change Matrix.reindexRingEquiv D WoodProjection.shuffle (skron (𝕜:=ℂ) (1 : Matrix W W D) (rotation z 0)) = _
  rw [rotation_zero,clutch_skron_identity,map_one]
  rfl

def woodDifferenceUnit (z t : I) (p : Proj D ι) : Lgˣ :=
  let T := clutchTurnUnit (1-(clutchProj z 0 p).val)
  T * clutchDiagUnit (woodRotationUnit z t) 1 * T⁻¹

theorem differenceUnit_conjugation (z t : I) (p : Proj D ι) :
    clutchConjugation (woodDifferenceUnit z t p) (base μ D) =
      (projectionDifference (clutchProj z t p) (clutchProj z 0 p)).val := by
  let q := (clutchProj z 0 p).val
  let T := clutchTurnUnit (1-q)
  have hq : q*q=q := (clutchProj z 0 p).property
  have h : clutchConjugation T (fromBlocks q 0 0 (1-q)) = base μ D :=
    difference_self hq
  have hh : clutchConjugation T⁻¹ (base μ D) = fromBlocks q 0 0 (1-q) := by
    rw [←h,clutchConjugation_inv_cancel]
  rw [woodDifferenceUnit,clutchConjugation_mul,clutchConjugation_mul]
  change clutchConjugation T (clutchConjugation (clutchDiagUnit (woodRotationUnit z t) 1)
    (clutchConjugation T⁻¹ (base μ D))) = _
  rw [hh,clutchConjugation_diagUnit,woodRotation_conjugation]
  simp only [clutchConjugation,Units.val_one,inv_one,Matrix.one_mul,Matrix.mul_one]
  rfl

end Complex

local notation "R" => Matrix μ μ (Cplx A)
local notation "L" => Matrix (μ⊕μ) (μ⊕μ) (Cplx A)

section ComplexRelative
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
local notation "Rg" => Matrix μ μ D
local notation "Lg" => Matrix (μ⊕μ) (μ⊕μ) D
def relativeClutchUnit (z t : I) (p : Proj D ι) : Lgˣ :=
  woodDifferenceUnit z t (p) *
    (woodDifferenceUnit z t (reference D ι))⁻¹

theorem relativeClutchUnit_ref (z t : I) : relativeClutchUnit (D:=D) (ι:=ι) z t (reference D ι) = 1 :=
  mul_inv_cancel _

theorem relativeClutchUnit_zero (z : I) (p : Proj D ι) : relativeClutchUnit z 0 p = 1 := by
  have h (v : Proj D ι) : woodDifferenceUnit z 0 v = 1 := by
    unfold woodDifferenceUnit
    rw [woodRotation_zero]
    have hh : clutchDiagUnit (1:Rgˣ) (1:Rgˣ) = 1 := Units.ext fromBlocks_one
    rw [hh]
    dsimp only
    rw [mul_one,mul_inv_cancel]
  simp [relativeClutchUnit,h]

theorem relativeClutchUnit_conjugation (z t : I) (p : Proj D ι) :
    (relativeClutchUnit z t p).val * base μ D =
      (projectionDifference (clutchProj z t p) (clutchProj z 0 p)).val * (relativeClutchUnit z t p).val := by
  let u := woodDifferenceUnit z t (reference D ι)
  have h : clutchConjugation u (base μ D) = base μ D := by
    rw [show u=woodDifferenceUnit z t (reference D ι) from rfl,
      differenceUnit_conjugation]
    simp only [clutchProj_ref,projectionDifference_self]
    rfl
  have h' : clutchConjugation u⁻¹ (base μ D) = base μ D := by
    have hh := congrArg (clutchConjugation u⁻¹) h
    rw [clutchConjugation_inv_cancel] at hh
    exact hh.symm
  have he : clutchConjugation (relativeClutchUnit z t p) (base μ D) = (projectionDifference (clutchProj z t p) (clutchProj z 0 p)).val := by
    rw [relativeClutchUnit,clutchConjugation_mul]
    change clutchConjugation _ (clutchConjugation u⁻¹ (base μ D)) = _
    rw [h',differenceUnit_conjugation]
  have hh := congrArg (fun x : Lg => x*(relativeClutchUnit z t p).val) he
  simpa [clutchConjugation,mul_assoc] using hh


end ComplexRelative

def woodClutchUnit (z t : I) (p : Proj A ι) : Lˣ :=
  relativeClutchUnit z t (onProj inclUnit p)

theorem woodClutchUnit_ref (z t : I) : woodClutchUnit (A:=A) (ι:=ι) z t (reference A ι)=1 := by
  unfold woodClutchUnit
  rw [onProj_ref,relativeClutchUnit_ref]

theorem woodClutchUnit_zero (z : I) (p : Proj A ι) : woodClutchUnit z 0 p=1 := relativeClutchUnit_zero _ _

set_option backward.isDefEq.respectTransparency true in
theorem woodClutchUnit_conjugation (z t : I) (p : Proj A ι) :
    (woodClutchUnit z t p).val * base μ (Cplx A) = (clutchDifference z t p).val * (woodClutchUnit z t p).val :=
  relativeClutchUnit_conjugation (D:=Cplx A) (ι:=ι) z t (onProj inclUnit p)

section Continuous

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
local notation "Rg" => Matrix μ μ D

private theorem continuous_rawRotationUnit :
    Continuous fun z : I×I => rawRotationUnit (D:=D) (ι:=ι) z.1 z.2 := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun z : I×I => skron (𝕜:=ℂ) (1 : Matrix W W D) (rotation z.1 z.2)
  exact continuous_skron continuous_const continuous_rotation

theorem continuous_woodRotationUnit :
    Continuous fun z : I×I => woodRotationUnit (D:=D) (ι:=ι) z.1 z.2 := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun z : I×I => (rawRotationUnit z.1 z.2).val.submatrix
    (WoodProjection.shuffle (ι:=ι)).symm (WoodProjection.shuffle (ι:=ι)).symm
  exact (Units.continuous_val.comp (continuous_rawRotationUnit (D:=D) (ι:=ι))).matrix_submatrix _ _

private theorem continuous_woodDifferenceUnit :
    Continuous fun w : I×(I×Proj D ι) => woodDifferenceUnit w.1 w.2.1 w.2.2 := by
  have hq : Continuous fun w : I×(I×Proj D ι) =>
      (clutchProj w.1 0 w.2.2).val :=
    continuous_subtype_val.comp (continuous_clutchProj_of (D:=D)
      (z:=fun w : I×(I×Proj D ι) => w.1) (t:=fun _ => 0) (p:=fun w => w.2.2)
      continuous_fst continuous_const continuous_snd.snd)
  have ht : Continuous fun w : I×(I×Proj D ι) => clutchTurnUnit (1-(clutchProj w.1 0 w.2.2).val) :=
    (continuous_turnUnit (A:=D) (κ:=μ)).comp (continuous_const.sub hq)
  let harg : I×(I×Proj D ι) → I×I := fun w => (w.1,w.2.1)
  have hargc : Continuous harg := continuous_fst.prodMk continuous_snd.fst
  have hr : Continuous fun w : I×(I×Proj D ι) => woodRotationUnit (D:=D) (ι:=ι) w.1 w.2.1 := by
    change Continuous ((fun z : I×I => woodRotationUnit (D:=D) (ι:=ι) z.1 z.2) ∘ harg)
    exact (continuous_woodRotationUnit (D:=D) (ι:=ι)).comp hargc
  have hd : Continuous fun w : I×(I×Proj D ι) => clutchDiagUnit (woodRotationUnit w.1 w.2.1) (1:Rgˣ) :=
    (continuous_diagUnit (A:=D) (κ:=μ) (τ:=μ)).comp (hr.prodMk (continuous_const : Continuous fun _ : I×(I×Proj D ι) => (1:Rgˣ)))
  exact (ht.mul hd).mul ht.inv

theorem continuous_relativeClutchUnit :
    Continuous fun w : I×(I×Proj D ι) => relativeClutchUnit w.1 w.2.1 w.2.2 := by
  exact continuous_woodDifferenceUnit.mul ((continuous_woodDifferenceUnit.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))).inv)

end Continuous

set_option backward.isDefEq.respectTransparency true in
theorem continuous_woodClutchUnit [CompleteSpace A] :
    Continuous fun w : I×(I×Proj A ι) => woodClutchUnit w.1 w.2.1 w.2.2 := by
  let P : I×(I×Proj A ι) → I×(I×Proj (Cplx A) ι) := fun w => (w.1,w.2.1,onProj inclUnit w.2.2)
  have hp : Continuous P := continuous_fst.prodMk
    (continuous_snd.fst.prodMk ((onProj_continuous (ι:=ι) (inclUnit (A:=A))).comp continuous_snd.snd))
  change Continuous ((fun w : I×(I×Proj (Cplx A) ι) => relativeClutchUnit w.1 w.2.1 w.2.2) ∘ P)
  have hh := (continuous_relativeClutchUnit (D:=Cplx A) (ι:=ι)).comp hp
  exact hh


theorem fixed_unit_inv {D : Type*} [Ring D] (c : D→+*D) (u : Dˣ)
    (h : c u.val=u.val) : c (u⁻¹).val=(u⁻¹).val := by
  have hu : Units.map c.toMonoidHom u=u := Units.ext h
  have hu' := congrArg (fun w : Dˣ => (w⁻¹).val) hu
  rw [←map_inv] at hu'
  change c (u⁻¹).val=(u⁻¹).val at hu'
  exact hu'

theorem fixed_fromBlocks {D : Type*} [Ring D] {κ τ : Type}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (c : D→+*D) (u : Matrix κ κ D) (v : Matrix τ τ D)
    (hu : c.mapMatrix u=u) (hv : c.mapMatrix v=v) :
    c.mapMatrix (fromBlocks u 0 0 v)=fromBlocks u 0 0 v := by
  apply Matrix.ext
  rintro (i|i) (j|j)
  · exact congrFun (congrFun hu i) j
  · change c 0=0; exact map_zero c
  · change c 0=0; exact map_zero c
  · exact congrFun (congrFun hv i) j

private theorem fixed_turn_val {D : Type*} [Ring D] {κ : Type} [Fintype κ] [DecidableEq κ]
    (c : D→+*D) (x : Matrix κ κ D) (hx : c.mapMatrix x=x) :
    c.mapMatrix (turn x) = turn x := by
  have hu : c.mapMatrix (upper (-x))=upper (-x) := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · simp [upper,RingHom.mapMatrix_apply,Matrix.one_apply]
    · change c (-(x i j)) = -(x i j)
      rw [map_neg]
      exact congrArg Neg.neg (congrFun (congrFun hx i) j)
    · change c 0=0; exact map_zero c
    · simp [upper,RingHom.mapMatrix_apply,Matrix.one_apply]
  have hl : c.mapMatrix (lower x)=lower x := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · simp [lower,RingHom.mapMatrix_apply,Matrix.one_apply]
    · change c 0=0; exact map_zero c
    · exact congrFun (congrFun hx i) j
    · simp [lower,RingHom.mapMatrix_apply,Matrix.one_apply]
  simp only [turn,map_mul,hu,hl]

theorem reindex_mapMatrix {D : Type*} [Ring D] {κ τ : Type}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (c : D→+*D)
    (e : κ ≃ τ) (x : Matrix κ κ D) :
    c.mapMatrix (Matrix.reindexRingEquiv D e x) =
      Matrix.reindexRingEquiv D e (c.mapMatrix x) := rfl

private theorem rotation_real (z t : I) (hz : z=0 ∨ z=1) (i j : Fin 3) :
    (rotation z t i j).im=0 := by
  rcases hz with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
    simp [WoodScalarClutch.rotation,cosPart_phase_zero,cosPart_phase_one]

theorem woodRotation_fixed (z t : I) (hz : z=0 ∨ z=1) :
    (conjugateAlg (A:=A)).toRingHom.mapMatrix (woodRotationUnit (ι:=ι) z t).val =
      (woodRotationUnit z t).val := by
  let c := (conjugateAlg (A:=A)).toRingHom
  let f := Matrix.reindexRingEquiv (Cplx A) (WoodProjection.shuffle (ι:=ι))
  change c.mapMatrix (f (rawRotationUnit z t).val) = f (rawRotationUnit z t).val
  rw [reindex_mapMatrix]
  apply congrArg f
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  change c ((rotation z t k l) • (1 : Matrix W W (Cplx A)) i j) =
    (rotation z t k l) • (1 : Matrix W W (Cplx A)) i j
  apply Cplx.ext
  · rfl
  · change -(((rotation z t k l) • (1 : Matrix W W (Cplx A)) i j)).im =
      (((rotation z t k l) • (1 : Matrix W W (Cplx A)) i j)).im
    rw [Cplx.smul_im,rotation_real z t hz]
    by_cases h : i=j <;> simp [Matrix.one_apply,h]

private theorem clutchProj_zero_fixed (z : I) (p : Proj A ι) :
    (conjugateAlg (A:=A)).toRingHom.mapMatrix (clutchProj z 0 (onProj inclUnit p)).val =
      (clutchProj z 0 (onProj inclUnit p)).val := by
  have h₀ := clutchProj_tzero (D:=Cplx A) (ι:=ι) z (onProj inclUnit p)
  have h₁ := clutchProj_tzero (D:=Cplx A) (ι:=ι) 1 (onProj inclUnit p)
  have he := h₀.trans (h₁.symm.trans (clutchProj_zone (A:=A) (ι:=ι) 0 p))
  rw [he]
  apply Matrix.ext
  intro i j
  exact conjugate_inclUnit _

private theorem differenceUnit_fixed_of {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
    (c : D→+*D) (z t : I) (p : Proj D ι)
    (hq : c.mapMatrix (clutchProj z 0 p).val=(clutchProj z 0 p).val)
    (hr : c.mapMatrix (woodRotationUnit (D:=D) (ι:=ι) z t).val=(woodRotationUnit z t).val) :
    c.mapMatrix (woodDifferenceUnit z t p).val=(woodDifferenceUnit z t p).val := by
  let Q := (clutchProj z 0 p).val
  let T := clutchTurnUnit (1-Q)
  let Tmat := Matrix μ μ D
  let u := woodRotationUnit (D:=D) (ι:=ι) z t
  have hT : c.mapMatrix T.val=T.val := by
    change c.mapMatrix (turn (1-Q))=turn (1-Q)
    apply fixed_turn_val
    rw [map_sub,map_one,hq]
  have hd : c.mapMatrix (clutchDiagUnit u (1:Tmatˣ)).val=(clutchDiagUnit u (1:Tmatˣ)).val :=
    fixed_fromBlocks c u.val (1:Tmat) hr (map_one (c.mapMatrix (m:=μ)))
  change c.mapMatrix (T.val*(clutchDiagUnit u (1:Tmatˣ)).val*(T⁻¹).val)=_
  rw [map_mul,map_mul,hT,hd,fixed_unit_inv _ _ hT]
  try rfl

private theorem relativeClutchUnit_fixed_of {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
    (c : D→+*D) (z t : I) (p : Proj D ι)
    (hp : c.mapMatrix (woodDifferenceUnit z t p).val=(woodDifferenceUnit z t p).val)
    (hq : c.mapMatrix (woodDifferenceUnit z t (reference D ι)).val=(woodDifferenceUnit z t (reference D ι)).val) :
    c.mapMatrix (relativeClutchUnit z t p).val=(relativeClutchUnit z t p).val := by
  change c.mapMatrix ((woodDifferenceUnit z t p).val*((woodDifferenceUnit z t (reference D ι))⁻¹).val)=_
  rw [map_mul,hp,fixed_unit_inv _ _ hq]
  try rfl

theorem woodClutchUnit_fixed (z t : I) (p : Proj A ι) (hz : z=0 ∨ z=1) :
    (conjugateAlg (A:=A)).toRingHom.mapMatrix (woodClutchUnit z t p).val = (woodClutchUnit z t p).val := by
  let c := (conjugateAlg (A:=A)).toRingHom
  have h (q : Proj A ι) := differenceUnit_fixed_of c z t (onProj inclUnit q)
    (clutchProj_zero_fixed z q) (woodRotation_fixed z t hz)
  have href := h (reference A ι)
  rw [onProj_ref] at href
  exact relativeClutchUnit_fixed_of c z t (onProj inclUnit p) (h p) href

theorem paddedUnit_fixed {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    (c : D→+*D) (u : (Matrix (τ⊕τ) (τ⊕τ) D)ˣ)
    (hu : c.mapMatrix u.val=u.val) :
    c.mapMatrix (paddedUnit κ u).val=(paddedUnit κ u).val := by
  let f := Matrix.reindexRingEquiv D (interleave τ κ).symm
  change c.mapMatrix (f (fromBlocks u.val 0 0 1))=f (fromBlocks u.val 0 0 1)
  rw [reindex_mapMatrix,fixed_fromBlocks c _ _ hu (map_one _)]


end Bost.KTheory.WoodClutchTransport
