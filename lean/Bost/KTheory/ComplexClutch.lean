module

public import Bost.KTheory.ProjectionClutch
public import Bost.KTheory.StableNull
public import Bost.TopK.Sized
public import Bost.BottInst

@[expose] public section

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency true
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.KTheory

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "μ" => Next ℂ ι
local notation "R" => Matrix μ μ A
local notation "L" => Matrix (μ ⊕ μ) (μ ⊕ μ) A

def clutchConjugation {D : Type*} [Ring D] (u : Dˣ) (p : D) : D :=
  u.val * p * (u⁻¹).val

theorem clutchConjugation_mul {D : Type*} [Ring D] (u v : Dˣ) (p : D) :
    clutchConjugation (u*v) p = clutchConjugation u (clutchConjugation v p) := by
  simp only [clutchConjugation, Units.val_mul, _root_.mul_inv_rev, mul_assoc]

theorem clutchConjugation_inv_cancel {D : Type*} [Ring D] (u : Dˣ) (p : D) :
    clutchConjugation u⁻¹ (clutchConjugation u p) = p := by
  rw [← clutchConjugation_mul, inv_mul_cancel]
  simp [clutchConjugation]

theorem clutchConjugation_sub_one {D : Type*} [Ring D] (u : Dˣ) (p : D) :
    clutchConjugation u (1-p) = 1 - clutchConjugation u p := by
  simp [clutchConjugation, mul_sub, sub_mul]

theorem clutchConjugation_fixed {D : Type*} [Ring D] (u : Dˣ) (p : D)
    (h : clutchConjugation u p = p) : u.val * p = p * u.val := by
  have he := congrArg (fun x : D => x*u.val) h
  simpa [clutchConjugation, mul_assoc] using he

def clutchTurnUnit {D : Type*} [Ring D] {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : Matrix κ κ D) : (Matrix (κ ⊕ κ) (κ ⊕ κ) D)ˣ where
  val := turn x
  inv := turn (-x)
  val_inv := turn_cancel x
  inv_val := by simpa using turn_cancel (-x)

def clutchDiagUnit {D : Type*} [Ring D] {κ τ : Type}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (u : (Matrix κ κ D)ˣ) (v : (Matrix τ τ D)ˣ) :
    (Matrix (κ ⊕ τ) (κ ⊕ τ) D)ˣ where
  val := fromBlocks u.val 0 0 v.val
  inv := fromBlocks (u⁻¹).val 0 0 (v⁻¹).val
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one, Units.mul_inv]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one, Units.inv_mul]

theorem clutchConjugation_diagUnit {D : Type*} [Ring D] {κ τ : Type}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (u : (Matrix κ κ D)ˣ) (v : (Matrix τ τ D)ˣ) (p : Matrix κ κ D) (q : Matrix τ τ D) :
    clutchConjugation (clutchDiagUnit u v) (fromBlocks p 0 0 q) =
      fromBlocks (clutchConjugation u p) 0 0 (clutchConjugation v q) := by
  simp [clutchConjugation, clutchDiagUnit, fromBlocks_multiply]

theorem clutch_skron_identity {κ τ : Type} [DecidableEq κ] [DecidableEq τ] :
    skron (𝕜 := ℂ) (1 : Matrix κ κ A) (1 : Matrix τ τ ℂ) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
    simp [skron_apply, Matrix.one_apply, h₁, h₂]

private def argY (r : BR ℂ) : Matrix (Fin (BottData.c ℂ)) (Fin (BottData.c ℂ)) ℂ :=
  1 + ((ramp (-r.2) : ℝ) : ℂ) • (BottData.Y r.1 - 1)

private def argY' (r : BR ℂ) : Matrix (Fin (BottData.c ℂ)) (Fin (BottData.c ℂ)) ℂ :=
  1 + ((ramp (-r.2) : ℝ) : ℂ) • (BottData.Y' r.1 - 1)

private def scalarUnit (r : BR ℂ) : (Matrix (BI ℂ) (BI ℂ) ℂ)ˣ where
  val := Matrix.compRingEquiv (Fin 2) (Fin (BottData.c ℂ)) ℂ (wMat (argY r) (argY' r))
  inv := Matrix.compRingEquiv (Fin 2) (Fin (BottData.c ℂ)) ℂ (wInv (argY r) (argY' r))
  val_inv := by rw [← map_mul, wMat_mul_wInv, map_one]
  inv_val := by rw [← map_mul, wInv_mul_wMat, map_one]

private theorem scalarUnit_conj (r : BR ℂ) :
    clutchConjugation (scalarUnit r) (bottE0 ℂ) = bottE ℂ r := by
  change Matrix.compRingEquiv _ _ _ (wMat _ _) *
      Matrix.compRingEquiv _ _ _ !![1, 0; 0, 0] *
      Matrix.compRingEquiv _ _ _ (wInv _ _) = _
  rw [← map_mul, ← map_mul]
  rfl

private theorem wMat_diag {D : Type*} [Ring D] {a b : D} (h : a*b=1) (h' : b*a=1) :
    wMat a b = !![a,0;0,b] := by
  simp only [wMat, Matrix.mul_fin_two]
  congr! <;> simp [h,h']

private theorem scalarUnit_ramp_zero (r : BR ℂ) (h : ramp (-r.2) = 0) : scalarUnit r = 1 := by
  apply Units.ext
  have ha : argY r = 1 := by simp [argY, h]
  have hb : argY' r = 1 := by simp [argY', h]
  change Matrix.compRingEquiv _ _ _ (wMat (argY r) (argY' r)) = 1
  rw [ha,hb,wMat_diag (one_mul _) (one_mul _), ← Matrix.one_fin_two, map_one]

private theorem scalarUnit_Y_one (r : BR ℂ) (h : 1 ≤ ‖r.1‖) : scalarUnit r = 1 := by
  apply Units.ext
  have ha : argY r = 1 := by rw [argY, BottData.one_of_large _ h, sub_self, smul_zero, add_zero]
  have hb : argY' r = 1 := by rw [argY', BottData.one_of_large' _ h, sub_self, smul_zero, add_zero]
  change Matrix.compRingEquiv _ _ _ (wMat (argY r) (argY' r)) = 1
  rw [ha,hb,wMat_diag (one_mul _) (one_mul _), ← Matrix.one_fin_two, map_one]

private theorem scalarUnit_ramp_one (r : BR ℂ) (h : ramp (-r.2) = 1) :
    (scalarUnit r).val = Matrix.compRingEquiv _ _ _
      !![BottData.Y r.1, 0; 0, BottData.Y' r.1] := by
  have ha : argY r = BottData.Y r.1 := by simp [argY,h]
  have hb : argY' r = BottData.Y' r.1 := by simp [argY',h]
  change Matrix.compRingEquiv _ _ _ (wMat (argY r) (argY' r)) = _
  rw [ha,hb,wMat_diag (BottData.mul_Y' _) (BottData.Y'_mul _)]

private def productReference : R :=
  skron (𝕜 := ℂ) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A) (bottE0 ℂ)

private theorem productReference_idem :
    productReference (ι := ι) (A := A) * productReference = productReference := by
  simp [productReference, skron_mul, bottE0_idem]

private theorem productUnit_mul_aux (p : Proj A ι)
    (u v : Matrix (BI ℂ) (BI ℂ) ℂ) (h : u*v=1) :
    (skron (𝕜 := ℂ) p.val u + skron (𝕜 := ℂ) (1-p.val) 1) * (skron (𝕜 := ℂ) p.val v + skron (𝕜 := ℂ) (1-p.val) 1) = 1 := by
  have hp : p.val*(1-p.val)=0 := by rw [mul_sub,mul_one,p.property,sub_self]
  have hq : (1-p.val)*p.val=0 := by rw [sub_mul,one_mul,p.property,sub_self]
  rw [add_mul, mul_add, mul_add,
    skron_mul p.val p.val u v,
    skron_mul p.val (1-p.val) u 1,
    skron_mul (1-p.val) p.val 1 v,
    skron_mul (1-p.val) (1-p.val) 1 1]
  simp only [p.property, comp_idem p.property,hp,hq,skron_zero,h,
    Matrix.mul_one,Matrix.one_mul,zero_add,add_zero]
  rw [← skron_add, add_sub_cancel, clutch_skron_identity]

private def productUnit (r : BR ℂ) (p : Proj A ι) : Rˣ where
  val := skron (𝕜 := ℂ) p.val (scalarUnit r).val + skron (𝕜 := ℂ) (1-p.val) 1
  inv := skron (𝕜 := ℂ) p.val ((scalarUnit r)⁻¹).val + skron (𝕜 := ℂ) (1-p.val) 1
  val_inv := productUnit_mul_aux p _ _ (Units.mul_inv _)
  inv_val := productUnit_mul_aux p _ _ (Units.inv_mul _)

private theorem productUnit_one (r : BR ℂ) (p : Proj A ι) (h : scalarUnit r = 1) :
    productUnit r p = 1 := by
  apply Units.ext
  change skron (𝕜 := ℂ) p.val (scalarUnit r).val + skron (𝕜 := ℂ) (1-p.val) 1 = _
  rw [h, Units.val_one, ← skron_add, add_sub_cancel, clutch_skron_identity]
  rfl

private theorem productUnit_conjugation (v : Euclid (B ℂ)) (p : Proj A ι) :
    clutchConjugation (productUnit (coord ℂ v) p) (productReference (A := A) (ι := ι)) = product v p := by
  have hp : p.val*(1-p.val)=0 := by rw [mul_sub,mul_one,p.property,sub_self]
  have hq : (1-p.val)*p.val=0 := by rw [sub_mul,one_mul,p.property,sub_self]
  change (skron (𝕜 := ℂ) p.val (scalarUnit (coord ℂ v)).val +
    skron (𝕜 := ℂ) (1-p.val) 1) * skron (𝕜 := ℂ) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A) (bottE0 ℂ) *
    (skron (𝕜 := ℂ) p.val ((scalarUnit (coord ℂ v))⁻¹).val +
    skron (𝕜 := ℂ) (1-p.val) 1) = _
  simp only [mul_add,add_mul,skron_mul,Matrix.mul_one,
    Matrix.one_mul,p.property,comp_idem p.property,hp,hq,skron_zero,zero_add,add_zero]
  rw [show (scalarUnit (coord ℂ v)).val * bottE0 ℂ * ((scalarUnit (coord ℂ v))⁻¹).val =
    bottE ℂ (coord ℂ v) from scalarUnit_conj _]
  rfl

private def differenceUnit (v : Euclid (B ℂ)) (p q : Proj A ι) : Lˣ :=
  clutchTurnUnit (1-product v q) * clutchDiagUnit (productUnit (coord ℂ v) p) (productUnit (coord ℂ v) q) *
    (clutchTurnUnit (1-productReference (ι := ι) (A := A)))⁻¹

private theorem startingBlock :
    clutchConjugation (clutchTurnUnit (1-productReference (ι := ι) (A := A)))⁻¹ (base μ A) =
      fromBlocks (productReference (ι := ι) (A := A)) 0 0 (1-productReference) := by
  have h : clutchConjugation (clutchTurnUnit (1-productReference (ι := ι) (A := A)))
      (fromBlocks productReference 0 0 (1-productReference)) = base μ A :=
    difference_self productReference_idem
  rw [← h, clutchConjugation_inv_cancel]

private theorem differenceUnit_conjugation (v : Euclid (B ℂ)) (p q : Proj A ι) :
    clutchConjugation (differenceUnit v p q) (base μ A) = difference (product v p) (product v q) := by
  rw [differenceUnit, clutchConjugation_mul, clutchConjugation_mul, startingBlock, clutchConjugation_diagUnit,
    productUnit_conjugation, clutchConjugation_sub_one, productUnit_conjugation]
  rfl

private def bottClutchUnit (v : Euclid (B ℂ)) (p : Proj A ι) : Lˣ :=
  differenceUnit v p (reference A ι) * (differenceUnit v (reference A ι) (reference A ι))⁻¹

private theorem bottClutchUnit_ref (v : Euclid (B ℂ)) : bottClutchUnit v (reference A ι) = 1 :=
  mul_inv_cancel _

private theorem bottClutchUnit_conjugation (v : Euclid (B ℂ)) (p : Proj A ι) :
    (bottClutchUnit v p).val * base μ A = (bott v p).val * (bottClutchUnit v p).val := by
  let u := differenceUnit v (reference A ι) (reference A ι)
  have h : clutchConjugation u (base μ A) = base μ A :=
    (differenceUnit_conjugation v _ _).trans (difference_self (product_idem _ _))
  have h' : clutchConjugation u⁻¹ (base μ A) = base μ A := by
    have hh := congrArg (clutchConjugation u⁻¹) h
    rw [clutchConjugation_inv_cancel] at hh
    exact hh.symm
  have he : clutchConjugation (bottClutchUnit v p) (base μ A) = (bott v p).val := by
    rw [bottClutchUnit, clutchConjugation_mul, h']
    exact differenceUnit_conjugation v _ _
  have hh := congrArg (fun x : L => x*(bottClutchUnit v p).val) he
  simpa [clutchConjugation, mul_assoc] using hh

private theorem bottClutchUnit_trivial (v : Euclid (B ℂ)) (p : Proj A ι)
    (h : scalarUnit (coord ℂ v) = 1) : bottClutchUnit v p = 1 := by
  unfold bottClutchUnit differenceUnit
  rw [productUnit_one _ p h, productUnit_one _ (reference A ι) h]
  exact mul_inv_cancel _

private theorem continuous_argY : Continuous argY :=
  continuous_const.add ((Complex.continuous_ofReal.comp (continuous_ramp.comp continuous_snd.neg)).smul
    (BottData.cont_Y.comp continuous_fst |>.sub continuous_const))

private theorem continuous_argY' : Continuous argY' :=
  continuous_const.add ((Complex.continuous_ofReal.comp (continuous_ramp.comp continuous_snd.neg)).smul
    (BottData.cont_Y'.comp continuous_fst |>.sub continuous_const))

private theorem continuous_scalarUnit : Continuous scalarUnit := by
  have h1 : Continuous fun r => (!![1, argY r; 0, 1] :
      Matrix (Fin 2) (Fin 2) (Matrix (Fin (BottData.c ℂ)) (Fin (BottData.c ℂ)) ℂ)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_argY
  have h2 : Continuous fun r => (!![1, 0; -argY' r, 1] :
      Matrix (Fin 2) (Fin 2) (Matrix (Fin (BottData.c ℂ)) (Fin (BottData.c ℂ)) ℂ)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_argY'.neg
  have hw : Continuous fun r => wMat (argY r) (argY' r) :=
    ((h1.mul h2).mul h1).mul continuous_const
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun r => Matrix.compRingEquiv _ _ _ (wMat (argY r) (argY' r))
  apply continuous_matrix
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact (hw.matrix_elem i k).matrix_elem j l

variable [CompleteSpace A]

omit [CompleteSpace A] in
private theorem continuous_skron {κ τ Z : Type*} [TopologicalSpace Z]
    {p : Z → Matrix κ κ A} {e : Z → Matrix τ τ ℂ} (hp : Continuous p) (he : Continuous e) :
    Continuous fun z => skron (𝕜 := ℂ) (p z) (e z) := by
  apply continuous_matrix
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact (he.matrix_elem j l).smul (hp.matrix_elem i k)

private theorem continuous_productUnit :
    Continuous fun z : BR ℂ × Proj A ι => productUnit z.1 z.2 := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun z : BR ℂ × Proj A ι =>
    skron (𝕜 := ℂ) z.2.val (scalarUnit z.1).val + skron (𝕜 := ℂ) (1-z.2.val) 1
  have hp : Continuous fun z : BR ℂ × Proj A ι => z.2.val := continuous_subtype_val.comp continuous_snd
  exact (continuous_skron hp (Units.continuous_val.comp (continuous_scalarUnit.comp continuous_fst))).add
    (continuous_skron (continuous_const.sub hp) continuous_const)

omit [NormedAlgebra ℂ A] in
theorem continuous_turnUnit {κ : Type} [Fintype κ] [DecidableEq κ] :
    Continuous (clutchTurnUnit (D := A) (κ := κ)) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun x : Matrix κ κ A => turn x
  exact continuous_turn continuous_id

omit [NormedAlgebra ℂ A] in
theorem continuous_diagUnit {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] :
    Continuous fun z : (Matrix κ κ A)ˣ × (Matrix τ τ A)ˣ => clutchDiagUnit z.1 z.2 := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact (Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
    (Units.continuous_val.comp continuous_snd)

private theorem continuous_differenceUnit :
    Continuous fun z : Euclid (B ℂ) × Proj A ι × Proj A ι => differenceUnit z.1 z.2.1 z.2.2 := by
  have hcoord := (coord ℂ).continuous.comp
    (continuous_fst : Continuous fun z : Euclid (B ℂ) × Proj A ι × Proj A ι => z.1)
  have hp := (continuous_productUnit (A := A) (ι := ι)).comp (hcoord.prodMk continuous_snd.fst)
  have hq := (continuous_productUnit (A := A) (ι := ι)).comp (hcoord.prodMk continuous_snd.snd)
  have hProd : Continuous fun z : Euclid (B ℂ) × Proj A ι × Proj A ι => product z.1 z.2.2 :=
    continuous_product continuous_snd.snd continuous_fst
  have hc : Continuous (fun z : Euclid (B ℂ) × Proj A ι × Proj A ι => (1 : R) - product z.1 z.2.2) :=
    continuous_const.sub hProd
  have hturn := (continuous_turnUnit (A := A) (κ := μ)).comp hc
  exact (hturn.mul (continuous_diagUnit.comp (hp.prodMk hq))).mul continuous_const

private theorem continuous_bottClutchUnit :
    Continuous fun z : Euclid (B ℂ) × Proj A ι => bottClutchUnit z.1 z.2 :=
  (continuous_differenceUnit.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).mul
    ((continuous_differenceUnit.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).inv)

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem clutch_diagUnit_mul {κ τ : Type} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] (u u' : (Matrix κ κ A)ˣ) (v v' : (Matrix τ τ A)ˣ) :
    clutchDiagUnit u v * clutchDiagUnit u' v' = clutchDiagUnit (u*u') (v*v') := by
  apply Units.ext
  simp [clutchDiagUnit, fromBlocks_multiply]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem clutch_diagUnit_inv {κ τ : Type} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] (u : (Matrix κ κ A)ˣ) (v : (Matrix τ τ A)ˣ) :
    (clutchDiagUnit u v)⁻¹ = clutchDiagUnit u⁻¹ v⁻¹ := by
  apply Units.ext
  rfl

omit [CompleteSpace A] in
private theorem differenceUnit_outer (v : Euclid (B ℂ)) (p q : Proj A ι) (h : 1 ≤ ‖v‖) :
    differenceUnit v p q =
      clutchTurnUnit (1-productReference (ι := ι) (A := A)) *
        clutchDiagUnit (productUnit (coord ℂ v) p) (productUnit (coord ℂ v) q) *
          (clutchTurnUnit (1-productReference (ι := ι) (A := A)))⁻¹ := by
  rw [differenceUnit, product_outer h]
  rfl

theorem clutch_turnUnit_inv_idem {D : Type*} [Ring D] {κ : Type}
    [Fintype κ] [DecidableEq κ] {x : Matrix κ κ D} (h : x*x=x) :
    ((clutchTurnUnit x)⁻¹).val = fromBlocks (1-x) x (-x) (1-x) := by
  change turn (-x) = _
  simp [turn,upper,lower,fromBlocks_multiply,h,sub_eq_add_neg,add_mul,add_comm]

omit [CompleteSpace A] in
private theorem bottClutchUnit_upper (v : Euclid (B ℂ)) (p : Proj A ι) (h : 1 ≤ ‖v‖) :
    (bottClutchUnit v p).val.toBlocks₁₁ =
      productReference (ι := ι) (A := A) * (productUnit (coord ℂ v) p).val *
        ((productUnit (coord ℂ v) (reference A ι))⁻¹).val + (1-productReference) := by
  let q := productReference (ι := ι) (A := A)
  let u := productUnit (coord ℂ v) p
  let w := productUnit (coord ℂ v) (reference A ι)
  let t := clutchTurnUnit (1-q)
  have hr : bottClutchUnit v p = t * clutchDiagUnit (u*w⁻¹) 1 * t⁻¹ := by
    rw [bottClutchUnit, differenceUnit_outer v p _ h, differenceUnit_outer v _ _ h]
    change (t * clutchDiagUnit u w * t⁻¹) * (t * clutchDiagUnit w w * t⁻¹)⁻¹ = _
    calc
      _ = t * (clutchDiagUnit u w * (clutchDiagUnit w w)⁻¹) * t⁻¹ := by group
      _ = _ := by rw [clutch_diagUnit_inv, clutch_diagUnit_mul, mul_inv_cancel]
  have hq : q*q=q := productReference_idem
  have hu : clutchConjugation u q = q := by
    rw [productUnit_conjugation, product_outer h]
    rfl
  have hw : clutchConjugation w q = q := by
    rw [productUnit_conjugation, product_outer h]
    rfl
  have hw' : clutchConjugation w⁻¹ q = q := by
    have hh := congrArg (clutchConjugation w⁻¹) hw
    rw [clutchConjugation_inv_cancel] at hh
    exact hh.symm
  have hc : clutchConjugation (u*w⁻¹) q = q := by rw [clutchConjugation_mul, hw', hu]
  have hcomm := clutchConjugation_fixed (u*w⁻¹) q hc
  rw [hr]
  change (turn (1-q) * fromBlocks (u*w⁻¹).val 0 0 1 * ((clutchTurnUnit (1-q))⁻¹).val).toBlocks₁₁ = _
  rw [turn_idem (comp_idem hq), clutch_turnUnit_inv_idem (comp_idem hq)]
  simp only [sub_sub_cancel,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.mul_one,zero_add,add_zero,Matrix.neg_mul,Matrix.mul_neg,
    neg_neg,Matrix.toBlocks_fromBlocks₁₁]
  have he : q * ((u*w⁻¹).val * q) = q * (u*w⁻¹).val := by
    rw [hcomm, ← mul_assoc, hq]
  rw [mul_assoc q (u*w⁻¹).val q, he, comp_idem hq]
  simp [q,u,w,mul_assoc]

def clutchIndices (ι : Type) : Next ℂ ι ≃ (ι ⊕ ι) ⊕ (ι ⊕ ι) where
  toFun x := if x.2.1 = 0 then Sum.inl x.1 else Sum.inr x.1
  invFun := Sum.elim (fun i => (i, (0,0))) (fun i => (i, (1,0)))
  left_inv := by
    rintro ⟨i,k,l⟩
    fin_cases k <;> fin_cases l <;> rfl
  right_inv := by
    rintro (i|i) <;> rfl

def circleUnit (r : Fin 1 → ℝ) : ℂˣ where
  val := Bott.circle r
  inv := star (Bott.circle r)
  val_inv := Bott.circle_inv r
  inv_val := (mul_comm _ _).trans (Bott.circle_inv r)

def projectionLoopUnit {W : Type} [Fintype W] [DecidableEq W]
    (p : Proj A W) (z : ℂˣ) : (Matrix (W ⊕ W) (W ⊕ W) A)ˣ where
  val := z.val • p.val + (1-p.val)
  inv := (z⁻¹).val • p.val + (1-p.val)
  val_inv := by
    have hp : p.val*(1-p.val)=0 := by rw [mul_sub,mul_one,p.property,sub_self]
    have hq : (1-p.val)*p.val=0 := by rw [sub_mul,one_mul,p.property,sub_self]
    simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,p.property,
      comp_idem p.property,hp,hq,smul_zero,add_zero,zero_add]
    rw [← mul_smul, Units.inv_mul, one_smul]
    exact add_sub_cancel p.val 1
  inv_val := by
    have hp : p.val*(1-p.val)=0 := by rw [mul_sub,mul_one,p.property,sub_self]
    have hq : (1-p.val)*p.val=0 := by rw [sub_mul,one_mul,p.property,sub_self]
    simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,p.property,
      comp_idem p.property,hp,hq,smul_zero,add_zero,zero_add]
    rw [← mul_smul, Units.mul_inv, one_smul]
    exact add_sub_cancel p.val 1

omit [CompleteSpace A] in
private theorem productReference_reindex :
    Matrix.reindexRingEquiv A (clutchIndices ι) (productReference (A := A) (ι := ι)) = base (ι ⊕ ι) A := by
  apply Matrix.ext
  rintro (i|i) (j|j)
  all_goals
    change skron (𝕜 := ℂ) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A) (bottE0 ℂ) _ _ = _
    by_cases h : i = j <;> simp [clutchIndices, skron_apply, bottE0, Matrix.comp_apply, base, h]

omit [CompleteSpace A] in
private theorem productUnit_reindex (r : BR ℂ) (p : Proj A ι) (h : ramp (-r.2)=1) :
    Units.map (Matrix.reindexRingEquiv A (clutchIndices ι)).toRingHom.toMonoidHom (productUnit r p) =
      clutchDiagUnit (projectionLoopUnit p (circleUnit r.1)) (projectionLoopUnit p (circleUnit r.1)⁻¹) := by
  apply Units.ext
  apply Matrix.ext
  rintro (i|i) (j|j)
  all_goals
    change (skron (𝕜 := ℂ) p.val (scalarUnit r).val + skron (𝕜 := ℂ) (1-p.val) 1 : R) _ _ = _
    rw [scalarUnit_ramp_one r h]
    by_cases hij : i = j <;>
      simp [clutchIndices, skron_apply, Matrix.comp_apply, clutchDiagUnit,
        projectionLoopUnit, circleUnit, hij] <;> rfl

omit [CompleteSpace A] in
private theorem bottClutchUnit_loop (v : Euclid (B ℂ)) (p : Proj A ι) (h : 1 ≤ ‖v‖)
    (hr : ramp (-(coord ℂ v).2)=1) :
    Matrix.reindexRingEquiv A (clutchIndices ι) (bottClutchUnit v p).val.toBlocks₁₁ =
      fromBlocks ((projectionLoopUnit p (circleUnit (coord ℂ v).1)).val *
        ((projectionLoopUnit (reference A ι) (circleUnit (coord ℂ v).1))⁻¹).val) 0 0 1 := by
  let f := Matrix.reindexRingEquiv A (clutchIndices ι)
  let z := circleUnit (coord ℂ v).1
  have hu := congrArg (fun u : (Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) A)ˣ => u.val)
    (productUnit_reindex (coord ℂ v) p hr)
  have hw := congrArg (fun u : (Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) A)ˣ =>
    (u⁻¹).val) (productUnit_reindex (coord ℂ v) (reference A ι) hr)
  change f (productUnit (coord ℂ v) p).val = _ at hu
  change f ((productUnit (coord ℂ v) (reference A ι))⁻¹).val = _ at hw
  rw [bottClutchUnit_upper v p h]
  change f (productReference * (productUnit (coord ℂ v) p).val *
    ((productUnit (coord ℂ v) (reference A ι))⁻¹).val + (1-productReference)) = _
  rw [map_add,map_mul,map_mul,map_sub,map_one,productReference_reindex,hu,hw]
  have he : (1 : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) A) -
      base (ι ⊕ ι) A = fromBlocks 0 0 0 1 := by
    rw [base, ← Matrix.fromBlocks_one]
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [Matrix.one_apply]
  rw [he]
  change fromBlocks (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A) 0 0 0 *
    fromBlocks _ 0 0 _ * fromBlocks _ 0 0 _ + fromBlocks 0 0 0 1 = _
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.one_mul, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero]

def paddedUnit {τ : Type} [Fintype τ] [DecidableEq τ] (κ : Type) [Fintype κ] [DecidableEq κ] (u : (Matrix (τ⊕τ) (τ⊕τ) A)ˣ) :
    (Matrix ((τ ⊕ κ) ⊕ (τ ⊕ κ)) ((τ ⊕ κ) ⊕ (τ ⊕ κ)) A)ˣ :=
  Units.map (Matrix.reindexRingEquiv A (interleave τ κ).symm).toRingHom.toMonoidHom
    (clutchDiagUnit u 1)

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem paddedUnit_one {τ : Type} [Fintype τ] [DecidableEq τ] (κ : Type) [Fintype κ] [DecidableEq κ] :
    paddedUnit (A := A) (τ := τ) κ 1 = 1 := by
  apply Units.ext
  change Matrix.reindexRingEquiv A (interleave τ κ).symm (fromBlocks 1 0 0 1) = _
  rw [Matrix.fromBlocks_one,map_one]
  rfl

omit [NormedAlgebra ℂ A] in
theorem continuous_paddedUnit {τ : Type} [Fintype τ] [DecidableEq τ] (κ : Type) [Fintype κ] [DecidableEq κ] :
    Continuous (paddedUnit (A := A) (τ := τ) κ) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun u : (Matrix (τ⊕τ) (τ⊕τ) A)ˣ => (fromBlocks u.val 0 0 (1 : Matrix (κ⊕κ) (κ⊕κ) A)).submatrix
    (interleave τ κ) (interleave τ κ)
  exact (Units.continuous_val.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix _ _

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem paddedUnit_intertwines_aux {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    (u : (Matrix (τ⊕τ) (τ⊕τ) A)ˣ) (q : Proj A τ)
    (hu : u.val * base τ A = q.val * u.val) :
    (paddedUnit κ u).val * base (τ ⊕ κ) A =
      (blockSum q (reference A κ)).val * (paddedUnit κ u).val := by
  let f := Matrix.reindexRingEquiv A (interleave τ κ).symm
  have hb : f (fromBlocks (base τ A) 0 0 (base κ A)) = base (τ ⊕ κ) A := base_sum A
  have he : fromBlocks u.val 0 0 (1 : Matrix (κ⊕κ) (κ⊕κ) A) *
      fromBlocks (base τ A) 0 0 (base κ A) =
      fromBlocks q.val 0 0 (base κ A) * fromBlocks u.val 0 0 (1 : Matrix (κ⊕κ) (κ⊕κ) A) := by
    simp [fromBlocks_multiply,hu]
  change f (fromBlocks u.val 0 0 1) * base (τ ⊕ κ) A =
    f (fromBlocks q.val 0 0 (base κ A)) * f (fromBlocks u.val 0 0 1)
  rw [← hb, ← map_mul, ← map_mul]
  exact congrArg f he

omit [CompleteSpace A] in
private theorem paddedUnit_intertwines (κ : Type) [Fintype κ] [DecidableEq κ]
    (v : Euclid (B ℂ)) (p : Proj A ι) :
    (paddedUnit κ (bottClutchUnit v p)).val * base (μ ⊕ κ) A =
      (blockSum (bott v p) (reference A κ)).val * (paddedUnit κ (bottClutchUnit v p)).val :=
  paddedUnit_intertwines_aux _ _ (bottClutchUnit_conjugation v p)

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem paddedUnit_upper {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    (u : (Matrix (τ⊕τ) (τ⊕τ) A)ˣ) :
    (paddedUnit κ u).val.toBlocks₁₁ = fromBlocks u.val.toBlocks₁₁ 0 0 (1 : Matrix κ κ A) := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> try rfl
  change (1 : Matrix (κ⊕κ) (κ⊕κ) A) (.inl i) (.inl j) = (1 : Matrix κ κ A) i j
  simp [Matrix.one_apply]

def cubeCircle (t : I) : ℂˣ := circleUnit (fun _ => 2*(2*(t : ℝ)-1))

def clutchCube {N : Type} (s : I) (z : (N → I) × I) : (N ⊕ B ℂ) → I :=
  Sum.elim z.1 (Sum.elim (fun _ => z.2) (fun _ => unitInterval.symm s))

private def clutchVec (s t : I) : Euclid (B ℂ) :=
  expand 1 (Sum.elim (fun _ => t) (fun _ => unitInterval.symm s))

theorem continuous_clutchCube {N : Type} :
    Continuous fun w : I × ((N → I) × I) => clutchCube w.1 w.2 := by
  apply continuous_pi
  rintro (i|(i|i))
  · exact (continuous_apply i).comp continuous_snd.fst
  · exact continuous_snd.snd
  · exact unitInterval.continuous_symm.comp continuous_fst

private theorem clutchVec_coord (s t : I) :
    coord ℂ (clutchVec s t) = ((fun _ => 2*(2*(t:ℝ)-1)), 2*(2*(1-(s:ℝ))-1)) := by
  apply Prod.ext
  · funext i
    change 2 * ((2 * (t : ℝ) - 1) * 1) = _
    ring
  · change 2 * ((2 * (1-(s:ℝ)) - 1) * 1) = _
    ring

private theorem clutchVec_zero (t : I) : scalarUnit (coord ℂ (clutchVec 0 t)) = 1 := by
  apply scalarUnit_ramp_zero
  rw [clutchVec_coord]
  apply ramp_of_le
  norm_num

private theorem clutchVec_one (t : I) : ramp (-(coord ℂ (clutchVec 1 t)).2) = 1 := by
  rw [clutchVec_coord]
  apply ramp_of_ge
  norm_num

private theorem clutchVec_top (t : I) : 1 ≤ ‖clutchVec 1 t‖ := by
  apply le_trans _ (norm_le_pi_norm _ (Sum.inr ()))
  norm_num [clutchVec, expand, unitInterval.symm]

private theorem clutchVec_side (s t : I) (h : t=0 ∨ t=1) :
    scalarUnit (coord ℂ (clutchVec s t)) = 1 := by
  apply scalarUnit_Y_one
  rw [clutchVec_coord]
  apply le_trans _ (norm_le_pi_norm _ (0 : Fin 1))
  rcases h with rfl|rfl <;> norm_num

private theorem continuous_clutchVec : Continuous fun z : I × I => clutchVec z.1 z.2 := by
  apply cont_expand continuous_const
  apply continuous_pi
  rintro (i|i)
  · exact continuous_snd
  · exact unitInterval.continuous_symm.comp continuous_fst

private theorem continuous_clutchPath {N : Type} (p : Cubes A ι N) (n : ℕ) :
    Continuous fun w : I × ((N→I) × I) =>
      paddedUnit (Fin n) (bottClutchUnit (clutchVec w.1 w.2.2) (p w.2.1)) := by
  have hv : Continuous fun w : I × ((N→I) × I) => clutchVec w.1 w.2.2 :=
    continuous_clutchVec.comp (continuous_fst.prodMk continuous_snd.snd)
  have hp : Continuous fun w : I × ((N→I) × I) => p w.2.1 := p.val.continuous.comp continuous_snd.fst
  let g : I × ((N→I) × I) → Euclid (B ℂ) × Proj A ι := fun w => (clutchVec w.1 w.2.2,p w.2.1)
  have hg : Continuous g := hv.prodMk hp
  have hU := (continuous_bottClutchUnit (A:=A) (ι:=ι)).comp hg
  exact (continuous_paddedUnit (A:=A) (τ:=μ) (Fin n)).comp hU

theorem complexBottClutchHomotopy {N : Type} [Fintype N] (p : Cubes A ι N)
    (hp : StablyNull (Cubes.susp (𝕜 := ℂ) p)) :
    ∃ n : ℕ, ∃ J : C(I × ((N → I) × I),
      (Matrix (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) A)ˣ),
      (∀ x t, (J (0,x,t)).val = fromBlocks
        (fromBlocks ((projectionLoopUnit (p x) (cubeCircle t)).val *
          ((projectionLoopUnit (reference A ι) (cubeCircle t))⁻¹).val) 0 0 1) 0 0 1) ∧
      (∀ x t, J (1,x,t)=1) ∧
      (∀ x t, x ∈ Cube.boundary N ∨ t=0 ∨ t=1 → ∀ s, J (s,x,t)=1) := by
  obtain ⟨n,⟨H⟩⟩ := hp
  let Z := (N → I) × I
  let κ := μ ⊕ Fin n
  let M := Matrix (κ ⊕ κ) (κ ⊕ κ) A
  let F : C(I × (I × Z),M) := ⟨fun w => (H (w.1,clutchCube w.2.1 w.2.2)).val,
    H.continuous.subtype_val.comp (continuous_fst.prodMk (continuous_clutchCube.comp continuous_snd))⟩
  have hF : ∀ w, F w * F w = F w := fun w => (H (w.1,clutchCube w.2.1 w.2.2)).property
  have hb : ∀ s z, F (s,0,z)=base κ A := by
    intro s z
    change (H (s,clutchCube 0 z)).val = _
    have hz : clutchCube 0 z ∈ Cube.boundary (N ⊕ B ℂ) :=
      ⟨Sum.inr (Sum.inr ()),Or.inr (by apply Subtype.ext; norm_num [clutchCube,unitInterval.symm])⟩
    have hrel : H (s,clutchCube 0 z) = (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)) (clutchCube 0 z) := H.prop' s _ hz
    have hbase : (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)) (clutchCube 0 z) = reference A (μ ⊕ Fin n) := (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)).property _ hz
    exact congrArg Subtype.val (hrel.trans hbase)
  have ht : ∀ s z, F (s,1,z)=base κ A := by
    intro s z
    change (H (s,clutchCube 1 z)).val = _
    have hz : clutchCube 1 z ∈ Cube.boundary (N ⊕ B ℂ) :=
      ⟨Sum.inr (Sum.inr ()),Or.inl (by apply Subtype.ext; norm_num [clutchCube,unitInterval.symm])⟩
    have hrel : H (s,clutchCube 1 z) = (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)) (clutchCube 1 z) := H.prop' s _ hz
    have hbase : (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)) (clutchCube 1 z) = reference A (μ ⊕ Fin n) := (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)).property _ hz
    exact congrArg Subtype.val (hrel.trans hbase)
  have he : ∀ t z, F (1,t,z)=base κ A := by
    intro t z
    change (H (1,clutchCube t z)).val = _
    rw [H.apply_one]
    rfl
  let U : C(I × Z,Mˣ) := ⟨fun w => paddedUnit (Fin n) (bottClutchUnit (clutchVec w.1 w.2.2) (p w.2.1)),
    continuous_clutchPath p n⟩
  have hU0 : ∀ z, U (0,z)=1 := fun z => by
    change paddedUnit (Fin n) (bottClutchUnit (clutchVec 0 z.2) (p z.1)) = _
    rw [bottClutchUnit_trivial _ _ (clutchVec_zero _), paddedUnit_one]
  have hU : ∀ w, (U w).val * base κ A = F (0,w) * (U w).val := by
    intro w
    have hh : F (0,w) = (blockSum (bott (clutchVec w.1 w.2.2) (p w.2.1)) (reference A (Fin n))).val := by
      change (H (0,clutchCube w.1 w.2)).val = _
      rw [H.apply_zero]
      rfl
    rw [hh]
    exact paddedUnit_intertwines _ _ _
  let S : Set Z := {z | z.1 ∈ Cube.boundary N ∨ z.2=0 ∨ z.2=1}
  have hS : ∀ z ∈ S, ∀ s t, F (s,t,z)=base κ A := by
    intro z hz s t
    have hh : clutchCube t z ∈ Cube.boundary (N ⊕ B ℂ) := by
      rcases hz with hz|hz
      · obtain ⟨i,hi⟩ := hz
        exact ⟨Sum.inl i,hi⟩
      · exact ⟨Sum.inr (Sum.inl 0),hz⟩
    change (H (s,clutchCube t z)).val = _
    have hrel : H (s,clutchCube t z) = (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)) (clutchCube t z) := H.prop' s _ hh
    have hbase : (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)) (clutchCube t z) = reference A (μ ⊕ Fin n) := (Cubes.right (Fin n) (Cubes.susp (𝕜 := ℂ) p)).property _ hh
    exact congrArg Subtype.val (hrel.trans hbase)
  have hUS : ∀ z ∈ S, ∀ t, U (t,z)=1 := by
    intro z hz t
    change paddedUnit (Fin n) (bottClutchUnit (clutchVec t z.2) (p z.1)) = _
    rcases hz with hz|hz
    · have hb : p z.1 = reference A ι := p.property _ hz
      rw [hb, bottClutchUnit_ref, paddedUnit_one]
    · rw [bottClutchUnit_trivial _ _ (clutchVec_side _ _ hz), paddedUnit_one]
  obtain ⟨J,hJ0,hJ1,hJS⟩ := projection_clutch_null F hF hb ht he U hU0 hU S hS hUS
  let e := Equiv.sumCongr (clutchIndices ι) (Equiv.refl (Fin n))
  let φ := Matrix.reindexRingEquiv A e
  let J' : C(I × Z, (Matrix (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ Fin n) A)ˣ) :=
    ⟨fun w => Units.map φ.toRingHom.toMonoidHom (J w), by
      apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      exact (Units.continuous_val.comp J.continuous).matrix_submatrix e.symm e.symm⟩
  refine ⟨n,J',?_,?_,?_⟩
  · intro x t
    change φ (J (0,x,t)).val = _
    rw [hJ0]
    change φ (paddedUnit (Fin n) (bottClutchUnit (clutchVec 1 t) (p x))).val.toBlocks₁₁ = _
    rw [paddedUnit_upper]
    have hloop := bottClutchUnit_loop (clutchVec 1 t) (p x) (clutchVec_top t) (clutchVec_one t)
    rw [clutchVec_coord] at hloop
    have hloop' : Matrix.reindexRingEquiv A (clutchIndices ι) (bottClutchUnit (clutchVec 1 t) (p x)).val.toBlocks₁₁ =
        fromBlocks ((projectionLoopUnit (p x) (cubeCircle t)).val *
          ((projectionLoopUnit (reference A ι) (cubeCircle t))⁻¹).val) 0 0 1 := hloop
    rw [← hloop']
    apply Matrix.ext
    rintro (i|i) (j|j) <;> rfl
  · intro x t
    change Units.map φ.toRingHom.toMonoidHom (J (1,x,t)) = _
    rw [hJ1,map_one]
  · intro x t h s
    change Units.map φ.toRingHom.toMonoidHom (J (s,x,t)) = _
    rw [hJS _ h,map_one]

theorem complexBottClutchTransport {N : Type} [Fintype N] (p : Cubes A ι N) :
    ∃ U : C(I × ((N → I) × I),Lˣ),
      (∀ z, U (0,z)=1) ∧
      (∀ w, (U w).val * base μ A = (Cubes.susp (𝕜 := ℂ) p (clutchCube w.1 w.2)).val * (U w).val) ∧
      (∀ x t, x ∈ Cube.boundary N ∨ t=0 ∨ t=1 → ∀ s, U (s,x,t)=1) ∧
      (∀ x t, Matrix.reindexRingEquiv A (clutchIndices ι) (U (1,x,t)).val.toBlocks₁₁ =
        fromBlocks ((projectionLoopUnit (p x) (cubeCircle t)).val *
          ((projectionLoopUnit (reference A ι) (cubeCircle t))⁻¹).val) 0 0 1) := by
  let Z := (N → I) × I
  let g : I × Z → Euclid (B ℂ) × Proj A ι := fun w => (clutchVec w.1 w.2.2,p w.2.1)
  have hg : Continuous g := by
    have hv : Continuous fun w : I × Z => clutchVec w.1 w.2.2 :=
      continuous_clutchVec.comp (continuous_fst.prodMk continuous_snd.snd)
    have hp : Continuous fun w : I × Z => p w.2.1 := p.val.continuous.comp continuous_snd.fst
    exact hv.prodMk hp
  let U : C(I × Z,Lˣ) := ⟨fun w => bottClutchUnit (g w).1 (g w).2,
    (continuous_bottClutchUnit (A:=A) (ι:=ι)).comp hg⟩
  refine ⟨U,?_,?_,?_,?_⟩
  · intro z
    exact bottClutchUnit_trivial _ _ (clutchVec_zero _)
  · intro w
    change (bottClutchUnit (clutchVec w.1 w.2.2) (p w.2.1)).val * base μ A =
      (bott (clutchVec w.1 w.2.2) (p w.2.1)).val * (bottClutchUnit (clutchVec w.1 w.2.2) (p w.2.1)).val
    exact bottClutchUnit_conjugation (clutchVec w.1 w.2.2) (p w.2.1)
  · intro x t h s
    change bottClutchUnit (clutchVec s t) (p x)=1
    rcases h with h|h
    · have hb : p x = reference A ι := p.property _ h
      rw [hb,bottClutchUnit_ref]
    · exact bottClutchUnit_trivial _ _ (clutchVec_side _ _ h)
  · intro x t
    change Matrix.reindexRingEquiv A (clutchIndices ι) (bottClutchUnit (clutchVec 1 t) (p x)).val.toBlocks₁₁=_
    have h := bottClutchUnit_loop (clutchVec 1 t) (p x) (clutchVec_top t) (clutchVec_one t)
    rw [clutchVec_coord] at h
    exact h

end Bost.KTheory
