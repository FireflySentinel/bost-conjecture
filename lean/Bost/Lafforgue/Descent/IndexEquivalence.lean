module

public import Bost.Lafforgue.Descent.IndexMix

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec

namespace Bost.Lafforgue

section Rotation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {κ κ' : Type} [Fintype κ] [Fintype κ']

structure MvNRel (e : Matrix κ κ A) (e' : Matrix κ' κ' A) (α : Matrix κ κ' A)
    (β : Matrix κ' κ A) : Prop where
  ab : α * β = e
  ba : β * α = e'
  ea : e * α = α
  ae : α * e' = α
  be : β * e = β
  eb : e' * β = β

def rotBlocks (c s : ℂ) (e : Matrix κ κ A) (e' : Matrix κ' κ' A) (α : Matrix κ κ' A)
    (β : Matrix κ' κ A) : Matrix (κ ⊕ κ') (κ ⊕ κ') A :=
  Matrix.fromBlocks ((c * c) • e) ((c * s) • α) ((c * s) • β) ((s * s) • e')

theorem rotBlocks_idem {c s : ℂ} (hcs : c * c + s * s = 1) {e : Matrix κ κ A}
    {e' : Matrix κ' κ' A} {α : Matrix κ κ' A} {β : Matrix κ' κ A} (he : e * e = e)
    (he' : e' * e' = e') (h : MvNRel e e' α β) :
    rotBlocks c s e e' α β * rotBlocks c s e e' α β = rotBlocks c s e e' α β := by
  have h11 : (c * c) • e * ((c * c) • e) + (c * s) • α * ((c * s) • β) = (c * c) • e := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, h.ab]
    rw [← add_smul]
    congr 1
    linear_combination (c * c) * hcs
  have h12 : (c * c) • e * ((c * s) • α) + (c * s) • α * ((s * s) • e') = (c * s) • α := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.ea, h.ae]
    rw [← add_smul]
    congr 1
    linear_combination (c * s) * hcs
  have h21 : (c * s) • β * ((c * c) • e) + (s * s) • e' * ((c * s) • β) = (c * s) • β := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.be, h.eb]
    rw [← add_smul]
    congr 1
    linear_combination (c * s) * hcs
  have h22 : (c * s) • β * ((c * s) • α) + (s * s) • e' * ((s * s) • e') = (s * s) • e' := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.ba, he']
    rw [← add_smul]
    congr 1
    linear_combination (s * s) * hcs
  rw [rotBlocks, Matrix.fromBlocks_multiply, h11, h12, h21, h22]

theorem rot_cs (t : unitInterval) : mixLeft t * mixLeft t + mixRight t * mixRight t = 1 := by
  rw [mixLeft_mul_self, mixRight_mul_self]
  push_cast
  ring

omit [Fintype κ] [Fintype κ'] in
theorem rotBlocks_zero (e : Matrix κ κ A) (e' : Matrix κ' κ' A) (α : Matrix κ κ' A)
    (β : Matrix κ' κ A) : rotBlocks (mixLeft 0) (mixRight 0) e e' α β = Matrix.fromBlocks e 0 0 0 := by
  simp [rotBlocks]

omit [Fintype κ] [Fintype κ'] in
theorem rotBlocks_one (e : Matrix κ κ A) (e' : Matrix κ' κ' A) (α : Matrix κ κ' A)
    (β : Matrix κ' κ A) : rotBlocks (mixLeft 1) (mixRight 1) e e' α β = Matrix.fromBlocks 0 0 0 e' := by
  simp [rotBlocks]

omit [Fintype κ] [Fintype κ'] in
theorem continuous_rotBlocks {Y : Type*} [TopologicalSpace Y] {c s : Y → ℂ}
    {e : Y → Matrix κ κ A} {e' : Y → Matrix κ' κ' A} {α : Y → Matrix κ κ' A}
    {β : Y → Matrix κ' κ A} (hc : Continuous c) (hs : Continuous s) (he : Continuous e)
    (he' : Continuous e') (hα : Continuous α) (hβ : Continuous β) :
    Continuous fun y => rotBlocks (c y) (s y) (e y) (e' y) (α y) (β y) :=
  Continuous.matrix_fromBlocks ((hc.mul hc).smul he) ((hc.mul hs).smul hα)
    ((hc.mul hs).smul hβ) ((hs.mul hs).smul he')

def zeroIdem (A : Type*) [Ring A] (κ : Type) [Fintype κ] : Idempotent A κ := ⟨0, mul_zero 0⟩

variable [DecidableEq κ] [DecidableEq κ']

theorem classAt_mvn {j : ℤ} (a : ℕ) (p r : C(axis ℂ j (a+1) → unitInterval, Idempotent A κ))
    (p' r' : C(axis ℂ j (a+1) → unitInterval, Idempotent A κ'))
    (h : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), p x = r x)
    (h' : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), p' x = r' x)
    (α : (axis ℂ j (a+1) → unitInterval) → Matrix κ κ' A)
    (β : (axis ℂ j (a+1) → unitInterval) → Matrix κ' κ A) (hα : Continuous α)
    (hβ : Continuous β) (α₀ : Matrix κ κ' A) (β₀ : Matrix κ' κ A)
    (hm : ∀ x, MvNRel (p x).val (p' x).val (α x) (β x))
    (hm₀ : ∀ x, MvNRel (r x).val (r' x).val α₀ β₀)
    (hbα : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), α x = α₀)
    (hbβ : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), β x = β₀) :
    classAt a (pairDifferenceCube p r h) = classAt a (pairDifferenceCube p' r' h') := by
  let W : C(axis ℂ j (a+1) → unitInterval, Idempotent A κ') := ContinuousMap.const _ (zeroIdem A κ')
  let W' : C(axis ℂ j (a+1) → unitInterval, Idempotent A κ) := ContinuousMap.const _ (zeroIdem A κ)
  let sc := Equiv.sumComm κ' κ
  have hb : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), blockFamily p W x = blockFamily r W x :=
    fun x hx => by
      change blockIdempotent (p x) (W x) = blockIdempotent (r x) (W x)
      rw [h x hx]
  have hb' : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), blockFamily p' W' x = blockFamily r' W' x :=
    fun x hx => by
      change blockIdempotent (p' x) (W' x) = blockIdempotent (r' x) (W' x)
      rw [h' x hx]
  have hb'' : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)),
      reindexFamily sc (blockFamily p' W') x = reindexFamily sc (blockFamily r' W') x :=
    fun x hx => by
      change reindexIdempotent sc (blockFamily p' W' x) = reindexIdempotent sc (blockFamily r' W' x)
      rw [hb' x hx]
  let u : C(unitInterval × (axis ℂ j (a+1) → unitInterval), Idempotent A (κ ⊕ κ')) :=
    ⟨fun z => ⟨rotBlocks (mixLeft z.1) (mixRight z.1) (p z.2).val (p' z.2).val (α z.2) (β z.2),
      rotBlocks_idem (rot_cs z.1) (p z.2).property (p' z.2).property (hm z.2)⟩,
      (continuous_rotBlocks (continuous_mixLeft.comp continuous_fst)
        (continuous_mixRight.comp continuous_fst) (p.continuous.comp continuous_snd).subtype_val
        (p'.continuous.comp continuous_snd).subtype_val (hα.comp continuous_snd)
        (hβ.comp continuous_snd)).subtype_mk _⟩
  let v : C(unitInterval × (axis ℂ j (a+1) → unitInterval), Idempotent A (κ ⊕ κ')) :=
    ⟨fun z => ⟨rotBlocks (mixLeft z.1) (mixRight z.1) (r z.2).val (r' z.2).val α₀ β₀,
      rotBlocks_idem (rot_cs z.1) (r z.2).property (r' z.2).property (hm₀ z.2)⟩,
      (continuous_rotBlocks (continuous_mixLeft.comp continuous_fst)
        (continuous_mixRight.comp continuous_fst) (r.continuous.comp continuous_snd).subtype_val
        (r'.continuous.comp continuous_snd).subtype_val continuous_const
        continuous_const).subtype_mk _⟩
  have H := classAt_pairDifferenceCube_homotopy a (p := blockFamily p W) (q := blockFamily r W)
    (p' := reindexFamily sc (blockFamily p' W')) (q' := reindexFamily sc (blockFamily r' W'))
    hb hb'' u v
    (fun x => Subtype.ext (rotBlocks_zero _ _ _ _))
    (fun x => Subtype.ext (rotBlocks_zero _ _ _ _))
    (fun x => Subtype.ext (by
      change rotBlocks (mixLeft 1) (mixRight 1) _ _ _ _ =
        (Matrix.fromBlocks (p' x).val 0 0 0).submatrix sc.symm sc.symm
      rw [rotBlocks_one]
      ext (i | i) (k | k) <;> rfl))
    (fun x => Subtype.ext (by
      change rotBlocks (mixLeft 1) (mixRight 1) _ _ _ _ =
        (Matrix.fromBlocks (r' x).val 0 0 0).submatrix sc.symm sc.symm
      rw [rotBlocks_one]
      ext (i | i) (k | k) <;> rfl))
    (fun t x hx => Subtype.ext (by
      change rotBlocks _ _ (p x).val (p' x).val (α x) (β x) =
        rotBlocks _ _ (r x).val (r' x).val α₀ β₀
      rw [h x hx, h' x hx, hbα x hx, hbβ x hx]))
  exact ((classAt_pairDifferenceCube_block a W h hb).symm.trans H).trans
    ((classAt_pairDifferenceCube_reindex a sc hb' hb'').trans
      (classAt_pairDifferenceCube_block a W' h' hb'))

end Rotation


end Bost.Lafforgue
