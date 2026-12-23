module

public import Bost.CoefficientAssembly.GroupoidGluing

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology
open Matrix Bost.CoefficientAssembly

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
  {X Z : Type*} [MulAction G X] [TopologicalSpace X] [TopologicalSpace Z]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (p : ContinuousMap Z (CrossedPositioned α X ι)) (q : ContinuousMap Z (CrossedPositioned α X κ))

structure TransportIsoFamily where
  hom : ContinuousMap Z (Matrix κ ι (CrossedProduct α))
  inv : ContinuousMap Z (Matrix ι κ (CrossedProduct α))
  hom_positions : ∀ z, MatchesPositions (q z).val.1 (p z).val.1 (hom z)
  inv_positions : ∀ z, MatchesPositions (p z).val.1 (q z).val.1 (inv z)
  hom_corner : ∀ z, (q z).val.2.val * hom z * (p z).val.2.val = hom z
  inv_corner : ∀ z, (p z).val.2.val * inv z * (q z).val.2.val = inv z
  hom_inv : ∀ z, hom z * inv z = (q z).val.2.val
  inv_hom : ∀ z, inv z * hom z = (p z).val.2.val

variable {p q} (u : TransportIsoFamily p q)

def reindexPositionedFamily {η : Type} [Fintype η] [DecidableEq η] (e : η ≃ κ)
    (r : C(Z, CrossedPositioned α X κ)) : C(Z, CrossedPositioned α X η) := by
  let entries : Z → Matrix η η (CrossedProduct α) := fun z => (r z).val.2.val.submatrix e e
  have hentries : Continuous entries := continuous_matrix fun i j =>
    r.continuous.subtype_val.snd.subtype_val.matrix_elem (e i) (e j)
  have he (z : Z) : entries z * entries z = entries z := by
    let a := (r z).val.2.val
    exact (Matrix.submatrix_mul_equiv a a e e e).trans
      (congrArg (fun m => m.submatrix e e) (r z).val.2.property)
  let pos : Z → η → X := fun z => (r z).val.1 ∘ e
  have hpos : Continuous pos := continuous_pi fun i => (continuous_apply (e i)).comp
    r.continuous.subtype_val.fst
  have hmatch (z : Z) : entries z ∈ crossedEndomorphisms α (pos z) :=
    (mem_crossedEndomorphisms _ _).2 (fun i j g h =>
      (mem_crossedEndomorphisms _ _).1 (r z).property (e i) (e j) g h)
  exact ⟨fun z => ⟨(pos z, ⟨entries z, he z⟩), hmatch z⟩,
    (hpos.prodMk (hentries.subtype_mk he)).subtype_mk hmatch⟩

def TransportIsoFamily.reindexTarget {η : Type} [Fintype η] [DecidableEq η] (e : η ≃ κ) :
    TransportIsoFamily p (reindexPositionedFamily e q) where
  hom := ⟨fun z => (u.hom z).submatrix e id,
    continuous_matrix fun i j => u.hom.continuous.matrix_elem (e i) j⟩
  inv := ⟨fun z => (u.inv z).submatrix id e,
    continuous_matrix fun i j => u.inv.continuous.matrix_elem i (e j)⟩
  hom_positions z i j g h := u.hom_positions z (e i) j g h
  inv_positions z i j g h := u.inv_positions z i (e j) g h
  hom_corner z := by
    let Q := (q z).val.2.val
    let P := (p z).val.2.val
    let U := u.hom z
    change Q.submatrix e e * U.submatrix e id * P = U.submatrix e id
    rw [Matrix.submatrix_mul_equiv Q U e e id]
    exact Matrix.ext fun i j => congrFun (congrFun (u.hom_corner z) (e i)) j
  inv_corner z := by
    let Q := (q z).val.2.val
    let P := (p z).val.2.val
    let V := u.inv z
    have h : P * V.submatrix id e = (P * V).submatrix id e := Matrix.ext fun _ _ => rfl
    change P * V.submatrix id e * Q.submatrix e e = V.submatrix id e
    rw [h, Matrix.submatrix_mul_equiv _ _ id e e]
    exact congrArg (fun m => m.submatrix id e) (u.inv_corner z)
  hom_inv z := Matrix.ext fun i j => congrFun (congrFun (u.hom_inv z) (e i)) (e j)
  inv_hom z := by
    let V := u.inv z
    let U := u.hom z
    change V.submatrix id e * U.submatrix e id = (p z).val.2.val
    rw [Matrix.submatrix_mul_equiv V U id e id]
    exact congrArg (fun m => m.submatrix id id) (u.inv_hom z)

def TransportIsoFamily.rotation : ContinuousMap (I × Z) (CrossedPositioned α X (ι ⊕ κ)) where
  toFun w := ⟨(Sum.elim (p w.2).val.1 (q w.2).val.1,
    ⟨imageRotation (𝕜 := 𝕜) w.1 (p w.2).val.2.val (q w.2).val.2.val (u.hom w.2) (u.inv w.2),
      imageRotation_idempotent w.1 (p w.2).val.2.property (q w.2).val.2.property
        (u.hom_corner w.2) (u.inv_corner w.2) (u.hom_inv w.2) (u.inv_hom w.2)⟩),
    (mem_crossedEndomorphisms _ _).2 (matches_imageRotation w.1
      ((mem_crossedEndomorphisms _ _).1 (p w.2).property) ((mem_crossedEndomorphisms _ _).1 (q w.2).property)
      (u.hom_positions w.2) (u.inv_positions w.2))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi
      rintro (i | i)
      · exact (continuous_apply i).comp (p.continuous.comp continuous_snd).subtype_val.fst
      · exact (continuous_apply i).comp (q.continuous.comp continuous_snd).subtype_val.fst
    · exact (continuous_imageRotation continuous_fst
        (p.continuous.comp continuous_snd).subtype_val.snd.subtype_val
        (q.continuous.comp continuous_snd).subtype_val.snd.subtype_val
        (u.hom.continuous.comp continuous_snd) (u.inv.continuous.comp continuous_snd)).subtype_mk _

@[simp] theorem TransportIsoFamily.rotation_zero (z : Z) :
    (u.rotation (0, z)).val.2.val = fromBlocks (p z).val.2.val 0 0 0 :=
  imageRotation_zero (p z).val.2.val (q z).val.2.val (u.hom z) (u.inv z)

@[simp] theorem TransportIsoFamily.rotation_one (z : Z) :
    (u.rotation (1, z)).val.2.val = fromBlocks 0 0 0 (q z).val.2.val :=
  imageRotation_one (p z).val.2.val (q z).val.2.val (u.hom z) (u.inv z)

end Bost.CrossedProduct
