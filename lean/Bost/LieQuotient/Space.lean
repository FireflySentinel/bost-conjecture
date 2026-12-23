module

public import Bost.LieQuotient.Model
public import Bost.LieQuotient.Orthogonal
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

open Set Filter Topology
open scoped Matrix

namespace Bost.LieQuotient

universe u

theorem isEmbedding_val_GL (n : ℕ) :
    Topology.IsEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine Units.isEmbedding_val_mk' (f := fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) ?_ ?_
  · have h : ContinuousOn (fun A : Matrix (Fin n) (Fin n) ℝ => A.det⁻¹ • A.adjugate)
        {A | IsUnit A} :=
      ((Continuous.matrix_det continuous_id).continuousOn.inv₀ fun A hA =>
        (Matrix.isUnit_iff_isUnit_det A).mp hA |>.ne_zero).smul
        (Continuous.matrix_adjugate continuous_id).continuousOn
    refine h.congr fun A hA => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  · intro u
    exact (Matrix.coe_units_inv u).symm

namespace SymmetricModel

variable {H : Type u} [Group H] [TopologicalSpace H] (M : SymmetricModel H)

def Ktilde : Subgroup H := (orthogonalGL M.n).comap M.ρ

theorem isClosed_Ktilde : IsClosed (M.Ktilde : Set H) :=
  (isCompact_orthogonalGL M.n).isClosed.preimage M.continuous_ρ

theorem Ktilde_eq_top_of_isCompact (hG : IsCompact (M.G : Set (GL (Fin M.n) ℝ))) :
    M.Ktilde = ⊤ := by
  rw [eq_top_iff]
  intro h _
  exact le_orthogonalGL_of_isCompact M.G hG M.transpose_mem (M.range_le ⟨h, rfl⟩)

theorem nonempty_invariantMean_Ktilde : Nonempty (Bost.Analytic.InvariantRUCMean M.Ktilde) :=
  M.amenable _ (isCompact_orthogonalGL M.n)

def X : Set (Matrix (Fin M.n) (Fin M.n) ℝ) :=
  Set.range fun h : H => (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) * (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ

theorem smul_mem_X (h : H) (x : M.X) :
    (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) * (x : Matrix (Fin M.n) (Fin M.n) ℝ) *
      (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ ∈ M.X := by
  obtain ⟨k, hk⟩ := x.2
  refine ⟨h * k, ?_⟩
  simp only [← hk, map_mul, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

instance : MulAction H M.X where
  smul h x := ⟨(M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) * x * (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ,
    M.smul_mem_X h x⟩
  one_smul x := Subtype.ext (by
    change ((M.ρ 1 : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ) * x *
      ((M.ρ 1 : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ = x
    simp)
  mul_smul h k x := Subtype.ext (by
    change ((M.ρ (h * k) : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ) * x *
      ((M.ρ (h * k) : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ =
      (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) * ((M.ρ k : Matrix (Fin M.n) (Fin M.n) ℝ) * x *
        (M.ρ k : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ) * (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ
    simp only [map_mul, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc])

theorem coe_smul (h : H) (x : M.X) :
    ((h • x : M.X) : Matrix (Fin M.n) (Fin M.n) ℝ) =
      (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) * x * (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ := rfl

def basePoint : M.X := ⟨1, ⟨1, by simp⟩⟩

theorem coe_smul_basePoint (h : H) :
    ((h • M.basePoint : M.X) : Matrix (Fin M.n) (Fin M.n) ℝ) =
      (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) * (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ := by
  rw [coe_smul]
  change _ * 1 * _ = _
  rw [Matrix.mul_one]

theorem exists_smul_basePoint (x : M.X) : ∃ h : H, h • M.basePoint = x := by
  obtain ⟨h, hh⟩ := x.2
  exact ⟨h, Subtype.ext (by rw [coe_smul_basePoint, ← hh])⟩

instance : MulAction.IsPretransitive H M.X where
  exists_smul_eq x y := by
    obtain ⟨a, rfl⟩ := M.exists_smul_basePoint x
    obtain ⟨b, rfl⟩ := M.exists_smul_basePoint y
    exact ⟨b * a⁻¹, by rw [smul_smul, inv_mul_cancel_right]⟩

theorem smul_basePoint_eq_iff (h : H) : h • M.basePoint = M.basePoint ↔ h ∈ M.Ktilde := by
  change _ ↔ (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ * (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) = 1
  rw [← mul_eq_one_comm, Subtype.ext_iff, coe_smul_basePoint]
  rfl

instance [IsTopologicalGroup H] : ContinuousSMul H M.X where
  continuous_smul := by
    have hρ : Continuous fun p : H × M.X => (M.ρ p.1 : Matrix (Fin M.n) (Fin M.n) ℝ) :=
      Units.continuous_val.comp (M.continuous_ρ.comp continuous_fst)
    exact (((hρ.matrix_mul (continuous_subtype_val.comp continuous_snd)).matrix_mul
      hρ.matrix_transpose)).subtype_mk _

theorem isCompact_preimage_mulTranspose {B : Set (Matrix (Fin M.n) (Fin M.n) ℝ)} (hB : IsCompact B)
    (hdet : ∀ A ∈ B, A.det ≠ 0) :
    IsCompact {g : GL (Fin M.n) ℝ | (g : Matrix (Fin M.n) (Fin M.n) ℝ) *
      (g : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ ∈ B} := by
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn (f := fun A : Matrix (Fin M.n) (Fin M.n) ℝ =>
    fun i => A i i) (continuous_pi fun i => (continuous_apply i).comp (continuous_apply i)).continuousOn
  let K1 : Set (Matrix (Fin M.n) (Fin M.n) ℝ) := {A | A * Aᵀ ∈ B}
  have hK1c : IsClosed K1 := hB.isClosed.preimage
    (Continuous.matrix_mul (continuous_id (X := Matrix (Fin M.n) (Fin M.n) ℝ))
      (Continuous.matrix_transpose continuous_id))
  have hbox : IsCompact (Set.pi univ fun _ : Fin M.n => Set.pi univ fun _ : Fin M.n =>
      Icc (-(1 + R)) (1 + R)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hK1 : IsCompact K1 := by
    refine hbox.of_isClosed_subset hK1c ?_
    intro (A : Matrix (Fin M.n) (Fin M.n) ℝ) (hA : A * Aᵀ ∈ B) i _ j _
    have hii : (A * Aᵀ) i i ≤ R := by
      have h1 := hR _ hA
      have h2 : ‖(A * Aᵀ) i i‖ ≤ ‖fun k => (A * Aᵀ) k k‖ :=
        norm_le_pi_norm (fun k => (A * Aᵀ) k k) i
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h2).trans h1)
    have hle : A i j * A i j ≤ (A * Aᵀ) i i := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      exact Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    constructor <;> nlinarith [abs_nonneg (A i j), sq_abs (A i j), abs_mul_abs_self (A i j),
      le_abs_self (A i j), neg_abs_le (A i j)]
  rw [(isEmbedding_val_GL M.n).isCompact_iff]
  have himg : (Units.val : GL (Fin M.n) ℝ → Matrix (Fin M.n) (Fin M.n) ℝ) ''
      {g : GL (Fin M.n) ℝ | (g : Matrix (Fin M.n) (Fin M.n) ℝ) *
        (g : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ ∈ B} = K1 := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hA
      have hd : (A * Aᵀ).det ≠ 0 := hdet _ hA
      rw [Matrix.det_mul, Matrix.det_transpose] at hd
      have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr
        (left_ne_zero_of_mul hd))
      exact ⟨hu.unit, hA, rfl⟩
  rw [himg]
  exact hK1

instance : WeaklyLocallyCompactSpace M.X where
  exists_compact_mem_nhds x := by
    have hloc : LocallyCompactSpace (Matrix (Fin M.n) (Fin M.n) ℝ) :=
      inferInstanceAs (LocallyCompactSpace (Fin M.n → Fin M.n → ℝ))
    let U : Set (Matrix (Fin M.n) (Fin M.n) ℝ) := {A | A.det ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun (Continuous.matrix_det continuous_id) continuous_const
    obtain ⟨h0, hh0⟩ := x.2
    have hx0 : (x : Matrix (Fin M.n) (Fin M.n) ℝ) ∈ U := by
      change Matrix.det _ ≠ 0
      rw [← hh0, Matrix.det_mul, Matrix.det_transpose]
      have : (M.ρ h0 : Matrix (Fin M.n) (Fin M.n) ℝ).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
      exact mul_ne_zero this this
    obtain ⟨B, hBc, hxB, hBU⟩ := exists_compact_subset hU hx0
    let S : Set (GL (Fin M.n) ℝ) := {g | (g : Matrix (Fin M.n) (Fin M.n) ℝ) *
      (g : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ ∈ B} ∩ M.ρ.range
    have hS : IsCompact S := (M.isCompact_preimage_mulTranspose hBc fun A hA => hBU hA).inter_right
      M.isClosed_range
    let f : GL (Fin M.n) ℝ → Matrix (Fin M.n) (Fin M.n) ℝ := fun g =>
      (g : Matrix (Fin M.n) (Fin M.n) ℝ) * (g : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ
    have hf : Continuous f := Continuous.matrix_mul Units.continuous_val
      (Continuous.matrix_transpose Units.continuous_val)
    refine ⟨Subtype.val ⁻¹' B, ?_, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hxB)⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    have himg : f '' S = M.X ∩ B := by
      ext A
      constructor
      · rintro ⟨g, ⟨hgB, ⟨h, rfl⟩⟩, rfl⟩
        exact ⟨⟨h, rfl⟩, hgB⟩
      · rintro ⟨⟨h, rfl⟩, hB⟩
        exact ⟨M.ρ h, ⟨hB, ⟨h, rfl⟩⟩, rfl⟩
    rw [← himg]
    exact hS.image hf

def quotientMap (x : H ⧸ M.Ktilde) : M.X :=
  Quotient.liftOn' x (fun h : H => h • M.basePoint) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    have h := (M.smul_basePoint_eq_iff _).mpr hab
    have e : a • ((a⁻¹ * b) • M.basePoint) = b • M.basePoint := by
      rw [smul_smul, mul_inv_cancel_left]
    rw [h] at e
    exact e

theorem quotientMap_mk (h : H) : M.quotientMap (QuotientGroup.mk h) = h • M.basePoint := rfl

theorem bijective_quotientMap : Function.Bijective M.quotientMap := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [quotientMap_mk, quotientMap_mk] at hxy
    refine QuotientGroup.eq.mpr ((M.smul_basePoint_eq_iff _).mp ?_)
    rw [mul_smul, ← hxy, inv_smul_smul]
  · obtain ⟨h, rfl⟩ := M.exists_smul_basePoint x
    exact ⟨QuotientGroup.mk h, rfl⟩

theorem isOpen_range_in_G :
    IsOpen ((↑) ⁻¹' (M.ρ.range : Set (GL (Fin M.n) ℝ)) : Set M.G) := by
  let R : Subgroup M.G := M.ρ.range.subgroupOf M.G
  have hR : (R : Set M.G) ∈ 𝓝 (1 : M.G) := by
    rw [mem_nhds_subtype_iff_nhdsWithin]
    refine Filter.mem_of_superset M.component_mem_nhds fun x hx => ?_
    exact ⟨⟨x, connectedComponentIn_subset _ _ hx⟩, M.component_subset hx, rfl⟩
  exact R.isOpen_of_mem_nhds hR

def toG : H →* M.G := M.ρ.codRestrict M.G fun h => M.range_le ⟨h, rfl⟩

variable [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]

theorem isOpenMap_rangeRestrict : IsOpenMap M.ρ.rangeRestrict :=
  isOpenMap_rangeRestrict_of_isClosed M.ρ M.continuous_ρ M.isClosed_range

theorem isOpenMap_toG : IsOpenMap M.toG := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp (M.isOpenMap_rangeRestrict U hU)
  have heq : M.toG '' U = (↑) ⁻¹' (M.ρ.range : Set (GL (Fin M.n) ℝ)) ∩ (↑) ⁻¹' V := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨⟨h, rfl⟩, ?_⟩
      have : (M.ρ.rangeRestrict h : M.ρ.range) ∈ (↑) ⁻¹' V := by
        rw [hVU]
        exact ⟨h, hh, rfl⟩
      exact this
    · rintro ⟨⟨h, hh⟩, hV'⟩
      have : (⟨(g : GL (Fin M.n) ℝ), ⟨h, hh⟩⟩ : M.ρ.range) ∈ M.ρ.rangeRestrict '' U := by
        rw [← hVU]
        exact hV'
      obtain ⟨k, hk, hke⟩ := this
      refine ⟨k, hk, Subtype.ext ?_⟩
      have := congrArg Subtype.val hke
      exact this
  rw [heq]
  exact M.isOpen_range_in_G.inter (hV.preimage continuous_subtype_val)

theorem isOpenMap_smul_basePoint : IsOpenMap fun h : H => h • M.basePoint :=
  isOpenMap_smul_of_sigmaCompact M.basePoint

noncomputable def quotientHomeomorph : H ⧸ M.Ktilde ≃ₜ M.X := by
  refine (Equiv.ofBijective M.quotientMap M.bijective_quotientMap).toHomeomorphOfContinuousOpen
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (show Continuous fun h : H => h • M.basePoint from continuous_id.smul continuous_const))
    fun U hU => ?_
  have heq : M.quotientMap '' U = (fun h : H => h • M.basePoint) ''
      ((QuotientGroup.mk : H → H ⧸ M.Ktilde) ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨h, hy, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨QuotientGroup.mk h, hh, rfl⟩
  change IsOpen (M.quotientMap '' U)
  rw [heq]
  exact M.isOpenMap_smul_basePoint _ (hU.preimage QuotientGroup.continuous_mk)

theorem quotientHomeomorph_mk (h : H) :
    M.quotientHomeomorph (QuotientGroup.mk h) = h • M.basePoint := rfl

theorem quotientHomeomorph_smul (h : H) (y : H ⧸ M.Ktilde) :
    M.quotientHomeomorph (h • y) = h • M.quotientHomeomorph y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  rw [MulAction.Quotient.smul_mk, quotientHomeomorph_mk, quotientHomeomorph_mk, smul_eq_mul,
    mul_smul]

end SymmetricModel

end Bost.LieQuotient
