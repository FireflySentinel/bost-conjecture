module

public import Bost.LocallyCompact.CompactMultiplierContinuity
public import Bost.LocallyCompact.HaarUntwisting

@[expose] public section

noncomputable section
open ContinuousLinearMap Set

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [StarRing B] [CStarRing B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

local notation "L" => M.V →L[𝕜] M.V

theorem compact_mem_adjointable {T : L} (h : T ∈ M.compactOperators) : T ∈ M.adjointable := by
  have hs : Submodule.span 𝕜 (range fun p : M.V × M.V => M.rankOne p.1 p.2) ≤ M.adjointable.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change ∃ S, M.IsAdjoint (M.rankOne x y) S
    exact ⟨M.rankOne y x, M.isAdjoint_rankOne x y⟩
  exact closure_minimal hs M.isClosed_adjointable h

def compactAlgebra : NonUnitalSubalgebra 𝕜 L where
  carrier := M.compactOperators
  zero_mem' := M.compactOperators.zero_mem
  add_mem' := M.compactOperators.add_mem
  smul_mem' c {_} h := M.compactOperators.smul_mem c h
  mul_mem' {_ T} hS hT := M.mul_adjointable_mem_compact ⟨T, M.compact_mem_adjointable hT⟩ hS

instance : CompleteSpace M.compactAlgebra :=
  (show IsClosed (M.compactAlgebra : Set L) from isClosed_closure).completeSpace_coe

theorem units_mul_inv_val (U : M.adjointableˣ) : (U.val : L) * (U.inv : L) = 1 :=
  congrArg (fun T : M.adjointable => T.val) U.val_inv

theorem units_inv_mul_val (U : M.adjointableˣ) : (U.inv : L) * (U.val : L) = 1 :=
  congrArg (fun T : M.adjointable => T.val) U.inv_val

def compactRightMultiplier (U : M.adjointableˣ) (hU : ‖U.val‖ ≤ 1) (hUi : ‖U.inv‖ ≤ 1) :
    M.compactAlgebra ≃ₗᵢ[𝕜] M.compactAlgebra where
  toFun k := ⟨k.val * U.val.val, M.mul_adjointable_mem_compact U.val (S := k.val) k.property⟩
  invFun k := ⟨k.val * U.inv.val, M.mul_adjointable_mem_compact U.inv (S := k.val) k.property⟩
  left_inv k := Subtype.ext (by
    change k.val * (U.val : L) * (U.inv : L) = k.val
    rw [mul_assoc, M.units_mul_inv_val U, mul_one])
  right_inv k := Subtype.ext (by
    change k.val * (U.inv : L) * (U.val : L) = k.val
    rw [mul_assoc, M.units_inv_mul_val U, mul_one])
  map_add' k l := Subtype.ext (add_mul k.val l.val U.val.val)
  map_smul' r k := Subtype.ext (smul_mul_assoc r k.val U.val.val)
  norm_map' k := by
    change ‖k.val * (U.val : L)‖ = ‖k.val‖
    apply le_antisymm
    · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hU (norm_nonneg _)).trans_eq (mul_one _))
    · have h : ‖k.val * (U.val : L) * (U.inv : L)‖ ≤ ‖k.val * (U.val : L)‖ :=
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hUi (norm_nonneg _)).trans_eq (mul_one _))
      simpa only [mul_assoc, M.units_mul_inv_val U, mul_one] using h

section ContinuousMultiplier

variable {X : Type*} [TopologicalSpace X] (U : X → M.adjointableˣ)
    (hU : ∀ t, ‖(U t).val‖ ≤ 1) (hUi : ∀ t, ‖(U t).inv‖ ≤ 1)

theorem continuous_compactRightMultiplier
    (hstar : ∀ y, Continuous fun t => (star ((U t).val)).val y) :
    Continuous fun z : X × M.compactAlgebra => M.compactRightMultiplier (U z.1) (hU z.1) (hUi z.1) z.2 := by
  apply continuous_uncurry_isometric _ (fun t => (M.compactRightMultiplier (U t) (hU t) (hUi t)).isometry)
  intro k
  exact (M.continuous_compact_mul_right (fun t => (U t).val) zero_le_one hU hstar k.property).subtype_mk _

theorem continuous_compactRightMultiplier_symm
    (hstar : ∀ y, Continuous fun t => (star ((U t).inv)).val y) :
    Continuous fun z : X × M.compactAlgebra => (M.compactRightMultiplier (U z.1) (hU z.1) (hUi z.1)).symm z.2 := by
  apply continuous_uncurry_isometric _ (fun t => (M.compactRightMultiplier (U t) (hU t) (hUi t)).symm.isometry)
  intro k
  exact (M.continuous_compact_mul_right (fun t => (U t).inv) zero_le_one hUi hstar k.property).subtype_mk _

end ContinuousMultiplier

def compactLeftMultiplier (U : M.adjointableˣ) (hU : ‖U.val‖ ≤ 1) (hUi : ‖U.inv‖ ≤ 1) :
    M.compactAlgebra ≃ₗᵢ[𝕜] M.compactAlgebra where
  toFun k := ⟨U.val.val * k.val, M.adjointable_mul_mem_compact U.val (S := k.val) k.property⟩
  invFun k := ⟨U.inv.val * k.val, M.adjointable_mul_mem_compact U.inv (S := k.val) k.property⟩
  left_inv k := Subtype.ext (by
    change (U.inv : L) * ((U.val : L) * k.val) = k.val
    rw [← mul_assoc, M.units_inv_mul_val U, one_mul])
  right_inv k := Subtype.ext (by
    change (U.val : L) * ((U.inv : L) * k.val) = k.val
    rw [← mul_assoc, M.units_mul_inv_val U, one_mul])
  map_add' k l := Subtype.ext (mul_add U.val.val k.val l.val)
  map_smul' r k := Subtype.ext (by
    change (U.val : L) * (r • k.val) = r • ((U.val : L) * k.val)
    rw [mul_smul_comm])
  norm_map' k := by
    change ‖(U.val : L) * k.val‖ = ‖k.val‖
    apply le_antisymm
    · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans_eq (one_mul _))
    · have h : ‖(U.inv : L) * ((U.val : L) * k.val)‖ ≤ ‖(U.val : L) * k.val‖ :=
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hUi (norm_nonneg _)).trans_eq (one_mul _))
      simpa only [← mul_assoc, M.units_inv_mul_val U, one_mul] using h

def compactConjugation (U : M.adjointableˣ) (hU : ‖U.val‖ ≤ 1) (hUi : ‖U.inv‖ ≤ 1) :
    M.compactAlgebra ≃+* M.compactAlgebra where
  __ := ((M.compactLeftMultiplier U hU hUi).trans (M.compactRightMultiplier U hU hUi).symm).toLinearEquiv.toAddEquiv
  map_mul' k l := Subtype.ext (by
    change (U.val : L) * (k.val * l.val) * (U.inv : L) =
      ((U.val : L) * k.val * (U.inv : L)) * ((U.val : L) * l.val * (U.inv : L))
    simp only [mul_assoc]
    rw [← mul_assoc (U.inv : L) (U.val : L) (l.val * (U.inv : L)), M.units_inv_mul_val U, one_mul])

section Action

variable {G : Type*} [Group G] (U : G →* M.adjointableˣ) (hU : ∀ g, ‖(U g).val‖ ≤ 1)

include hU in
theorem invBound (g : G) : ‖(U g).inv‖ ≤ 1 := by
  have h := hU g⁻¹
  rwa [map_inv] at h

def compactInnerAction : IsometricAction 𝕜 G M.compactAlgebra where
  toMonoidHom :=
    { toFun g := M.compactConjugation (U g) (hU g) (M.invBound U hU g)
      map_one' := by
        ext k : 1
        apply Subtype.ext
        change (U 1).val.val * k.val * (U 1).inv.val = k.val
        simp [map_one]
      map_mul' g h := by
        ext k : 1
        apply Subtype.ext
        change (U (g*h)).val.val * k.val * (U (g*h)).inv.val =
          (U g).val.val * ((U h).val.val * k.val * (U h).inv.val) * (U g).inv.val
        rw [map_mul]
        change ((U g).val.val * (U h).val.val) * k.val * ((U h).inv.val * (U g).inv.val) = _
        simp only [mul_assoc] }
  norm_toMonoidHom g k := ((M.compactLeftMultiplier (U g) (hU g) (M.invBound U hU g)).trans
    (M.compactRightMultiplier (U g) (hU g) (M.invBound U hU g)).symm).norm_map k
  smul_toMonoidHom g r k := map_smul ((M.compactLeftMultiplier (U g) (hU g) (M.invBound U hU g)).trans
    (M.compactRightMultiplier (U g) (hU g) (M.invBound U hU g)).symm) r k

variable [TopologicalSpace G]

theorem compactInnerAction_stronglyContinuous
    (hleft : ∀ x, Continuous fun g => (U g).val.val x)
    (hstar : ∀ x, Continuous fun g => (star (U g).inv).val x) : (M.compactInnerAction U hU).StronglyContinuous := by
  refine ⟨fun k => ?_⟩
  have hL : Continuous fun g => M.compactLeftMultiplier (U g) (hU g) (M.invBound U hU g) k := by
    exact (M.continuous_compact_mul_left (fun g => (U g).val) zero_le_one hU hleft k.property).subtype_mk _
  exact (M.continuous_compactRightMultiplier_symm (fun g => U g) hU (M.invBound U hU) hstar).comp
    (continuous_id.prodMk hL)

def compactInnerUntwisting
    (hstar : ∀ x, Continuous fun g => (star (U g).val).val x)
    (hstarInv : ∀ x, Continuous fun g => (star (U g).inv).val x) :
    LocallyCompact.CoefficientUntwisting (M.compactInnerAction U hU) IsometricAction.trivial where
  transform g := M.compactRightMultiplier (U g) (hU g) (M.invBound U hU g)
  continuous_apply := M.continuous_compactRightMultiplier (fun g => U g) hU (M.invBound U hU) hstar
  continuous_symm := M.continuous_compactRightMultiplier_symm (fun g => U g) hU (M.invBound U hU) hstarInv
  product g h k l := Subtype.ext (by
    change k.val * ((U g).val.val * l.val * (U g).inv.val) * (U (g*h)).val.val =
      (k.val * (U g).val.val) * (l.val * (U h).val.val)
    rw [map_mul]
    change k.val * ((U g).val.val * l.val * (U g).inv.val) * ((U g).val.val * (U h).val.val) = _
    simp only [mul_assoc]
    rw [← mul_assoc ((U g).inv : L) ((U g).val : L) ((U h).val : L), M.units_inv_mul_val (U g), one_mul])

def compactExteriorUntwisting (α β : IsometricAction 𝕜 G M.compactAlgebra)
    (hstar : ∀ x, Continuous fun g => (star (U g).val).val x)
    (hstarInv : ∀ x, Continuous fun g => (star (U g).inv).val x)
    (hconj : ∀ g k, (α g k).val = (U g).val.val * (β g k).val * (U g).inv.val)
    (hcomm : ∀ g h k, β g (M.compactRightMultiplier (U h) (hU h) (M.invBound U hU h) k) =
      M.compactRightMultiplier (U h) (hU h) (M.invBound U hU h) (β g k)) :
    LocallyCompact.CoefficientUntwisting α β where
  transform g := M.compactRightMultiplier (U g) (hU g) (M.invBound U hU g)
  continuous_apply := M.continuous_compactRightMultiplier (fun g => U g) hU (M.invBound U hU) hstar
  continuous_symm := M.continuous_compactRightMultiplier_symm (fun g => U g) hU (M.invBound U hU) hstarInv
  product g h k l := Subtype.ext (by
    have hβ := congrArg (fun k : M.compactAlgebra => k.val) (hcomm g h l)
    change (β g (M.compactRightMultiplier (U h) (hU h) (M.invBound U hU h) l)).val =
      (β g l).val * (U h).val.val at hβ
    change k.val * (α g l).val * (U (g*h)).val.val =
      (k.val * (U g).val.val) * (β g (M.compactRightMultiplier (U h) (hU h) (M.invBound U hU h) l)).val
    rw [hβ, hconj, map_mul]
    change k.val * ((U g).val.val * (β g l).val * (U g).inv.val) * ((U g).val.val * (U h).val.val) = _
    simp only [mul_assoc]
    rw [← mul_assoc ((U g).inv : L) ((U g).val : L) ((U h).val : L), M.units_inv_mul_val (U g), one_mul])

end Action
end Bost.Analytic.HilbertModule
