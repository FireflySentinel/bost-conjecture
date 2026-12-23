module

public import Bost.LocallyCompact.OpenInducedAction
public import Bost.LocallyCompact.InducedModuleOperators
public import Bost.Analytic.CrossedInvolution

@[expose] public section

noncomputable section
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 G X A : Type*} [RCLike 𝕜] [Group G] [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x) (α : IsometricAction 𝕜 (MulAction.stabilizer G o) A)

def baseRepresentative : MulAction.stabilizer G o := ⟨s o, hs o⟩

omit [TopologicalSpace X] [DiscreteTopology X] in
private theorem inducedCocycle_base (h : MulAction.stabilizer G o) :
    inducedCocycle o s hs (h : G) o = (baseRepresentative o s hs)⁻¹ * h * baseRepresentative o s hs := by
  have hfix : (h : G)⁻¹ • o = o := h⁻¹ |>.property
  apply Subtype.ext
  rw [inducedCocycle_val, hfix]
  rfl

def inducedBaseEval : C₀(X, A) →ₙₐ[𝕜] A where
  toFun f := α (baseRepresentative o s hs) (f o)
  map_zero' := map_zero _
  map_add' f g := map_add _ (f o) (g o)
  map_mul' f g := map_mul _ (f o) (g o)
  map_smul' r f := α.map_smul _ r (f o)

def inducedBaseInclude : A →ₙₐ[𝕜] C₀(X, A) where
  toFun a := HilbertModule.singletonSection o (α (baseRepresentative o s hs)⁻¹ a)
  map_zero' := ZeroAtInftyContinuousMap.ext fun x => by
    by_cases hx : x = o <;> simp [HilbertModule.singletonSection, hx]
  map_add' a b := ZeroAtInftyContinuousMap.ext fun x => by
    by_cases hx : x = o <;> simp [HilbertModule.singletonSection, hx]
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun x => by
    by_cases hx : x = o <;> simp [HilbertModule.singletonSection, hx]
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun x => by
    classical
    let j := baseRepresentative o s hs
    change (if x = o then α j⁻¹ (r • a) else 0) = r • (if x = o then α j⁻¹ a else 0)
    split_ifs
    · exact α.map_smul j⁻¹ r a
    · rw [smul_zero]

@[simp] theorem inducedBaseEval_include (a : A) : inducedBaseEval o s hs α (inducedBaseInclude o s hs α a) = a := by
  classical
  change α (baseRepresentative o s hs) (ite (o = o) (α (baseRepresentative o s hs)⁻¹ a) 0) = a
  rw [ite_eq_left rfl, ← α.mul_apply, mul_inv_cancel, α.one_apply]

omit [DiscreteTopology X] in
theorem norm_inducedBaseEval_le (f : C₀(X, A)) : ‖inducedBaseEval o s hs α f‖ ≤ ‖f‖ := by
  change ‖α (baseRepresentative o s hs) (f o)‖ ≤ ‖f‖
  exact (α.norm_apply _ _).le.trans (f.toBCF.norm_coe_le_norm o)

theorem norm_inducedBaseInclude (a : A) : ‖inducedBaseInclude o s hs α a‖ = ‖a‖ := by
  classical
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg a)).mpr
    intro x
    change ‖ite (x = o) (α (baseRepresentative o s hs)⁻¹ a) 0‖ ≤ ‖a‖
    split_ifs
    · exact (α.norm_apply (baseRepresentative o s hs)⁻¹ a).le
    · exact norm_zero.trans_le (norm_nonneg a)
  · convert norm_inducedBaseEval_le o s hs α (inducedBaseInclude o s hs α a) using 1
    rw [inducedBaseEval_include]

theorem inducedBaseEval_equivariant (h : MulAction.stabilizer G o) (f : C₀(X, A)) :
    inducedBaseEval o s hs α (inducedAction o s hs α (h : G) f) = α h (inducedBaseEval o s hs α f) := by
  let j := baseRepresentative o s hs
  have hfix : (h : G)⁻¹ • o = o := h⁻¹ |>.property
  change α j (inducedAction o s hs α (h : G) f o) = α h (α j (f o))
  rw [inducedAction_apply, hfix, inducedCocycle_base, ← α.mul_apply, ← α.mul_apply]
  congr 2
  change j * (j⁻¹ * h * j) = h * j
  group

theorem inducedBaseInclude_equivariant (h : MulAction.stabilizer G o) (a : A) :
    inducedBaseInclude o s hs α (α h a) = inducedAction o s hs α (h : G) (inducedBaseInclude o s hs α a) := by
  classical
  let j := baseRepresentative o s hs
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [inducedAction_apply]
  by_cases hx : x = o
  · subst x
    have hfix : (h : G)⁻¹ • o = o := h⁻¹ |>.property
    rw [hfix, inducedCocycle_base]
    change (ite (o = o) (α j⁻¹ (α h a)) 0) = α (j⁻¹ * h * j) (ite (o = o) (α j⁻¹ a) 0)
    rw [ite_eq_left rfl, ite_eq_left rfl, ← α.mul_apply, ← α.mul_apply]
    congr 2
    group
  · have hy : (h : G)⁻¹ • x ≠ o := by
      intro hy
      exact hx ((smul_inv_smul (h : G) x).symm.trans ((congrArg ((h : G) • ·) hy).trans h.property))
    change (ite (x = o) (α j⁻¹ (α h a)) 0) =
      α (inducedCocycle o s hs (h : G) x) (ite ((h : G)⁻¹ • x = o) (α j⁻¹ a) 0)
    rw [ite_eq_right hx, ite_eq_right hy, map_zero]

section Star

variable [StarRing A] [CStarRing A] [α.PreservesStar]

def inducedBaseEvalStar : C₀(X, A) →⋆ₙₐ[𝕜] A where
  __ := inducedBaseEval o s hs α
  map_star' f := IsometricAction.PreservesStar.map_star (α := α) (baseRepresentative o s hs) (f o)

def inducedBaseIncludeStar : A →⋆ₙₐ[𝕜] C₀(X, A) where
  __ := inducedBaseInclude o s hs α
  map_star' a := ZeroAtInftyContinuousMap.ext fun x => by
    classical
    let j := baseRepresentative o s hs
    change (if x = o then α j⁻¹ (star a) else 0) = star (if x = o then α j⁻¹ a else 0)
    split_ifs
    · exact IsometricAction.PreservesStar.map_star (α := α) j⁻¹ a
    · exact (star_zero A).symm

end Star

section OpenSubgroup

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] (U : OpenSubgroup G) (β : IsometricAction 𝕜 U A)

local notation "b" => openCosetBase U
local notation "r" => openCosetRepresentative U
local notation "hr" => openCosetRepresentative_smul U

def openInducedBaseEval : C₀(G ⧸ U.toSubgroup, A) →ₙₐ[𝕜] A :=
  inducedBaseEval b r hr (β.restrict (openCosetStabilizerEquiv U).toMonoidHom)

def openInducedBaseInclude : A →ₙₐ[𝕜] C₀(G ⧸ U.toSubgroup, A) :=
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  inducedBaseInclude b r hr (β.restrict (openCosetStabilizerEquiv U).toMonoidHom)

@[simp] theorem openInducedBaseEval_include (a : A) : openInducedBaseEval U β (openInducedBaseInclude U β a) = a :=
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  inducedBaseEval_include b r hr (β.restrict (openCosetStabilizerEquiv U).toMonoidHom) a

omit [IsTopologicalGroup G] in
theorem norm_openInducedBaseEval_le (f : C₀(G ⧸ U.toSubgroup, A)) : ‖openInducedBaseEval U β f‖ ≤ ‖f‖ :=
  norm_inducedBaseEval_le b r hr (β.restrict (openCosetStabilizerEquiv U).toMonoidHom) f

theorem norm_openInducedBaseInclude (a : A) : ‖openInducedBaseInclude U β a‖ = ‖a‖ :=
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  norm_inducedBaseInclude b r hr (β.restrict (openCosetStabilizerEquiv U).toMonoidHom) a

theorem openInducedBaseEval_equivariant (u : U) (f : C₀(G ⧸ U.toSubgroup, A)) :
    openInducedBaseEval U β (openInducedAction U β (u : G) f) = β u (openInducedBaseEval U β f) :=
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  inducedBaseEval_equivariant b r hr (β.restrict (openCosetStabilizerEquiv U).toMonoidHom)
    ((openCosetStabilizerEquiv U).symm u) f

theorem openInducedBaseInclude_equivariant (u : U) (a : A) :
    openInducedBaseInclude U β (β u a) = openInducedAction U β (u : G) (openInducedBaseInclude U β a) :=
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  inducedBaseInclude_equivariant b r hr (β.restrict (openCosetStabilizerEquiv U).toMonoidHom)
    ((openCosetStabilizerEquiv U).symm u) a

end OpenSubgroup

end Bost.Analytic
