module

public import Bost.Lafforgue.Dirac.Induced
public import Bost.LocallyCompact.C0DiagonalAction
public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public section

noncomputable section
open scoped ZeroAtInfty BoundedContinuousFunction
open Filter Set Topology ZeroAtInftyContinuousMap
open Bost.LocallyCompact

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (L : Subgroup G) {N : Type*} [NonUnitalCStarAlgebra N]
  (α : IsometricAction ℂ G N) [α.StronglyContinuous] [α.PreservesStar]

local notation "β" => α.pullbackGroup L.subtype

local instance : (β).PreservesStar := ⟨fun k a => IsometricAction.PreservesStar.map_star (α := α) (k:G) a⟩

local instance : (β).StronglyContinuous := IsometricAction.StronglyContinuous.pullbackGroup inferInstance L.subtype continuous_subtype_val

def globalInducedSection (f : C₀(G ⧸ L,N)) : G →ᵇ N :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun g => α g⁻¹ (f (QuotientGroup.mk g)))
    (α.continuous_uncurry.comp (continuous_inv.prodMk (f.continuous.comp QuotientGroup.continuous_mk))) ‖f‖
    (fun _ => (α.norm_apply _ _).trans_le (f.toBCF.norm_coe_le_norm _))

omit [α.PreservesStar] in
@[simp] theorem globalInducedSection_apply (f : C₀(G ⧸ L,N)) (g : G) : globalInducedSection L α f g = α g⁻¹ (f (QuotientGroup.mk g)) := rfl

theorem globalInducedSection_mem (f : C₀(G ⧸ L,N)) : globalInducedSection L α f ∈ inducedSubalgebra L β := by
  refine ⟨fun g k => ?_,fun ε hε => ?_⟩
  · change α (g*(k:G))⁻¹ (f (QuotientGroup.mk (g*(k:G)))) = α (k:G)⁻¹ (α g⁻¹ (f (QuotientGroup.mk g)))
    rw [QuotientGroup.mk_mul_of_mem g k.property,mul_inv_rev,α.mul_apply]
  · have hf : ∀ᶠ q : G ⧸ L in cocompact _, ‖f q‖ < ε := ((tendsto_order.mp ((continuous_norm.tendsto (0:N)).comp f.zero_at_infty')).2 ε (by simpa using hε))
    obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp hf
    refine ⟨K,hK,fun g hg => ?_⟩
    change ‖α g⁻¹ (f (QuotientGroup.mk g))‖ < ε
    rw [α.norm_apply]
    exact hsub hg

def globalInducedHom : C₀(G ⧸ L,N) →⋆ₙₐ[ℂ] Induced L β where
  toFun f := ⟨globalInducedSection L α f,globalInducedSection_mem L α f⟩
  map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun g => map_zero (α g⁻¹))
  map_add' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun g => map_add (α g⁻¹) _ _)
  map_mul' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun g => map_mul (α g⁻¹) _ _)
  map_smul' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => α.map_smul _ _ _)
  map_star' _ := Subtype.ext (BoundedContinuousFunction.ext fun g => IsometricAction.PreservesStar.map_star (α := α) g⁻¹ _)

@[simp] theorem globalInducedHom_apply (f : C₀(G ⧸ L,N)) (g : G) :
    (globalInducedHom L α f : G →ᵇ N) g = α g⁻¹ (f (QuotientGroup.mk g)) := rfl

def globalUninducedFun (f : Induced L β) : G ⧸ L → N :=
  Quotient.lift (fun g => α g ((f : G →ᵇ N) g)) fun a b h => by
    let k : L := ⟨a⁻¹*b,(QuotientGroup.eq (s := L)).mp (Quotient.sound h)⟩
    have he : b = a*(k:G) := (mul_inv_cancel_left a b).symm
    rw [he,f.apply_mul,α.mul_apply]
    change α a ((f : G →ᵇ N) a) = α a (α (k:G) (α (k:G)⁻¹ ((f : G →ᵇ N) a)))
    exact congrArg (α a) (by rw [← α.mul_apply,mul_inv_cancel,α.one_apply]) |>.symm

omit [IsTopologicalGroup G] [α.StronglyContinuous] in
@[simp] theorem globalUninducedFun_apply (f : Induced L β) (g : G) : globalUninducedFun L α f (QuotientGroup.mk g) = α g ((f : G →ᵇ N) g) := rfl

def globalUninducedSection (f : Induced L β) : C₀(G ⧸ L,N) where
  toFun := globalUninducedFun L α f
  continuous_toFun := (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr
    (α.continuous_uncurry.comp (continuous_id.prodMk (f : G →ᵇ N).continuous))
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K,hK,h⟩ := f.vanishes ε hε
    filter_upwards [hK.compl_mem_cocompact] with q hq
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    rw [globalUninducedFun_apply,dist_zero_right,α.norm_apply]
    exact h g hq

theorem globalInducedHom_leftInverse : Function.LeftInverse (globalUninducedSection L α) (globalInducedHom L α) := by
  intro f
  ext q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  change α g (α g⁻¹ (f (QuotientGroup.mk g))) = f (QuotientGroup.mk g)
  rw [← α.mul_apply,mul_inv_cancel,α.one_apply]

theorem globalInducedHom_rightInverse : Function.RightInverse (globalUninducedSection L α) (globalInducedHom L α) := by
  intro f
  apply Subtype.ext
  ext g
  change α g⁻¹ (α g ((f : G →ᵇ N) g)) = (f : G →ᵇ N) g
  rw [← α.mul_apply,inv_mul_cancel,α.one_apply]

def globalInducedEquiv : C₀(G ⧸ L,N) ≃⋆ₐ[ℂ] Induced L β :=
  StarAlgEquiv.ofBijective (globalInducedHom L α)
    ⟨(globalInducedHom_leftInverse L α).injective,(globalInducedHom_rightInverse L α).surjective⟩

theorem globalInducedHom_equivariant (g : G) (f : C₀(G ⧸ L,N)) :
    globalInducedHom L α (diagonalC0Action α g f) = inducedAction L β g (globalInducedHom L α f) := by
  apply Subtype.ext
  ext h
  change α h⁻¹ (α g (f (g⁻¹ • (QuotientGroup.mk h : G ⧸ L)))) = α (g⁻¹*h)⁻¹ (f (QuotientGroup.mk (g⁻¹*h)))
  rw [mul_inv_rev,inv_inv,α.mul_apply]
  rfl

end Bost.Lafforgue.Dirac
