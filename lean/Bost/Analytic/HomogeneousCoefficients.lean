module

public import Bost.CrossedProduct.Basic
public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open Set Filter Topology

namespace Bost.Analytic

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] (α : IsometricAction 𝕜 G A)

omit [IsTopologicalGroup G] in
theorem continuous_action_apply (hα : ∀ a : A, Continuous (fun g => α g a)) :
    Continuous (fun p : G × A => α p.1 p.2) := by
  let : α.StronglyContinuous := ⟨hα⟩
  exact α.continuous_uncurry

variable (J : Subgroup G)

structure HomogeneousSection where
  toContinuousMap : C(G, A)
  equivariant (g : G) (j : J) : toContinuousMap (g * j) = α (j : G)⁻¹ (toContinuousMap g)
  vanishes (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : G ⧸ J in cocompact _,
    ∀ g : G, QuotientGroup.mk g = x → ‖toContinuousMap g‖ < ε

namespace HomogeneousSection

omit [IsTopologicalGroup G] in
@[ext] theorem ext {f g : HomogeneousSection α J} (h : ∀ x, f.toContinuousMap x = g.toContinuousMap x) : f = g := by
  have he : f.toContinuousMap = g.toContinuousMap := ContinuousMap.ext h
  cases f; cases g; congr

variable {α J}

def ofC0 (hα : ∀ a : A, Continuous (fun g => α g a)) (f : C₀(G ⧸ J, A)) : HomogeneousSection α J where
  toContinuousMap := ⟨fun g => α g⁻¹ (f (QuotientGroup.mk g)),
    (continuous_action_apply α hα).comp (continuous_inv.prodMk (f.continuous.comp QuotientGroup.continuous_mk))⟩
  equivariant g j := by
    change α (g * (j : G))⁻¹ (f (QuotientGroup.mk (g * j))) = α (j : G)⁻¹ (α g⁻¹ (f (QuotientGroup.mk g)))
    rw [QuotientGroup.mk_mul_of_mem g j.property, mul_inv_rev, α.mul_apply]
  vanishes ε hε := by
    filter_upwards [Metric.tendsto_nhds.mp f.zero_at_infty' ε hε] with x hx g hg
    change ‖α g⁻¹ (f (QuotientGroup.mk g))‖ < ε
    rw [α.norm_apply, hg]
    change dist (f x) 0 < ε at hx
    rwa [dist_zero_right] at hx

omit [IsTopologicalGroup G] in
theorem wellDefined (f : HomogeneousSection α J) {g h : G}
    (he : (QuotientGroup.mk g : G ⧸ J) = QuotientGroup.mk h) :
    α g (f.toContinuousMap g) = α h (f.toContinuousMap h) := by
  have hj : g⁻¹ * h ∈ J := QuotientGroup.eq.mp he
  have hf := f.equivariant g ⟨g⁻¹ * h, hj⟩
  change f.toContinuousMap (g * (g⁻¹ * h)) = α (g⁻¹ * h)⁻¹ (f.toContinuousMap g) at hf
  rw [mul_inv_cancel_left] at hf
  rw [hf, ← α.mul_apply, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_inv]

def toC0 (hα : ∀ a : A, Continuous (fun g => α g a)) (f : HomogeneousSection α J) : C₀(G ⧸ J, A) := by
  let funOnCosets (x : G ⧸ J) : A := Quotient.liftOn' x (fun g => α g (f.toContinuousMap g))
    fun _ _ he => f.wellDefined (Quotient.sound' he)
  have happly (g : G) : funOnCosets (QuotientGroup.mk g) = α g (f.toContinuousMap g) := rfl
  refine ⟨⟨funOnCosets, ?_⟩, ?_⟩
  · apply (QuotientGroup.isQuotientMap_mk J).continuous_iff.mpr
    exact (continuous_action_apply α hα).comp (continuous_id.prodMk f.toContinuousMap.continuous)
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [f.vanishes ε hε] with x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change dist (funOnCosets (QuotientGroup.mk g)) 0 < ε
    rw [happly, dist_zero_right, α.norm_apply]
    exact hx g rfl

omit [IsTopologicalGroup G] in
@[simp] theorem toC0_apply (hα : ∀ a : A, Continuous (fun g => α g a))
    (f : HomogeneousSection α J) (g : G) : f.toC0 hα (QuotientGroup.mk g) = α g (f.toContinuousMap g) := rfl

@[simp] theorem ofC0_apply (hα : ∀ a : A, Continuous (fun g => α g a))
    (f : C₀(G ⧸ J, A)) (g : G) : (ofC0 hα f).toContinuousMap g = α g⁻¹ (f (QuotientGroup.mk g)) := rfl

def equivC0 (hα : ∀ a : A, Continuous (fun g => α g a)) : C₀(G ⧸ J, A) ≃ HomogeneousSection α J where
  toFun := ofC0 hα
  invFun := toC0 hα
  left_inv f := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [toC0_apply, ofC0_apply, ← α.mul_apply, mul_inv_cancel, α.one_apply]
  right_inv f := by
    apply ext
    intro g
    rw [ofC0_apply, toC0_apply, ← α.mul_apply, inv_mul_cancel, α.one_apply]

theorem ofC0_translate_apply (hα : ∀ a : A, Continuous (fun g => α g a))
    (f : C₀(G ⧸ J, A)) (g h : G) :
    (ofC0 hα f).toContinuousMap (g⁻¹ * h) =
      α h⁻¹ (α g (f (g⁻¹ • (QuotientGroup.mk h : G ⧸ J)))) := by
  rw [ofC0_apply, ← α.mul_apply, mul_inv_rev, inv_inv]
  rfl

theorem ofC0_translate_at_base (hα : ∀ a : A, Continuous (fun g => α g a))
    (f : C₀(G ⧸ J, A)) (j : J) :
    (ofC0 hα f).toContinuousMap ((j : G)⁻¹) = α j (f (QuotientGroup.mk 1)) := by
  have hj : (QuotientGroup.mk (s := J) (j : G)⁻¹) = QuotientGroup.mk 1 := by
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact J.inv_mem j.property
  rw [ofC0_apply, hj, inv_inv]

end HomogeneousSection
end Bost.Analytic
