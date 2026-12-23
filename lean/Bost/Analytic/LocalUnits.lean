module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public noncomputable section

open Topology

namespace Bost.Analytic

section Group

variable {D R : Type*} [Group D] [Group R] [TopologicalSpace D] [TopologicalSpace R]
    [IsTopologicalGroup D] (p : D →* R) {V : Set R}
    (t : V → D) (ht : ∀ v, p (t v) = v.val)

def localGroupProduct (hp : Continuous p) (ht' : Continuous t) :
    (p ⁻¹' V : Set D) ≃ₜ p.ker × V := by
  let image : (p ⁻¹' V : Set D) → V := fun v => ⟨p v.val, v.property⟩
  let fiber : (p ⁻¹' V : Set D) → p.ker := fun v => ⟨v.val * (t (image v))⁻¹, by
    change p (v.val * (t (image v))⁻¹) = 1
    rw [map_mul, map_inv, ht]
    exact mul_inv_cancel _⟩
  let lift : p.ker × V → (p ⁻¹' V : Set D) := fun v => ⟨v.1.val * t v.2, by
    have h : p v.1.val = 1 := v.1.property
    change p (v.1.val * t v.2) ∈ V
    rw [map_mul, h, ht, one_mul]
    exact v.2.property⟩
  refine ⟨⟨fun v => (fiber v, image v), lift, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    exact Subtype.ext (by simp [lift, fiber, mul_assoc])
  · intro v
    have h : p v.1.val = 1 := v.1.property
    have he : image (lift v) = v.2 := Subtype.ext (by
      change p (v.1.val * t v.2) = v.2.val
      rw [map_mul, h, ht, one_mul])
    refine Prod.ext (Subtype.ext ?_) he
    change v.1.val * t v.2 * (t (image (lift v)))⁻¹ = v.1.val
    rw [he]
    simp [mul_assoc]
  · have h : Continuous image := (hp.comp continuous_subtype_val).subtype_mk _
    exact ((continuous_subtype_val.mul (ht'.comp h).inv).subtype_mk _).prodMk h
  · exact ((continuous_subtype_val.comp continuous_fst).mul
      (ht'.comp continuous_snd)).subtype_mk _

variable [IsTopologicalGroup R]

def localGroupProductAt (hp : Continuous p) (ht' : Continuous t) (x : D) :
    {v : D // (p x)⁻¹ * p v ∈ V} ≃ₜ p.ker × {v : R // (p x)⁻¹ * v ∈ V} := by
  let w : {v : R // (p x)⁻¹ * v ∈ V} → V := fun v => ⟨(p x)⁻¹ * v.val, v.property⟩
  let s := fun v => x * t (w v)
  have hs (v : {v : R // (p x)⁻¹ * v ∈ V}) : p (s v) = v.val := by
    change p (x * t (w v)) = v.val
    rw [map_mul, ht]
    simp [w, ← mul_assoc]
  have hcont : Continuous w := (continuous_const.mul continuous_subtype_val).subtype_mk _
  exact localGroupProduct p s hs hp (continuous_const.mul (ht'.comp hcont))

omit [TopologicalSpace D] [IsTopologicalGroup D] in
include ht in
theorem isOpen_range_of_localSection (hV : IsOpen V) (h₁ : (1 : R) ∈ V) :
    IsOpen (Set.range p) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  have hopen : IsOpen {v : R | (p x)⁻¹ * v ∈ V} := hV.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (hopen.mem_nhds (by simpa using h₁)) ?_
  intro v hv
  refine ⟨x * t ⟨(p x)⁻¹ * v, hv⟩, ?_⟩
  rw [map_mul, ht]
  simp [← mul_assoc]

end Group

variable {E Q : Type*} [NormedRing E] [NormedRing Q] [HasSummableGeomSeries E]
    (q : E →+* Q) (s : Q → E)

def unitSectionDomain : Set Qˣ :=
  {v | IsUnit (1 + s (v.val - 1))}

theorem unitSectionDomain_open (hs : Continuous s) : IsOpen (unitSectionDomain s) :=
  Units.isOpen.preimage (continuous_const.add (hs.comp (Units.continuous_val.sub continuous_const)))

omit [HasSummableGeomSeries E] in
theorem one_mem_unitSectionDomain (hs : s 0 = 0) : 1 ∈ unitSectionDomain s := by
  change IsUnit (1 + s (1 - 1))
  simp [hs]

def liftUnitNearOne (v : unitSectionDomain s) : Eˣ := v.property.unit

omit [HasSummableGeomSeries E] in
@[simp] theorem liftUnitNearOne_val (v : unitSectionDomain s) :
    (liftUnitNearOne s v).val = 1 + s (v.val.val - 1) := v.property.unit_spec

theorem continuous_liftUnitNearOne (hs : Continuous s) : Continuous (liftUnitNearOne s) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun v : unitSectionDomain s => (liftUnitNearOne s v).val
  simp only [liftUnitNearOne_val]
  exact continuous_const.add
    (hs.comp ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const))

omit [HasSummableGeomSeries E] in
theorem map_liftUnitNearOne (hs : ∀ v, q (s v) = v) (v : unitSectionDomain s) :
    Units.map q.toMonoidHom (liftUnitNearOne s v) = v.val := by
  apply Units.ext
  change q (liftUnitNearOne s v).val = v.val.val
  rw [liftUnitNearOne_val, map_add, map_one, hs, add_sub_cancel]

theorem units_locally_split (hs : Continuous s) (hs0 : s 0 = 0)
    (hsq : ∀ v, q (s v) = v) :
    IsOpen (unitSectionDomain s) ∧ 1 ∈ unitSectionDomain s ∧
      Continuous (liftUnitNearOne s) ∧
      (∀ v : unitSectionDomain s, Units.map q.toMonoidHom (liftUnitNearOne s v) = v.val) :=
  ⟨unitSectionDomain_open s hs, one_mem_unitSectionDomain s hs0,
    continuous_liftUnitNearOne s hs, map_liftUnitNearOne q s hsq⟩

def unitFiberProduct (hq : Continuous q) (hs : Continuous s) (hsq : ∀ v, q (s v) = v)
    (x : Eˣ) :=
  localGroupProductAt (Units.map q.toMonoidHom) (liftUnitNearOne s)
    (map_liftUnitNearOne q s hsq) hq.units_map (continuous_liftUnitNearOne s hs) x

theorem isOpen_range_unitsMap (hs : Continuous s) (hs0 : s 0 = 0) (hsq : ∀ v, q (s v) = v) :
    IsOpen (Set.range (Units.map q.toMonoidHom)) :=
  isOpen_range_of_localSection (Units.map q.toMonoidHom) (liftUnitNearOne s)
    (map_liftUnitNearOne q s hsq) (unitSectionDomain_open s hs) (one_mem_unitSectionDomain s hs0)

theorem connectedComponent_one_subset_range_unitsMap
    (hs : Continuous s) (hs0 : s 0 = 0) (hsq : ∀ v, q (s v) = v) :
    connectedComponent (1 : Qˣ) ⊆ Set.range (Units.map q.toMonoidHom) := by
  let H := (Units.map q.toMonoidHom).range
  have ho : IsOpen (H : Set Qˣ) := isOpen_range_unitsMap q s hs hs0 hsq
  have hc : IsClosed (H : Set Qˣ) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hopen : IsOpen {v : Qˣ | z⁻¹ * v ∈ (H : Set Qˣ)} :=
      ho.preimage (continuous_const.mul continuous_id)
    have hz' : z ∈ {v : Qˣ | z⁻¹ * v ∈ (H : Set Qˣ)} := by
      change z⁻¹ * z ∈ H
      rw [inv_mul_cancel]
      exact H.one_mem
    refine Filter.mem_of_superset (hopen.mem_nhds hz') ?_
    intro v hv hv'
    change z⁻¹ * v ∈ H at hv
    apply hz
    simpa [mul_assoc] using H.mul_mem hv' (H.inv_mem hv)
  exact (show IsClopen (H : Set Qˣ) from ⟨hc, ho⟩).connectedComponent_subset H.one_mem

end Bost.Analytic
