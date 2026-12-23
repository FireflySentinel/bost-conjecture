module

public import Bost.Amenable.Asymptotic.EtaRestrict
public import Bost.Amenable.Asymptotic.EtaUniqueGeneric
public import Bost.KK.Suspension

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace OddCycle

variable {A B : Obj.{u} ℂ G} (c : OddCycle A B)

theorem eqvGen_of_isEta [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ φ' : AsymptoticMorphism (suspensionAction A.alg.action 1) c.target.compacts.alg.action)
    (h : c.IsEta φ) (h' : c.IsEta φ') :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ φ' := by
  have : c.target.compacts.alg.action.StronglyContinuous := c.target.compacts.continuous
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact eqvGen_homotopy_adjointable c.target.module.hilbert c.target.compacts.alg
    (multiplierAction c.target.module) c.target.compactsInclusion
    c.target.compactsInclusion_injective c.target.exists_compactsInclusion_mul
    c.target.compactsInclusion_equivariant c.product c.continuous_orbit_product
    c.product_mul_sub_mem
    (fun a b => by
      have h : c.product (a + b) - (c.product a + c.product b) = 0 := by
        simp only [product, map_add, add_mul, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    (fun r a => by
      have h : c.product (r • a) - r • c.product a = 0 := by
        simp only [product, map_smul, smul_mul_assoc, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    c.product_star_sub_mem A.alg.action c.translate_product_sub_mem
    (S := c.centralSet) subset_union_right w w' φ φ' hw hw'

theorem mk_eq_of_isEta [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ φ' : AsymptoticMorphism (suspensionAction A.alg.action 1) c.target.compacts.alg.action)
    (h : c.IsEta φ) (h' : c.IsEta φ') :
    Quotient.mk (moduleHomotopySetoid A.susp B) ⟨c.target, φ⟩ =
      Quotient.mk (moduleHomotopySetoid A.susp B) ⟨c.target, φ'⟩ :=
  c.target.classes_eq_of_eqvGen (A := A.susp) (c.eqvGen_of_isEta φ φ' h h')

theorem mk_eq_of_homotopy [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] {c d : OddCycle A B} (H : OddHomotopy c d)
    (φ : AsymptoticMorphism (suspensionAction A.alg.action 1) c.target.compacts.alg.action)
    (ψ : AsymptoticMorphism (suspensionAction A.alg.action 1) d.target.compacts.alg.action)
    (hφ : c.IsEta φ) (hψ : d.IsEta ψ) :
    Quotient.mk (moduleHomotopySetoid A.susp B) ⟨c.target, φ⟩ =
      Quotient.mk (moduleHomotopySetoid A.susp B) ⟨d.target, ψ⟩ := by
  obtain ⟨Φ, hΦ⟩ := H.path.exists_isEta
  have h0 := c.isEta_restrict H.path H.start H.start_representation H.start_operator Φ hΦ
  have h1 := d.isEta_restrict H.path H.finish H.finish_representation H.finish_operator Φ hΦ
  refine (c.mk_eq_of_isEta φ _ hφ h0).trans (Eq.trans ?_ (d.mk_eq_of_isEta _ ψ h1 hψ))
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨?_⟩)
  exact
    { path := ⟨H.path.target, Φ⟩
      start := H.start
      finish := H.finish
      start_map := fun t a x => H.start.operatorHom_apply
        (H.path.target.compactsInclusion (Φ.map t a)) x
      finish_map := fun t a x => H.finish.operatorHom_apply
        (H.path.target.compactsInclusion (Φ.map t a)) x }

end OddCycle

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def oddEta (A B : Obj.{u} ℂ G) : OddClasses A B → Classes A.susp B :=
  Quotient.lift (fun c : OddCycle A B =>
    Quotient.mk (moduleHomotopySetoid A.susp B) ⟨c.target, c.exists_isEta.choose⟩)
    fun c d h => by
      induction h with
      | rel x y h =>
        obtain ⟨H⟩ := h
        exact OddCycle.mk_eq_of_homotopy H _ _ x.exists_isEta.choose_spec
          y.exists_isEta.choose_spec
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem oddEta_mk {A B : Obj.{u} ℂ G} (c : OddCycle A B)
    (φ : AsymptoticMorphism (suspensionAction A.alg.action 1) c.target.compacts.alg.action)
    (h : c.IsEta φ) :
    oddEta A B (Quotient.mk (oddHomotopySetoid A B) c) =
      Quotient.mk (moduleHomotopySetoid A.susp B) ⟨c.target, φ⟩ :=
  c.mk_eq_of_isEta _ φ c.exists_isEta.choose_spec h

end Bost.Asymptotic
