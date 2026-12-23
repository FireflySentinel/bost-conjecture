module

public import Bost.Amenable.Asymptotic.EtaEven
public import Bost.Amenable.Asymptotic.EtaEvenUnique
public import Bost.Amenable.Asymptotic.ConstantPath
public import Bost.Amenable.Asymptotic.FiberRestriction
public import Bost.Amenable.Asymptotic.RestrictGeneric
public import Bost.KK.Suspension

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace EvenCycle

variable {A B : Obj.{u} ℂ G} (c : EvenCycle A B)

theorem mk_eq_of_isEta [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ φ' : AsymptoticMorphism (suspensionAction (suspensionAction A.alg.action 1) 1)
      c.target.compacts.alg.action) (h : c.IsEta φ) (h' : c.IsEta φ') :
    Quotient.mk (moduleHomotopySetoid A.susp.susp B) ⟨c.target, φ⟩ =
      Quotient.mk (moduleHomotopySetoid A.susp.susp B) ⟨c.target, φ'⟩ := by
  have : c.target.compacts.alg.action.StronglyContinuous := c.target.compacts.continuous
  have : A.alg.action.PreservesStar := A.admissible.1
  obtain ⟨s, w, h1, h2, h3, h4, h5, hw⟩ := h
  obtain ⟨s', w', h1', h2', h3', h4', h5', hw'⟩ := h'
  refine c.target.classes_eq_of_eqvGen (A := A.susp.susp) ?_
  exact eqvGen_homotopy_even c.target.module.hilbert c.target.compacts.alg
    (multiplierAction c.target.module) c.target.compactsInclusion
    c.target.compactsInclusion_injective c.target.exists_compactsInclusion_mul
    c.target.compactsInclusion_equivariant A.alg.action c.representation
    c.representation_equivariant c.operator
    (fun a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_isometry a))
    (fun a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_coisometry a))
    (fun g a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_translate g a))
    (fun a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_commutator a))
    c.continuous_translate s s' ⟨h1, h2, h3, h4, h5⟩ ⟨h1', h2', h3', h4', h5'⟩ w w' φ φ' hw hw'

theorem isEta_restrict (P : EvenCycle A B.path) {t : I} (F : ModuleFiber P.target t c.target)
    (hrep : ∀ (a : A.alg.carrier) (x : P.target.module.hilbert.V),
      (c.representation a).val (F.map x) = F.map ((P.representation a).val x))
    (hop : ∀ x : P.target.module.hilbert.V,
      c.operator.val (F.map x) = F.map (P.operator.val x))
    (Φ : AsymptoticMorphism (suspensionAction (suspensionAction A.alg.action 1) 1)
      P.target.compacts.alg.action) (hΦ : P.IsEta Φ) :
    c.IsEta (compGAlgebra P.target.compacts.alg c.target.compacts.alg Φ F.compactsHom
      F.compactsHom_equivariant) := by
  obtain ⟨s, w, h1, h2, h3, h4, h5, hw⟩ := hΦ
  have hr (a : A.alg.carrier) : F.operatorHom (P.representation a) = c.representation a :=
    F.operatorHom_eq (hrep a)
  have ho : F.operatorHom P.operator = c.operator := F.operatorHom_eq hop
  have hcomm (k : P.target.compacts.alg.carrier) :
      c.target.compactsInclusion (F.compactsHom k) =
        F.operatorHom (P.target.compactsInclusion k) := rfl
  have hmem (m : P.target.module.hilbert.adjointable)
      (hm : m ∈ range P.target.compactsInclusion) :
      F.operatorHom m ∈ range c.target.compactsInclusion := by
    obtain ⟨k, hk⟩ := hm
    exact ⟨F.compactsHom k, (hcomm k).trans (congrArg F.operatorHom hk)⟩
  have hS (x : c.target.module.hilbert.adjointable)
      (hx : x ∈ range c.representation ∪ range fun y => F.operatorHom (s y)) :
      ∃ y ∈ range P.representation ∪ range s, F.operatorHom y = x := by
    rcases hx with ⟨a, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨_, Or.inl (mem_range_self a), hr a⟩
    · exact ⟨_, Or.inr (mem_range_self y), rfl⟩
  have hsa (t : Set.Ici (1 : ℝ)) : IsSelfAdjoint (w.unit t) := by
    obtain ⟨b, hb⟩ := w.positive t
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  obtain ⟨w0, hw0⟩ := exists_restrictedUnit P.target.compacts.alg c.target.compacts.alg
    P.target.compactsInclusion c.target.compactsInclusion F.compactsHom F.operatorHom hcomm
    F.continuous_operatorHom F.norm_compactsHom_le F.compactsHom_equivariant hS w
    (fun k => F.tendsto_compactsHom_mul (fun t => w.unit t) w.norm_le_one w.approximate k)
  refine ⟨fun y => F.operatorHom (s y), w0, fun x y => ?_, fun x y => ?_, fun r x => ?_,
    fun x => ?_, fun a => ?_, fun f x => ?_⟩
  · have h := hmem _ (h1 x y)
    rwa [map_sub, map_mul] at h
  · have h := hmem _ (h2 x y)
    rwa [map_sub, map_add] at h
  · have h := hmem _ (h3 r x)
    rwa [map_sub, map_smul] at h
  · have h := hmem _ (h4 x)
    rwa [map_sub, map_star] at h
  · have h := hmem _ (h5 a)
    rwa [map_sub, map_mul, map_sub, map_one, ho, hr] at h
  · have h := tendsto_restrictedCentral P.target.compacts.alg c.target.compacts.alg
      P.target.compactsInclusion c.target.compactsInclusion F.compactsHom F.operatorHom hcomm
      F.continuous_operatorHom (x := fun t => Φ.map t (scalarCoefficientSection f x))
      (w := fun t => w.unit t) hsa f (hw f x)
    simp only [hw0]
    exact h

theorem mk_eq_of_homotopy [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] {c d : EvenCycle A B} (H : EvenHomotopy c d)
    (φ : AsymptoticMorphism (suspensionAction (suspensionAction A.alg.action 1) 1)
      c.target.compacts.alg.action)
    (ψ : AsymptoticMorphism (suspensionAction (suspensionAction A.alg.action 1) 1)
      d.target.compacts.alg.action) (hφ : c.IsEta φ) (hψ : d.IsEta ψ) :
    Quotient.mk (moduleHomotopySetoid A.susp.susp B) ⟨c.target, φ⟩ =
      Quotient.mk (moduleHomotopySetoid A.susp.susp B) ⟨d.target, ψ⟩ := by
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

end EvenCycle

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def evenEta (A B : Obj.{u} ℂ G) : EvenClasses A B → Classes A.susp.susp B :=
  Quotient.lift (fun c : EvenCycle A B =>
    Quotient.mk (moduleHomotopySetoid A.susp.susp B) ⟨c.target, c.exists_isEta.choose⟩)
    fun c d h => by
      induction h with
      | rel x y h =>
        obtain ⟨H⟩ := h
        exact EvenCycle.mk_eq_of_homotopy H _ _ x.exists_isEta.choose_spec
          y.exists_isEta.choose_spec
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem evenEta_mk {A B : Obj.{u} ℂ G} (c : EvenCycle A B)
    (φ : AsymptoticMorphism (suspensionAction (suspensionAction A.alg.action 1) 1)
      c.target.compacts.alg.action) (h : c.IsEta φ) :
    evenEta A B (Quotient.mk (evenHomotopySetoid A B) c) =
      Quotient.mk (moduleHomotopySetoid A.susp.susp B) ⟨c.target, φ⟩ :=
  c.mk_eq_of_isEta _ φ c.exists_isEta.choose_spec h

end Bost.Asymptotic
