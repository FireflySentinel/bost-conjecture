module

public import Bost.Amenable.Asymptotic.Eta
public import Bost.Amenable.Asymptotic.ConstantPath
public import Bost.Amenable.Asymptotic.FiberRestriction
public import Bost.Amenable.Asymptotic.RestrictGeneric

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

theorem isEta_restrict (P : OddCycle A B.path) {t : I} (F : ModuleFiber P.target t c.target)
    (hrep : ∀ (a : A.alg.carrier) (x : P.target.module.hilbert.V),
      (c.representation a).val (F.map x) = F.map ((P.representation a).val x))
    (hop : ∀ x : P.target.module.hilbert.V,
      c.operator.val (F.map x) = F.map (P.operator.val x))
    (Φ : AsymptoticMorphism (suspensionAction A.alg.action 1) P.target.compacts.alg.action)
    (hΦ : P.IsEta Φ) :
    c.IsEta (compGAlgebra P.target.compacts.alg c.target.compacts.alg Φ F.compactsHom
      F.compactsHom_equivariant) := by
  obtain ⟨w, hw⟩ := hΦ
  have hr (a : A.alg.carrier) : F.operatorHom (P.representation a) = c.representation a :=
    F.operatorHom_eq (hrep a)
  have ho : F.operatorHom P.operator = c.operator := F.operatorHom_eq hop
  have hp (a : A.alg.carrier) : F.operatorHom (P.product a) = c.product a := by
    rw [product, product, map_mul, hr, ho]
  have hcl (x : c.target.module.hilbert.adjointable) (hx : x ∈ c.centralSet) :
      ∃ y ∈ P.centralSet, F.operatorHom y = x := by
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨_, Or.inl (mem_range_self a), hr a⟩
    · exact ⟨_, Or.inr (mem_range_self a), hp a⟩
  have hsa (t : Set.Ici (1 : ℝ)) : IsSelfAdjoint (w.unit t) := by
    obtain ⟨b, hb⟩ := w.positive t
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  have hcomm (k : P.target.compacts.alg.carrier) :
      c.target.compactsInclusion (F.compactsHom k) =
        F.operatorHom (P.target.compactsInclusion k) := rfl
  obtain ⟨w0, hw0⟩ := exists_restrictedUnit P.target.compacts.alg c.target.compacts.alg
    P.target.compactsInclusion c.target.compactsInclusion F.compactsHom F.operatorHom hcomm
    F.continuous_operatorHom F.norm_compactsHom_le F.compactsHom_equivariant hcl w
    (fun k => F.tendsto_compactsHom_mul (fun t => w.unit t) w.norm_le_one w.approximate k)
  refine ⟨w0, fun f a => ?_⟩
  have h := tendsto_restrictedCentral P.target.compacts.alg c.target.compacts.alg
    P.target.compactsInclusion c.target.compactsInclusion F.compactsHom F.operatorHom hcomm
    F.continuous_operatorHom (x := fun t => Φ.map t (scalarCoefficientSection f a))
    (w := fun t => w.unit t) hsa f (hw f a)
  rw [hp] at h
  simp only [hw0]
  exact h

end OddCycle

end Bost.Asymptotic
