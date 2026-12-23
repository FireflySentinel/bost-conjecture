module

public import Bost.Strict.Restore

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

open scoped Matrix.Norms.Operator

variable {A : Type*} [TopologicalSpace A] [LocallyCompactSpace A]

theorem cont_coeffMap {T : Orbit G} (u : A → Idems 𝕜 G T.T ι → Idems 𝕜 G T.T κ)
    (hu : Continuous fun z : A × Idems 𝕜 G T.T ι => u z.1 z.2)
    (he : ∀ a p q, Equal p q → Equal (u a p) (u a q)) :
    Continuous fun z : A × Reduced 𝕜 G T.T ι => reduce (u z.1 z.2.out) := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  apply (cont_reduce.comp hu).congr
  intro z
  exact reduce_eq.mpr (he _ _ _ (reduce_eq.mp (Quotient.out_eq (reduce z.2)).symm))

theorem descend (f : A → Coend 𝕜 G (EFin G) ι → Coend 𝕜 G (EFin G) κ)
    (h : ∀ (T : Orbit G), Nonempty (Weight T (EFin G)) →
      ∃ u : A → Idems 𝕜 G T.T ι → Idems 𝕜 G T.T κ,
        (Continuous fun z : A × Idems 𝕜 G T.T ι => u z.1 z.2) ∧
        (∀ a p q, Equal p q → Equal (u a p) (u a q)) ∧
        (∀ a v p, f a (fromOrbit v p) = fromOrbit v (u a p))) :
    Continuous fun z : A × Coend 𝕜 G (EFin G) ι => f z.1 z.2 := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  let H : (Σ T : Orbit G, (Weight T (EFin G) × Reduced 𝕜 G T.T ι) × A) →
      Coend 𝕜 G (EFin G) κ := fun b => f b.2.2 (Quot.mk _ ⟨b.1,b.2.1⟩)
  have hh : Continuous H := by
    apply continuous_sigma
    intro T
    by_cases hv : Nonempty (Weight T (EFin G))
    · obtain ⟨u,hu,he,hf⟩ := h T hv
      have hc : Continuous fun z : (Weight T (EFin G) × Reduced 𝕜 G T.T ι) × A =>
          (Quot.mk _ ⟨T,z.1.1,reduce (u z.2 z.1.2.out)⟩ : Coend 𝕜 G (EFin G) κ) :=
        continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_fst.fst.prodMk
          ((cont_coeffMap u hu he).comp (continuous_snd.prodMk continuous_fst.snd))))
      apply hc.congr
      rintro ⟨⟨v,p⟩,a⟩
      change fromOrbit v (u a p.out) = f a (Quot.mk _ ⟨T,v,p⟩)
      rw [← hf,fromOrbit,show reduce p.out = p from Quotient.out_eq p]
    · have : IsEmpty (Weight T (EFin G)) := not_nonempty_iff.mp hv
      exact continuous_of_discreteTopology
  exact hh.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

end Bost.Strict
