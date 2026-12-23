module

public import Bost.Amenable.ProperSliceInductionDensity

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty CStarAlgebra BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.SliceData

open Bost.KK Bost.Statement Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] {P : ProperSupportedObject.{max u v,v} G} {K : Subgroup G}
  [IsClosed (K : Set G)] (D : SliceData P K)

def inductionHom : EquivHom P.obj (D.fiberObj.ind K) where
  toHom := D.sectionHom
  equivariant := D.sectionHom_equivariant

def inductionStarEquiv : P.obj.alg.carrier ≃⋆ₐ[ℂ] (D.fiberObj.ind K).alg.carrier :=
  StarAlgEquiv.ofBijective D.sectionHom ⟨D.sectionHom_injective,D.sectionHom_surjective⟩

theorem inductionStarEquiv_apply (a : P.obj.alg.carrier) :
    D.inductionStarEquiv a = D.inductionHom.toHom a := rfl

def inductionInvHom : EquivHom (D.fiberObj.ind K) P.obj where
  toHom := NonUnitalStarAlgHom.ofClass D.inductionStarEquiv.symm
  equivariant g b := by
    change D.inductionStarEquiv.symm ((D.fiberObj.ind K).alg.action g b) =
      P.obj.alg.action g (D.inductionStarEquiv.symm b)
    apply D.inductionStarEquiv.injective
    have h := D.inductionHom.equivariant g (D.inductionStarEquiv.symm b)
    have hb : D.inductionHom.toHom (D.inductionStarEquiv.symm b) = b :=
      D.inductionStarEquiv.apply_symm_apply b
    rw [hb] at h
    exact (D.inductionStarEquiv.apply_symm_apply _).trans h.symm

def fiberInductionIso : P.obj ≅ D.fiberObj.ind K where
  hom := ofHom D.inductionHom
  inv := ofHom D.inductionInvHom
  hom_inv_id := by
    rw [← ofHom_comp]
    have h : D.inductionHom.comp D.inductionInvHom = EquivHom.id P.obj := by
      ext a
      exact D.inductionStarEquiv.symm_apply_apply a
    rw [h,ofHom_id]
  inv_hom_id := by
    rw [← ofHom_comp]
    have h : D.inductionInvHom.comp D.inductionHom = EquivHom.id (D.fiberObj.ind K) := by
      ext a
      exact D.inductionStarEquiv.apply_symm_apply a
    rw [h,ofHom_id]

end Bost.Amenable.HigsonKasparov.SliceData

namespace Bost.Amenable.HigsonKasparov

open Bost.KK
universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] (P : ProperSupportedObject.{max u v,v} G)

theorem exists_fiberInductionIso (K : Subgroup G) (hK : IsCompact (K : Set G))
    (π : P.space → G ⧸ K) (hπ : Continuous π) (he : ∀ (g : G) (x : P.space), π (g•x)=g•π x) :
    ∃ B : Obj.{max u v} ℂ K, Nonempty (letI : IsClosed (K : Set G) := hK.isClosed; P.obj ≅ B.ind K) := by
  let _ : IsClosed (K : Set G) := hK.isClosed
  let D : SliceData P K := ⟨π,hπ,he⟩
  exact ⟨D.fiberObj,⟨D.fiberInductionIso⟩⟩

end Bost.Amenable.HigsonKasparov
