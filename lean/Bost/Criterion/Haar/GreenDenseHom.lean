module

public import Bost.Analytic.DenseStarCompletion
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Bost.Criterion.Haar.GreenFullCorner

@[expose] public noncomputable section

open Function

namespace Bost.Criterion.Haar.Green

theorem exists_bijective_hom_of_dense {E X Y : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
    [StarRing E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [NonUnitalCStarAlgebra X]
    [NonUnitalCStarAlgebra Y] (e : E →⋆ₙₐ[ℂ] X) (f : E →⋆ₙₐ[ℂ] Y) (he : DenseRange e)
    (hf : DenseRange f) (hn : ∀ x, ‖f x‖ = ‖e x‖) :
    ∃ g : X →⋆ₙₐ[ℂ] Y, Bijective g ∧ ∀ x, g (e x) = f x := by
  have hl (x : E) : ‖f x‖ ≤ ‖e x‖ := (hn x).le
  have hr (x : E) : ‖e x‖ ≤ ‖f x‖ := (hn x).ge
  set g := Analytic.extendDenseStarHom e f he hl with hg
  set k := Analytic.extendDenseStarHom f e hf hr with hk
  have hge (x : E) : g (e x) = f x := Analytic.extendDenseStarHom_apply e f he hl x
  have hkf (x : E) : k (f x) = e x := Analytic.extendDenseStarHom_apply f e hf hr x
  have hgc : Continuous g := Analytic.continuous_extendDenseStarHom e f he hl
  have hkc : Continuous k := Analytic.continuous_extendDenseStarHom f e hf hr
  have hkg : LeftInverse k g := congrFun (he.equalizer (hkc.comp hgc) continuous_id
    (by
      funext x
      change k (g (e x)) = e x
      rw [hge, hkf]))
  have hgk : RightInverse k g := congrFun (hf.equalizer (hgc.comp hkc) continuous_id
    (by
      funext x
      change g (k (f x)) = f x
      rw [hkf, hge]))
  exact ⟨g, ⟨hkg.injective, hgk.surjective⟩, hge⟩

theorem exists_bijective_closedSubHom {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
    [StarRing E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] {C C' : Type*}
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra C'] {S : NonUnitalStarSubalgebra ℂ C}
    {hS : IsClosed (S : Set C)} {S' : NonUnitalStarSubalgebra ℂ C'}
    {hS' : IsClosed (S' : Set C')} (e : E →⋆ₙₐ[ℂ] ClosedSub S hS)
    (f : E →⋆ₙₐ[ℂ] ClosedSub S' hS')
    (he : ∀ x : ClosedSub S hS, x.val ∈ closure (Set.range fun a => (e a).val))
    (hf : ∀ x : ClosedSub S' hS', x.val ∈ closure (Set.range fun a => (f a).val))
    (hn : ∀ x, ‖(f x).val‖ = ‖(e x).val‖) :
    ∃ g : ClosedSub S hS →⋆ₙₐ[ℂ] ClosedSub S' hS', Bijective g ∧ ∀ x, g (e x) = f x := by
  have he' : DenseRange e := fun x => by
    rw [ClosedSub.isInducing_val.closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]
    exact he x
  have hf' : DenseRange f := fun x => by
    rw [ClosedSub.isInducing_val.closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]
    exact hf x
  exact exists_bijective_hom_of_dense e f he' hf' hn

end Bost.Criterion.Haar.Green
