module

public import Bost.KK.Coproduct.Rotation
public import Bost.KK.Coproduct.Normalize

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]


theorem essential_rep {R : Obj.{u} 𝕜 G} (f : R ⟶ Y) :
    ∃ c : R.Cycle Y, cls c = f ∧ star c.operator = c.operator ∧ ‖c.operator‖ ≤ 1 ∧ Essential c := by
  obtain ⟨c,rfl,hc,-⟩ := bounded_rep f
  obtain ⟨d,he,hs,hd⟩ := exists_essential c hc
  exact ⟨normalize d hs,(normalize_class d hs).trans he,normalize_sa d hs,normalize_bound d hs,hd⟩

theorem desc_exists (f : ∀ i, X i ⟶ Y) :
    ∃ g : obj X ⟶ Y, ∀ i, ofHom (ιHom X i) ≫ g = f i := by
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  choose c he hs kc hc using fun i => essential_rep (f i)
  exact ⟨cls (cycle c zero_le_one kc), fun i => (component_class c kc i (hc i) hs).trans (he i)⟩

end Bost.KK.Coproduct
