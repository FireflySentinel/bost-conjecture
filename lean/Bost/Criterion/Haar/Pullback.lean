module

public import Bost.Criterion.Haar.Objects
public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]


theorem pullback_class {A B D : Obj.{u} 𝕜 G} (f : EquivHom A B) (c : B.Cycle D) :
    ofHom f ≫ cls c = cls (c.homPullback f.toHom f.norm_le f.equivariant) := by
  have : Fact (IsCStar 𝕜 B.alg.carrier) := ⟨B.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 D.alg.carrier) := ⟨D.admissible.2.1⟩
  obtain ⟨d,hd,hs⟩ := Uniqueness.exists_isSA_rep c
  have h : cls d = cls c := hd
  obtain ⟨e,hp,hq⟩ := exists_isKasparovProduct_homCycle B.admissible.2.1 A.admissible.2.1
    D.admissible.2.1 f.toHom f.norm_le f.equivariant d hs
  rw [← h, ofHom_eq_of_isHomomorphismCycle f _ (isHomomorphismCycle_homCycle B.admissible.2.1 f.toHom f.norm_le f.equivariant),
    comp_eq_of_isKasparovProduct _ _ _ hp]
  exact hq.trans (congrArg (ContinuousKasparovHomotopyClasses.pullbackCoefficients
    (β := D.alg.action) f.toHom f.norm_le f.equivariant) hd)

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]
  {Y W : CocompactSubspace G X}

theorem restrict_class (h : Y ≤ W) {D : Obj.{u} 𝕜 G} (c : (spaceObj 𝕜 Y).Cycle D) :
    ofHom (restrict h) ≫ cls c = cls (X := spaceObj 𝕜 W) (Y := D) (restrictCycle h c) :=
  pullback_class (restrict h) c

end Bost.Criterion.Haar
