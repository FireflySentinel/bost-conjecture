module

public import Bost.KK.Induction
public import Bost.Almost.InducedNull
public import Bost.KK.Zero

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MeasureTheory MeasureTheory.Measure

namespace Bost.KK

open Statement Analytic Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (K : Subgroup G) [hK : IsClosed (K : Set G)] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

local instance : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set G)

include μ in
theorem Obj.ind_isZero (B : Obj.{max u v} ℂ K) (hB : IsZero B) : IsZero (B.ind K) := by
  let c := selfCycle (EquivHom.id B)
  let C := B.ind K
  let d := selfCycle (EquivHom.id C)
  have hc : cls c = 𝟙 B :=
    (ofHom_eq_cls_selfCycle (EquivHom.id B)).symm.trans (ofHom_id B)
  have hd : cls d = 𝟙 C :=
    (ofHom_eq_cls_selfCycle (EquivHom.id C)).symm.trans (ofHom_id C)
  have h₀ : cls c = (0 : B ⟶ B) := hc.trans ((IsZero.iff_id_eq_zero _).mp hB)
  have h₁ := inducedIdentity_null (β := B.alg.action) K μ (inducedCutoffPartition K μ hK)
    (RealCStar.mem_closure_span_mul_star_rclike B.admissible.2.1) h₀
  exact (IsZero.iff_id_eq_zero C).mpr (hd.symm.trans h₁)

end Bost.KK
