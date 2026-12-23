module

public import Bost.Almost.GradedChartNull
public import Bost.Almost.GammaVanishing
public import Bost.Almost.Compact
public import Bost.Criterion.Haar.WeakCondition
public import Bost.Criterion.Haar.Objects
public import Bost.LieQuotient.Orthogonal

@[expose] public noncomputable section

open Bost.Analytic Bost.KK Bost.Lafforgue Bost.Almost Bost.Statement
open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.LieQuotient.SymmetricModel

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (M : SymmetricModel H)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
    (N : Obj.{0} ℂ H)

local instance : LocallyCompactSpace M.Ktilde := M.isClosed_Ktilde.locallyCompactSpace

theorem chartHaarVanishing_of_stabilizer_zero_compact
    (hK : IsZero (N.res M.Ktilde))
    (hQ : IsCompact (M.ρ.range : Set (Matrix.GeneralLinearGroup (Fin M.n) ℝ))) :
    Bost.Criterion.Haar.vanishingK μ N.alg.action := by
  have htop : M.Ktilde = ⊤ := by
    apply eq_top_iff.mpr
    intro g _
    change M.ρ g ∈ orthogonalGL M.n
    exact le_orthogonalGL_of_isCompact M.ρ.range hQ M.transpose_mem_range ⟨g,rfl⟩
  let q : H →* M.Ktilde :=
    { toFun := fun g => ⟨g,htop.symm ▸ Subgroup.mem_top g⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hq : Continuous q := continuous_id.subtype_mk _
  have hz := (Bost.KK.pullback q hq).map_isZero hK
  have hsub : Continuous M.Ktilde.subtype := continuous_subtype_val
  change IsZero ((N.pullback M.Ktilde.subtype hsub).pullback q hq) at hz
  rw [Bost.KK.Obj.pullback_pullback] at hz
  have hq' : M.Ktilde.subtype.comp q = MonoidHom.id H := MonoidHom.ext (fun _ => rfl)
  have hid (f : H →* H) (hf : Continuous f) (e : f = MonoidHom.id H)
      (h : IsZero (N.pullback f hf)) : IsZero N := by
    subst e
    rwa [Bost.KK.Obj.pullback_id] at h
  exact haarK_zero_of_isZero N μ (hid _ _ hq' hz)

end Bost.LieQuotient.SymmetricModel
