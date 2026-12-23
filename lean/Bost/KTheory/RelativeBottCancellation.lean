module

public import Bost.KTheory.ComplexBottCancellation
public import Bost.Analytic.RelativeRepresentatives
public import Bost.Analytic.RelativeK
public import Bost.TopK.Periodicity

@[expose] public section

noncomputable section
open scoped Classical
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic Bost.Period GenLoop

namespace Bost.KTheory

private theorem complex_axes_card (n : ℕ) : axisSize ℂ (-(n:ℤ)) 1 = n+2 := by
  apply Int.natCast_inj.mp
  rw [axisSize_cast,show bdim ℂ = 2 from rfl]
  push_cast
  rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg n)]
  ring

private def onceSuspendedAxes (N : Type) [Fintype N] :
    N ⊕ B ℂ ≃ axis ℂ (-(Fintype.card N : ℤ)) 1 := by
  have hc : Fintype.card (N ⊕ B ℂ) = axisSize ℂ (-(Fintype.card N : ℤ)) 1 := by
    rw [Fintype.card_sum, show Fintype.card (B ℂ) = 2 from
      (Fintype.card_congr (bottEnum ℂ)).trans (Fintype.card_fin 2)]
    exact (complex_axes_card (Fintype.card N)).symm
  exact (Fintype.equivFin _).trans ((finCongr hc).trans (axisEnum ℂ _ 1).symm)

private theorem stablyNull_of_complex_stage_zero {E : Type*}
    [NormedRing E] [NormOneClass E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {ι : Type} [Fintype ι] [DecidableEq ι] (j : ℤ)
    (p : Cubes E ι (axis ℂ j 1)) (hp : classAt (𝕜 := ℂ) (j := j) 0 p = 0) :
    StablyNull p :=
  stablyNull_of_classAt_zero (𝕜 := ℂ) (j := j)
    (fun p hp => complex_stable_bott_cancel p hp) 0 p hp

private theorem stablyNull_of_onceSuspended_class_zero {E : Type*}
    [NormedRing E] [NormOneClass E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
    (p : Cubes E ι N)
    (hp : classAt (𝕜 := ℂ) (j := -(Fintype.card N : ℤ)) 0
      (changeAxes (onceSuspendedAxes N) (Cubes.susp (𝕜 := ℂ) p)) = 0) :
    StablyNull p := by
  apply complex_stable_bott_cancel
  let e := onceSuspendedAxes N
  let s := Cubes.susp (𝕜 := ℂ) p
  let r := changeAxes e s
  have hz : StablyNull r := stablyNull_of_complex_stage_zero (-(Fintype.card N : ℤ)) r hp
  have hi := stablyNull_changeAxes e.symm r hz
  change StablyNull (changeAxes e.symm (changeAxes e s)) at hi
  rwa [Bost.Period.inverse] at hi

private theorem normalized_relative_classAt_zero {E Q : Type*}
    [NormedRing E] [NormedRing Q] [NormedAlgebra ℂ E] [NormedAlgebra ℂ Q]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : E →A[ℂ] Q) (j : ℤ) (h : Subsingleton (RelativeK q j))
    (p : Cubes E ι (axis ℂ j 1)) (hp : IsNormalized q p) :
    classAt (𝕜 := ℂ) (j := j) 0 p = 0 := by
  let k := classAt (𝕜 := ℂ) (j := j) 0 p
  have hz : TopK.map q j k = 0 := by
    change TopK.map q j (classAt (𝕜 := ℂ) (j := j) 0 p) = 0
    rw [map_classAt, onCubes_eq_const_of_normalized _ hp, classAt_const]
  let y : RelativeK q j := ⟨k, AddMonoidHom.mem_ker.mpr hz⟩
  exact congrArg Subtype.val (h.elim y 0)

private theorem normalized_relative_stablyNull {E Q : Type*}
    [NormedRing E] [NormedRing Q] [NormOneClass E] [NormedAlgebra ℂ E] [NormedAlgebra ℂ Q]
    [CompleteSpace E] {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
    (q : E →A[ℂ] Q) (h : ∀ j, Subsingleton (RelativeK q j))
    (p : Cubes E ι N) (hp : IsNormalized q p) : StablyNull p := by
  let e := onceSuspendedAxes N
  let s := Cubes.susp (𝕜 := ℂ) p
  let r := changeAxes e s
  have hs : IsNormalized q s := normalized_susp q hp
  have hr : IsNormalized q r := fun x => hs (x ∘ e)
  have hc := normalized_relative_classAt_zero q (-(Fintype.card N : ℤ)) (h _) r hr
  exact stablyNull_of_onceSuspended_class_zero p hc

set_option backward.isDefEq.respectTransparency false in
set_option Elab.async false in
theorem normalized_unitized_stablyNull {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [CompleteSpace D]
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
    (h : ∀ j, Subsingleton (NonUnitalK ℂ (I := D) j))
    (p : Cubes (BanachUnitization ℂ D) ι N)
    (hp : IsNormalized (scalarQuotient ℂ (I := D)) p) : StablyNull p := by
  let q : BanachUnitization ℂ D →A[ℂ] ℂ := scalarQuotient ℂ (I := D)
  have hK (j : ℤ) : Subsingleton (RelativeK q j) := by
    change Subsingleton (NonUnitalK ℂ (I := D) j)
    exact h j
  have key := normalized_relative_stablyNull (E := BanachUnitization ℂ D) (Q := ℂ)
    (ι := ι) (N := N) q hK
  exact key p hp

end Bost.KTheory
