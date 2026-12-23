module

public import Bost.KTheory.WoodMobius

public import Bost.KTheory.WoodClutchHomotopy
public import Bost.KTheory.WoodClutchNull
public import Bost.KTheory.WoodClutchLaurent
public import Bost.BottInst

@[expose] public section
noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Bost.TopK Bost.Analytic Bost.Telescope GenLoop
open Bost.KTheory.WoodProjection Bost.KTheory.WoodNormalized Bost.KTheory.WoodMobius
open Bost.KTheory.WoodClutchProjection Bost.KTheory.WoodClutchHomotopy Bost.KTheory.WoodClutchNull Bost.KTheory.WoodClutchLaurent

namespace Bost.KTheory


variable {X : Type*} [NonUnitalNormedRing X] [NormedSpace ℝ X]
    [IsScalarTower ℝ X X] [SMulCommClass ℝ X X] [CompleteSpace X]

local notation "A" => BanachUnitization ℝ X
local notation "qR" => scalarQuotient ℝ («I» := X)
local notation "qC" => complexifiedAugmentation (X:=X)

theorem normalized_real_stablyNull_from_cplx
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype N]
    (h : ∀ j, Subsingleton (NonUnitalK ℂ («I» := Cplx X) j))
    (p : Cubes A ι N) (hp : IsNormalized qR p) : StablyNull p := by
  obtain ⟨n₁,n₂,R,hRc,hR₀,hR₁,hRend,hRn,hRb⟩ := mobius_null qR qC
    (normalized_incl_proj (X:=X)) (normalized_conjugate_proj (X:=X)) (realProj_normalized (X:=X))
    (fun r hr => normalized_cplxUnit_homotopy h r hr) p hp
  let p₁ := padCube n₁ p
  let p₂ := padCube n₂ p₁
  have hp₁ : IsNormalized qR p₁ := fun x => by rw [show p₁ x=padProj n₁ (p x) from rfl,WoodMobius.onPad,hp,padProj_ref]
  have hp₂ : IsNormalized qR p₂ := fun x => by rw [show p₂ x=padProj n₂ (p₁ x) from rfl,WoodMobius.onPad,hp₁,padProj_ref]
  obtain ⟨n,F,hFc,hF₀,hF₁,hFbot,hFtop,hFb,hFreal⟩ := clutch_homotopy_of_mobius qR qC
    (normalized_incl_proj (X:=X)) (clutchProj_normalized qC)
    (fun r hr => normalized_cplxUnit_stablyNull h r hr) p₂ hp₂ R hRc hR₀ hR₁ hRend hRn hRb
  obtain ⟨J,hJ₀,hJ₁,hJb,hJreal⟩ := halfClutchNull p₂ n F hFc hF₀ hF₁ hFbot hFtop hFb hFreal
  have : Nonempty (padWidth (padWidth ι n₁) n₂) := inferInstance
  have hp₂null := stablyNull_of_woodClutchHomotopy p₂ n J hJ₀ hJ₁ hJb (fun x s z hz => hJreal s x z hz)
  have hp₂' : StablyNull (Cubes.right (Fin n₂) p₁) :=
    stablyNull_of_expands_stablyNull (Cubes.Expands.right_block (κ:=padWidth ι n₁ ⊕ Fin n₂) _) hp₂null
  have hp₁null : StablyNull p₁ := stablyNull_of_expands_stablyNull (Cubes.Expands.right_block (κ:=Fin n₂) p₁) hp₂'
  have hp₁' : StablyNull (Cubes.right (Fin n₁) p) :=
    stablyNull_of_expands_stablyNull (Cubes.Expands.right_block (κ:=ι⊕Fin n₁) _) hp₁null
  exact stablyNull_of_expands_stablyNull (Cubes.Expands.right_block (κ:=Fin n₁) p) hp₁'

theorem real_subsingleton_of_complexification
    (h : ∀ j, Subsingleton (NonUnitalK ℂ («I»:=Cplx X) j)) (j : ℤ) :
    Subsingleton (NonUnitalK ℝ («I»:=X) j) := by
  have hz : ∀ x : NonUnitalK ℝ («I»:=X) j, x=0 := by
    intro x
    have hx : TopK.map qR j x.val=0 := x.property
    obtain ⟨a,p,hp,hpx⟩ := relativeK_normalized_family (j:=j) qR (scalarSection ℝ («I»:=X))
      (scalarQuotient_section ℝ («I»:=X)) x.val hx
    have : Nonempty (Width ℝ a) := Fintype.card_pos_iff.mp (width_pos ℝ a)
    have hp₀ : classAt a p=0 := classAt_zero_of_stablyNull p (normalized_real_stablyNull_from_cplx h p hp)
    apply Subtype.ext
    rw [←hpx,←classAt_family a p,hp₀]
    rfl
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Bost.KTheory
