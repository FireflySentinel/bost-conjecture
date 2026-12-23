module

public import Bost.Analytic.RelativeRepresentatives
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public noncomputable section
open scoped Classical

namespace Bost.Criterion.Haar

open Analytic Spec TopK Telescope

universe u

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {B : Type u} [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

theorem finite_representative {j : ℤ} (x : NonUnitalK.{u} 𝕜 (I := B) j) :
    ∃ (a r : ℕ) (p : Cubes (BanachUnitization 𝕜 B) (Fin r) (axis 𝕜 j (a+1))),
      IsNormalized (scalarQuotient 𝕜 (I := B)) p ∧
      classAt.{u} (𝕜 := 𝕜) (j := j) a p = x.val := by
  obtain ⟨a,p,hp,hx⟩ := relativeK_normalized_family (scalarQuotient 𝕜 (I := B))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) x.val x.property
  let e := Fintype.equivFin (Width 𝕜 a ⊕ Unit)
  exact ⟨a,_,Cubes.place e p,normalized_place _ e hp,
    (classAt_place a e p).trans ((classAt_family a p).trans hx)⟩

end Bost.Criterion.Haar
