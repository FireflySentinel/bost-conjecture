module

public import Bost.KK.RealTensor.SectionsMaps

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {E A : Type u}
  [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

def constantReplacement (x : T) :
    Carrier C(T, E) A →⋆ₙₐ[ℝ] Carrier C(T, E) A :=
  map ((constantHom (T := T)).comp (evaluationHom (E := E) x)) (NonUnitalStarAlgHom.id ℝ A)

theorem constantReplacement_tmul (x : T) (f : C(T, E)) (a : A) :
    constantReplacement (A := A) x (tmul f a) = tmul (ContinuousMap.const T (f x)) a := by
  change map _ _ (tmul f a) = _
  rw [map_tmul]
  rfl

theorem constantReplacement_eq (x : T) (z : Carrier C(T, E) A) :
    constantReplacement (A := A) x z =
      map (constantHom (T := T)) (NonUnitalStarAlgHom.id ℝ A)
        (map (evaluationHom (E := E) x) (NonUnitalStarAlgHom.id ℝ A) z) := by
  let F : Carrier C(T, E) A →⋆ₙₐ[ℝ] Carrier E A :=
    map (evaluationHom (E := E) x) (NonUnitalStarAlgHom.id ℝ A)
  let H : Carrier E A →⋆ₙₐ[ℝ] Carrier C(T, E) A :=
    map (constantHom (T := T)) (NonUnitalStarAlgHom.id ℝ A)
  have hF : Continuous F := continuous_map _ _
  have hH : Continuous H := continuous_map _ _
  have h : constantReplacement (A := A) x = H.comp F := by
    refine hom_ext (D := C(T, E)) (A := A) (continuous_map _ _) (hH.comp hF) fun f a => ?_
    have h₁ : F (tmul f a) = tmul (f x) a := map_tmul _ _ f a
    have h₂ : H (tmul (f x) a) = tmul (ContinuousMap.const T (f x)) a :=
      map_tmul _ _ (f x) a
    change constantReplacement (A := A) x (tmul f a) = H (F (tmul f a))
    rw [constantReplacement_tmul, h₁, h₂]
  exact DFunLike.congr_fun h z

theorem norm_constantReplacement_le (x : T) (z : Carrier C(T, E) A) :
    ‖constantReplacement (E := E) (A := A) x z‖ ≤
      ‖map (evaluationHom (E := E) x) (NonUnitalStarAlgHom.id ℝ A) z‖ := by
  have : Fact (Statement.IsCStar ℝ (Carrier C(T, E) A)) := ⟨isCStar _ _⟩
  rw [constantReplacement_eq]
  exact RealCStar.norm_map_le (𝕜 := ℝ) (isCStar C(T, E) A)
    (map (constantHom (T := T)) (NonUnitalStarAlgHom.id ℝ A)) _

end Bost.KK.RealTensor
